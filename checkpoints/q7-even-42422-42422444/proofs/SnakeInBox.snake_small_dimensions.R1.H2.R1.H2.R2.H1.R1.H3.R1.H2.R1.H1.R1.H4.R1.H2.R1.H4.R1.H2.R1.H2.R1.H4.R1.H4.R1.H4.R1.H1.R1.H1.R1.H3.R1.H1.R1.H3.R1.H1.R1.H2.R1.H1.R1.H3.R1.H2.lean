import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s26013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144024264971190283) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 8855473108646722584676) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 7674737355146901635140) (lf 5033730115) (lf 5033730115)) (lf 15369789635)) (node (node (lf 7379382255801213173892) (lf 1035944472729141332) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1892519) (lf 1103490771497566246) (lf 1892519) (lf 1892519)) (lf 57730333745223) (lf 140203907735759)) (node (node (lf 14026940553) (lf 9150566939844758159404) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 747672310840082440) (lf 12819226795) (lf 12819226795)) (lf 14966989007) (lf 140754603065566)) (node (node (lf 101715094446217) (lf 9150611986836148224064) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 936849887495585812) (lf 12416622745) (lf 12416622745)) (lf 66526426865737) (lf 3211569))) (node (node (node (lf 1597575) (lf 1144040757645852683) (lf 1597575) (lf 1597575)) (node (lf 10805813401) (lf 1103486371437723656) (lf 10805813401) (lf 10805813401)) (node (lf 46734412161093) (lf 108858631192646) (lf 46734412161093) (lf 46734412161093)) (lf 1099004218327990436)) (node (node (lf 95118293049477) (lf 1144050654995529848) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166211170440) (lf 134703463465030) (lf 101166211170440) (lf 101166211170440)) (lf 114912455598217) (lf 62129386946608)) (node (node (lf 12013756563) (lf 9371846808334429126708) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 7674737322161552801800) (lf 12953460909) (lf 12953460909)) (lf 14027448525) (lf 3195139)) (node (node (lf 102814874558611) (lf 8486484168583169130568) (lf 102814874558611) (lf 102814874558611)) (node (lf 34088820228122) (lf 7674737329858134196246) (lf 34088820228122) (lf 34088820228122)) (lf 999920078253801626) (lf 3342663))) (node (node (node (lf 10000343173) (lf 1035922482496585772) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 1103472078591655956) (lf 15235063971) (lf 15235063971)) (lf 125907571875973) (lf 62129454243941)) (node (node (lf 385055) (lf 8412670146501176623132) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1103496271203270726) (lf 1417261) (lf 1417261)) (lf 1679437) (lf 1859795)) (node (node (lf 117108525703317) (lf 9150620987438333214772) (lf 117108525703317) (lf 117108525703317)) (node (lf 1532083) (lf 828743704692031500) (lf 1532083) (lf 1532083)) (lf 1728595) (lf 3211535)) (node (node (lf 17594132414476) (lf 8855392030659290234956) (lf 17594132414476) (lf 17594132414476)) (node (lf 11732696719070832476190) (lf 891800694129475616) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 12913288357382577569822) (lf 3342703))) (node (node (node (lf 1237127) (lf 1026926278358106176) (lf 1237127) (lf 1237127)) (node (lf 11611185285) (lf 1103472079396962336) (lf 11611185285) (lf 11611185285)) (lf 12027736546106338197510) (lf 15973761194)) (node (node (lf 1140957193) (lf 8486340038001930223660) (lf 1140957193) (lf 1140957193)) (node (lf 96768634421388) (lf 828739306377019400) (lf 96768634421388) (lf 96768634421388)) (lf 990906280989769868) (lf 17181909236)) (node (node (lf 152833659912198) (lf 9150566947541339553850) (lf 152833659912198) (lf 152833659912198)) (node (lf 1098979476296204436) (lf 765688909446594572) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 46734747664404) (lf 3178785)) (node (node (lf 2214846491) (lf 9150611997831264501844) (lf 2214846491) (lf 2214846491)) (node (lf 17114325151) (lf 101166479114282) (lf 17114325151) (lf 17114325151)) (lf 14966988961) (lf 136349643497592)))) (node (node (node (node (lf 155659) (lf 1117009263874179083) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 9372063007504822370404) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 909834883848290372) (lf 14161584323) (lf 14161584323)) (lf 15504007331)) (node (node (lf 614411) (lf 1026940572009267290) (lf 614411) (lf 614411)) (node (lf 12416508069) (lf 134702523826218) (lf 12416508069) (lf 12416508069)) (lf 57729796874309) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 9150666019036560490540) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 882806691161735176) (lf 16040583343) (lf 16040583343)) (lf 16040714443) (lf 140203706269886)) (node (node (lf 828750302635278484) (lf 7822338331533634011208) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2039993) (lf 7453367392674450538516) (lf 2039993) (lf 2039993)) (lf 52232909840411) (lf 3326257))) (node (node (node (lf 873787397950718084) (lf 837755302798901276) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677861009) (lf 1103496267042521096) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926681079912863791333380) (lf 122052770775128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029942616103)) (node (node (lf 774704907479523460) (lf 7527082315773431414812) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 134705074077790) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 114362699792520) (lf 132507124760752)) (node (node (lf 29139004465171) (lf 9371864822732938641460) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 909801897425715208) (lf 132504104607917) (lf 132504104607917)) (lf 16174948559) (lf 3318163)) (node (node (lf 120409073868947) (lf 8486529204579442917448) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 828750302701420570) (lf 104466155454634) (lf 104466155454634)) (lf 14832853205) (lf 3211601))) (node (node (node (lf 11074117765) (lf 900818891721736244) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 134702523645972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 125908377182341) (lf 62129454243913)) (node (node (lf 1187975) (lf 9150566931048665137180) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 1103512763877933126) (lf 26941055082509) (lf 26941055082509)) (lf 44535388872717) (lf 2040053)) (node (node (lf 117108525670533) (lf 9372062981116543303732) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824083) (lf 7453151215494289850380) (lf 12550824083) (lf 12550824083)) (lf 14295916739) (lf 3178773)) (node (node (lf 88521223397517) (lf 8486529206778466173004) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200686117051) (lf 828755800930730020) (lf 140200686117051) (lf 140200686117051)) (lf 1827023) (lf 10201653259))) (node (node (node (lf 1188959098322862084) (lf 954873082366558280) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 1103492970118201376) (lf 15369281669) (lf 15369281669)) (lf 15503794375) (lf 1957999)) (node (node (lf 2214731785) (lf 8043681230626878980140) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 666607517547266056) (lf 4228259887) (lf 4228259887)) (lf 5436465227) (lf 140754200461496)) (node (node (lf 10671562903) (lf 9150620990736868098106) (lf 10671562903) (lf 10671562903)) (node (lf 12819308695) (lf 909828289194442764) (lf 12819308695) (lf 12819308695)) (lf 1098995421161226388) (lf 3195173)) (node (node (lf 2080595991) (lf 9371981933915436531796) (lf 2080595991) (lf 2080595991)) (node (lf 4362584112) (lf 101166881767472) (lf 4362584112) (lf 4362584112)) (lf 140752388325584) (lf 1116987273641295883)))) (node (node (node (node (lf 548883) (lf 1117012562409111563) (lf 548883) (lf 548883)) (node (lf 1297071879269629968) (lf 9372063014101892137072) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235342531) (lf 107759119564868) (lf 15235342531) (lf 15235342531)) (lf 57731139018789)) (node (node (lf 81000833945388945089052676) (lf 1080989265095950436) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 1103486374122078256) (lf 12416508041) (lf 12416508041)) (lf 57729259970569) (lf 1974385)) (node (node (lf 1812127763) (lf 8043645206227906461748) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 7231979435594699227144) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8781650092566125297862) (lf 17249067201)) (node (node (lf 1269787) (lf 9150503904843137646664) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 891794095985967124) (lf 16711622837) (lf 16711622837)) (lf 50033282596890) (lf 3326271))) (node (node (node (lf 2483101701) (lf 1035913686403563548) (lf 2483101701) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 1103472078054785036) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 117111747289283) (lf 4353927054535982596134)) (node (node (lf 918828892453707908) (lf 9150449837458353291292) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745468587) (lf 1103490773108179006) (lf 11745468587) (lf 11745468587)) (lf 12175256455500754599946) (lf 974931)) (node (node (lf 10182981046450943836164) (lf 8412697181293080428596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466419) (lf 1071931485487562760) (lf 1466419) (lf 1466419)) (lf 16174948557) (lf 3227913)) (node (node (lf 981886983818403986) (lf 8855473093253559795784) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855786745484361882) (lf 882790196339834906) (lf 855786745484361882) (lf 855786745484361882)) (lf 1810637) (lf 3211609))) (node (node (node (lf 13221798021) (lf 1080962876816883764) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 1103492969312894996) (lf 55528894275589) (lf 55528894275589)) (lf 8412670170696942895236) (lf 66527500738633)) (node (node (lf 1302663) (lf 9150620974244193681436) (lf 1302663) (lf 1302663)) (node (lf 26391299260428) (lf 134704133898320) (lf 26391299260428) (lf 26391299260428)) (lf 114912724082885) (lf 8523817079)) (node (node (lf 7822122132367603810436) (lf 8412616119798322495546) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 29140413874196) (lf 666609717644263436) (lf 29140413874196) (lf 29140413874196)) (lf 1728659) (lf 3211543)) (node (node (lf 88521223348365) (lf 9150621000632472748108) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 101166076461092) (lf 140200686117039) (lf 140200686117039)) (lf 17114587295) (lf 112160387686476))) (node (node (node (lf 1188989885118226438) (lf 1117002668952191048) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1324083581831888902) (lf 1103478676735262756) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1646665) (lf 13503584177088541343790)) (node (node (lf 5436088337) (lf 8043699245025388494892) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 675614716802023432) (lf 4228243495) (lf 4228243495)) (lf 5302214727) (lf 17181868252)) (node (node (lf 1302679) (lf 8043681241621995257920) (lf 1302679) (lf 1302679)) (node (lf 12819161239) (lf 891789699013197836) (lf 12819161239) (lf 12819161239)) (lf 14967005335) (lf 3260711)) (node (node (lf 6375596055) (lf 9150612001129799385178) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 108863999901766) (lf 106115691323553) (lf 106115691323553)) (lf 140752388227232) (lf 1116991671687872523)))) (node (node (node (node (lf 1204357) (lf 1144039658134208523) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 1103469878763061256) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 909835983359918150) (lf 1613893) (lf 1613893)) (lf 57181383196708)) (node (node (lf 112709673787525) (lf 1117019161626607718) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589961) (lf 134701986283568) (lf 12416589961) (lf 12416589961)) (lf 57730333745161) (lf 62129454063665)) (node (node (lf 14161191059) (lf 8412616116499787612212) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 7674728314962298044424) (lf 11879702701) (lf 11879702701)) (lf 12396576851988690042896) (lf 2105585)) (node (node (lf 85232590957988797898440714) (lf 8855392028460266979400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 936830092259754004) (lf 1531963) (lf 1531963)) (lf 122610245001371) (lf 3211591))) (node (node (node (lf 4630618117) (lf 810742501127651372) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 1103490769752735756) (lf 2886000675) (lf 2886000675)) (lf 125907840344261) (lf 130857387704518)) (node (node (lf 253963) (lf 9150485866255372320796) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 1103496271069052996) (lf 102816082649251) (lf 102816082649251)) (lf 14698520779) (lf 679987)) (node (node (lf 99516339626131) (lf 8855464075059188760628) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482931) (lf 6051198665889813790732) (lf 1482931) (lf 1482931)) (lf 14027399313) (lf 3178765)) (node (node (lf 18143888236557) (lf 9372026963314640552008) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956091) (lf 7674638256163890004000) (lf 69823350956091) (lf 69823350956091)) (lf 14832738461) (lf 3318163))) (node (node (node (lf 188423) (lf 1026922979823222842) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 1103489670912180246) (lf 15369281699) (lf 15369281699)) (lf 12027628456416746422278) (lf 16040878251)) (node (node (lf 1695903) (lf 8486313016404165951532) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 134706147213416) (lf 97318390243469) (lf 97318390243469)) (lf 121510062301325) (lf 66528373178456)) (node (node (lf 7822230220957885309060) (lf 9150503897146556252218) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1098979476296319140) (lf 828752500785184780) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 48933972369429) (lf 3326231)) (node (node (lf 990879889489084556) (lf 9150566961834990714964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325179) (lf 891803992664358950) (lf 17114325179) (lf 17114325179)) (lf 17114587343) (lf 119856969080922))) (node (node (node (lf 10268844169) (lf 1035940074682630220) (lf 10268844169) (lf 10268844169)) (node (lf 1368227) (lf 1103492970386636836) (lf 1368227) (lf 1368227)) (lf 40136939708425) (lf 16175194287)) (node (node (lf 11879456909) (lf 9150539918246993887276) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 828750301493461000) (lf 11879702695) (lf 11879702695)) (lf 7449731143) (lf 69826908110910)) (node (node (lf 101715631349911) (lf 9150539929242110165056) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465954029718) (lf 828755799856988180) (lf 104465954029718) (lf 104465954029718)) (lf 14899888278) (lf 3195179)) (node (node (lf 12819112095) (lf 9371981937213971415130) (lf 12819112095) (lf 12819112095)) (node (lf 1153027620231119008) (lf 122058139566174) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 6778806339) (lf 1035933474257109003))))) (node (node (node (node (node (lf 155653) (lf 1035940071326973963) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 9150621013826612281444) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 891820484265033796) (lf 5033746499) (lf 5033746499)) (lf 15369789603)) (node (node (lf 106507) (lf 1080980469002928212) (lf 106507) (lf 106507)) (node (lf 15503515811) (lf 134701315325990) (lf 15503515811) (lf 15503515811)) (lf 48933166964745) (lf 140203907735727)) (node (node (lf 11879587985) (lf 9150611975841031946284) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 7305676339897124077576) (lf 16040452267) (lf 16040452267)) (lf 16040730831) (lf 140754603065534)) (node (node (lf 101715631349897) (lf 9150620994035402981440) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581241) (lf 999900282278887444) (lf 1581241) (lf 1581241)) (lf 189121973354568) (lf 3244337))) (node (node (node (lf 1335443) (lf 1117024657037197319) (lf 1335443) (lf 1335443)) (node (lf 106113677893777) (lf 1103489669972656136) (lf 106113677893777) (lf 106113677893777)) (node (lf 55530505183301) (lf 999907975907491910) (lf 55530505183301) (lf 55530505183301)) (lf 134155788124324)) (node (node (lf 112710479093893) (lf 8486276978811053899804) (lf 112710479093893) (lf 112710479093893)) (node (lf 101166882275464) (lf 134703731900490) (lf 101166882275464) (lf 101166882275464)) (lf 114362699792580) (lf 132507191877809)) (node (node (lf 14161240211) (lf 8412634130898297126964) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 891787498916200456) (lf 11879686289) (lf 11879686289)) (lf 132505178595533) (lf 3227907)) (node (node (lf 120407060603027) (lf 8855419050058031251528) (lf 120407060603027) (lf 120407060603027)) (node (lf 32438948806682) (lf 8191246163922941165590) (lf 32438948806682) (lf 32438948806682)) (lf 990912328639266970) (lf 3162443))) (node (node (node (lf 11074084997) (lf 1116987275789402156) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 1103473178103300116) (lf 11476983971) (lf 11476983971)) (lf 125908377247941) (lf 66527500755045)) (node (node (lf 647199) (lf 8486457122796149047324) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 134703462678598) (lf 26941055131685) (lf 26941055131685)) (lf 44535388921925) (lf 1859763)) (node (node (lf 99516071190661) (lf 9371981916323250487348) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466531) (lf 7010429357724455305228) (lf 1466531) (lf 1466531)) (lf 6107603027) (lf 3244303)) (node (node (lf 15944663597068) (lf 9150539935839179931724) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575611) (lf 936836690403262496) (lf 12953575611) (lf 12953575611)) (lf 1827035) (lf 3252619))) (node (node (node (lf 1368199) (lf 1035933477612863552) (lf 1368199) (lf 1368199)) (node (lf 15369347237) (lf 1103478676466827296) (lf 15369347237) (lf 15369347237)) (lf 13490512067) (lf 15973564586)) (node (node (lf 2214731789) (lf 9150422824656682041388) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 7305541231908302716936) (lf 1433647) (lf 1433647)) (lf 990904631520952460) (lf 140754200461496)) (node (node (lf 152834129715206) (lf 8486529196882861523002) (lf 152834129715206) (lf 152834129715206)) (node (lf 12416606375) (lf 828759097855049740) (lf 12416606375) (lf 12416606375)) (lf 121510330671253) (lf 3211553)) (node (node (lf 2214846487) (lf 9371972926716181774420) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 7674737340853250474026) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17248805025) (lf 1035913683047514123)))) (node (node (node (node (lf 286731) (lf 1144030862041055243) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 9150666050922397696102) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 936856480538820676) (lf 15235326147) (lf 15235326147)) (lf 1859779)) (node (node (lf 1155085) (lf 1117012564556841050) (lf 1155085) (lf 1155085)) (node (lf 11208532105) (lf 134701583630378) (lf 11208532105) (lf 11208532105)) (lf 44535120437257) (lf 17114718415)) (node (node (lf 1204243) (lf 9372062976718496792620) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 891813890416492552) (lf 1450033) (lf 1450033)) (lf 14966972615) (lf 17249067257)) (node (node (lf 828746454143238280) (lf 8043699260418551283784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 7674728321559367811092) (lf 16711622809) (lf 16711622809)) (lf 51683154083914) (lf 3244351))) (node (node (node (lf 1089541) (lf 900805697582202908) (lf 1089541) (lf 1089541)) (node (lf 10805780625) (lf 134699301928968) (lf 10805780625) (lf 10805780625)) (lf 112713432342723) (lf 57731273252903)) (node (node (lf 918820095555379332) (lf 9150395794262824747036) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10994466657705893576714) (lf 16443179112) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 114362699776136) (lf 1153054011731607728)) (node (node (lf 29139004465157) (lf 8486457135990288580660) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953460881) (lf 936823495189987336) (lf 12953460881) (lf 12953460881)) (lf 14027432137) (lf 3326211)) (node (node (lf 837756402579759250) (lf 8855464086054305038408) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466155454618) (lf 7231862351899992031258) (lf 104466155454618) (lf 104466155454618)) (lf 14832853197) (lf 3244369))) (node (node (node (lf 13221601413) (lf 954862087250280500) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1103486372243030036) (lf 1351717) (lf 1351717)) (lf 8412670172896167502018) (lf 66527500755017)) (node (node (lf 1302673) (lf 9150611967044938924060) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 134703731114058) (lf 26391299309604) (lf 26391299309604)) (lf 43985633099844) (lf 2007269)) (node (node (lf 117110136348821) (lf 8486367067296275890234) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 7674512144379207122956) (lf 1482805) (lf 1482805)) (lf 14295916691) (lf 3195157)) (node (node (lf 121506840682651) (lf 8855464088253328293964) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575599) (lf 765702103586127908) (lf 12953575599) (lf 12953575599)) (lf 2089183) (lf 126452897726475))) (node (node (node (lf 9740205138888510980100) (lf 1026930676404617288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 134700912541728) (lf 99517413499013) (lf 99517413499013)) (lf 15503777987) (lf 69826572574823)) (node (node (lf 3288473609) (lf 8486403088396713525292) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 666607518621007880) (lf 7449485359) (lf 7449485359)) (lf 5436465223) (lf 2105589)) (node (node (lf 10671562903) (lf 9371981919621785370682) (lf 10671562903) (lf 10671562903)) (node (lf 12416508055) (lf 936849886958714892) (lf 12416508055) (lf 12416508055)) (lf 9003002017000365523092) (lf 3162407)) (node (node (lf 4228112411) (lf 9150666041026793046100) (lf 4228112411) (lf 4228112411)) (node (lf 4362584096) (lf 7305766433879904206896) (lf 4362584096) (lf 4362584096)) (lf 122060556337312) (lf 1144008871808172043)))) (node (node (node (node (lf 548899) (lf 1144034161180262490) (lf 548899) (lf 548899)) (node (lf 88521357631641) (lf 1103458883646619656) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161633475) (lf 999906876395864132) (lf 14161633475) (lf 14161633475)) (lf 57181383442500)) (node (node (lf 81000834017446539126980612) (lf 1117018062114979940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 1103490772168654896) (lf 12416589989) (lf 12416589989)) (lf 57730333810761) (lf 62129856913489)) (node (node (lf 10134659219) (lf 8486367063997741006900) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 7305766411889671651336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1712209) (lf 17249018097)) (node (node (lf 50031738724379) (lf 9371864833728054919240) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526425) (lf 891794097059708948) (lf 12953526425) (lf 12953526425)) (lf 122610379350219) (lf 3350935))) (node (node (node (lf 4630585349) (lf 1080949682677350428) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 1103475376589717516) (lf 1335331) (lf 1335331)) (lf 125907840311491) (lf 131407143526599)) (node (node (lf 253969) (lf 8412616103305648078876) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 134702925807678) (lf 102815948431523) (lf 102815948431523)) (lf 13893214411) (lf 974899)) (node (node (lf 86321931657363) (lf 8486484157588052852788) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 5534689831825006821388) (lf 3959857203) (lf 3959857203)) (lf 14027432081) (lf 3260681)) (node (node (lf 981886983952621714) (lf 9150620998433449492552) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 7674737332057157451802) (lf 1564735) (lf 1564735)) (lf 1810589) (lf 3342681))) (node (node (node (lf 7231862348606289805445) (lf 1116991673835913268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348923200854310916) (lf 1103496267847827476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8412670172895966150788) (lf 66528037642313)) (node (node (lf 1433735) (lf 9150666010240467468316) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 16442523736) (lf 97318390292645) (lf 97318390292645)) (lf 114912724082829) (lf 8121147495)) (node (node (lf 7822230220957885309074) (lf 8486403096093294919738) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557064724) (lf 8781316788803793485836) (lf 3557064724) (lf 3557064724)) (lf 14698569923) (lf 3227927)) (node (node (lf 121506840682637) (lf 9150666036628746534988) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117023) (lf 7674737337554715590692) (lf 140200686117023) (lf 140200686117023)) (lf 14967070927) (lf 116558433779719))) (node (node (node (lf 10268778629) (lf 1144024266716463176) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 1103486373316771876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 44535120453701) (lf 16175194343)) (node (node (lf 5436219409) (lf 9150503889449974857772) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 675614717875765256) (lf 7449468967) (lf 7449468967)) (lf 6375989323) (lf 2089087)) (node (node (lf 88520954929301) (lf 8412616123096857378880) (lf 88520954929301) (lf 88520954929301)) (node (lf 104465954128038) (lf 828747003763834900) (lf 104465954128038) (lf 104465954128038)) (lf 14161600663) (lf 3309863)) (node (node (lf 6375858207) (lf 9371972930014716657754) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744817) (lf 108864000032838) (lf 141300197744817) (lf 141300197744817)) (lf 140752254009504) (lf 1144013269854748683)))) (node (node (node (node (lf 1335429) (lf 1080990363466727526) (lf 1335429) (lf 1335429)) (node (lf 10805829785) (lf 1103472077786349576) (lf 10805829785) (lf 10805829785)) (node (lf 55530236715075) (lf 936857580050448454) (lf 55530236715075) (lf 55530236715075)) (lf 125909316706469)) (node (node (lf 95118293082253) (lf 1144040759390879846) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 134701986414640) (lf 828759099600830600) (lf 828759099600830600)) (lf 114912455614661) (lf 62129789796432)) (node (node (lf 10403111059) (lf 8486403092794760036404) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 882780299661443080) (lf 132503030849709) (lf 132503030849709)) (lf 101553901283135817486237712) (lf 17248952513)) (node (node (lf 85232590957989897410068490) (lf 9150539933640156676168) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 936830093333495828) (lf 34638576050203) (lf 34638576050203)) (lf 120410684874907) (lf 3227975))) (node (node (node (lf 4630683653) (lf 900814493675225132) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 1103492968776024076) (lf 11208532131) (lf 11208532131)) (lf 112713432342661) (lf 130857387704486)) (node (node (lf 385035) (lf 7822338307344378200092) (lf 385035) (lf 385035)) (node (lf 12550791339) (lf 134703328460868) (lf 12550791339) (lf 12550791339)) (lf 14698537163) (lf 2007267)) (node (node (lf 117108525670547) (lf 9150611980239078457396) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 6124985642184786214924) (lf 12550840499) (lf 12550840499)) (lf 132505178546321) (lf 3195149)) (node (node (lf 15944730714125) (lf 9372062992111659581512) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956063) (lf 792721502327144480) (lf 69823350956063) (lf 69823350956063)) (lf 1826911) (lf 3342687))) (node (node (node (lf 319495) (lf 1035930179077980218) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 1103490770423824406) (lf 99517413499043) (lf 99517413499043)) (lf 98531217785703672605851654) (lf 16040681643)) (node (node (lf 1695919) (lf 9150395803058917769260) (lf 1695919) (lf 1695919)) (node (lf 96768634470564) (lf 5460866824533992112136) (lf 96768634470564) (lf 96768634470564)) (lf 121509793800333) (lf 8121139304)) (node (node (lf 1237015) (lf 9150539925943575281722) (lf 1237015) (lf 1237015)) (node (lf 1098979476296319124) (lf 7231862344203410636812) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 48933972254741) (lf 3195163)) (node (node (lf 990878240020267148) (lf 9371927890719907987540) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140200551866543) (lf 828759099868315690) (lf 140200551866543) (lf 140200551866543)) (lf 17114587295) (lf 126454038847590))) (node (node (node (lf 110511187435657) (lf 1117004867975446604) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503515811) (lf 134701180977188) (lf 15503515811) (lf 15503515811)) (lf 48933703852103) (lf 140203907735783)) (node (node (lf 14026940557) (lf 9371900847131911159852) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 7305631303900850290696) (lf 12819243183) (lf 12819243183)) (lf 7449862223) (lf 69826907979838)) (node (node (lf 101715094462601) (lf 8486484164185122619456) (lf 101715094462601) (lf 101715094462601)) (node (lf 104465551376534) (lf 828759098391920660) (lf 104465551376534) (lf 104465551376534)) (lf 14094483606) (lf 3244331)) (node (node (lf 14966595743) (lf 9150666044325327929434) (lf 14966595743) (lf 14966595743)) (node (lf 1153027619828400288) (lf 7305793463174249873470) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 6778806307) (lf 1116998268757737483))))) (node (node (node (node (node (lf 286725) (lf 1035944469373550603) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 9371981942711529554020) (lf 14966579351) (lf 14966579351)) (node (lf 13356277955) (lf 8191246189211708604484) (lf 13356277955) (lf 13356277955)) (lf 1892579)) (node (node (lf 221195) (lf 1117009266021957716) (lf 221195) (lf 221195)) (node (lf 15503581351) (lf 1103512761730449446) (lf 15503581351) (lf 15503581351)) (lf 57729259986953) (lf 17114718439)) (node (node (lf 14027071633) (lf 9150620983040286703660) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 7305703361494888349704) (lf 12819226791) (lf 12819226791)) (lf 13893198023) (lf 140754602934462)) (node (node (lf 6789122479188201341064) (lf 9150666030031676768320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 101165002719252) (lf 12953526425) (lf 12953526425)) (lf 189124053770312) (lf 3260721))) (node (node (node (lf 1597587) (lf 1117024657037197323) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 1103490769484300296) (lf 10805813393) (lf 10805813393)) (node (lf 55531042054213) (lf 8191291228506517274698) (lf 55531042054213) (lf 55531042054213)) (lf 1892455)) (node (node (lf 112711552835717) (lf 9150359765465805717532) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 134704134553680) (lf 101166882259080) (lf 101166882259080)) (lf 936859236700815496) (lf 140753663541456)) (node (node (lf 7748434236364146507923) (lf 8486421107193269551156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 8191246156226359771144) (lf 16174686381) (lf 16174686381)) (lf 14027448521) (lf 3252619)) (node (node (lf 120409073885339) (lf 9150566955237920948296) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 891795196571336726) (lf 105015911211163) (lf 105015911211163)) (lf 999919527894007962) (lf 3195211))) (node (node (node (lf 13221568645) (lf 837768496938434612) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 1103475377126588436) (lf 12013887651) (lf 12013887651)) (lf 117111747289221) (lf 57731273498697)) (node (node (lf 647215) (lf 9150539909450900865052) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 1103503967784779846) (lf 26941055131661) (lf 26941055131661)) (lf 44535388921869) (lf 1728691)) (node (node (lf 117108257235077) (lf 9150666023434607001652) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466515) (lf 7231790286609372577804) (lf 1466515) (lf 1466515)) (lf 1745107) (lf 3260687)) (node (node (lf 17594132365324) (lf 9371900864724097204300) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691405487) (lf 8781587015776552484896) (lf 106115691405487) (lf 106115691405487)) (lf 14967070927) (lf 3187075))) (node (node (node (lf 1630343) (lf 1116998270905679936) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 1103489671583268896) (lf 12148056197) (lf 12148056197)) (lf 127007083520195) (lf 15168258218)) (node (node (lf 3288473613) (lf 9150449846254446313516) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 630578720528236552) (lf 3288719403) (lf 3288719403)) (lf 990906280989720716) (lf 140754200461496)) (node (node (lf 10268893331) (lf 9150611983537613340730) (lf 10268893331) (lf 10268893331)) (node (lf 12416606359) (lf 792710507210866700) (lf 12416606359) (lf 12416606359)) (lf 1098999269653364932) (lf 3244321)) (node (node (lf 4228128799) (lf 8855473099850629562452) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 891806191687614506) (lf 1581121) (lf 1581121)) (lf 14832771233) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 1035947770123173978) (lf 548875) (lf 548875)) (node (lf 1297054836638056464) (lf 9372026979807314968678) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13624729795) (lf 936856481612562500) (lf 13624729795) (lf 13624729795)) (lf 1859747)) (node (node (lf 42334217805837) (lf 1144034162321113178) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 134701583761450) (lf 12416589991) (lf 12416589991)) (lf 57730333745221) (lf 17114718383)) (node (node (lf 1543675923) (lf 7822257255745224917044) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 936849886690279432) (lf 62126769446959) (lf 62126769446959)) (lf 16040714439) (lf 17249067249)) (node (node (lf 828750302635278472) (lf 8486421118188385828936) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 882786896731209748) (lf 12953526453) (lf 12953526453)) (lf 51683154083866) (lf 3277119))) (node (node (node (lf 872488965) (lf 954848893110747164) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 134699302060040) (lf 12953329817) (lf 12953329817)) (lf 117111478853827) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 9371756723147742019612) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994520702000933650442) (lf 134706147819630) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 1663051) (lf 140753663295664)) (node (node (lf 46732801187861) (lf 9150539922645040398388) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817457) (lf 936823496263729160) (lf 16174817457) (lf 16174817457)) (lf 132505178579145) (lf 3178761)) (node (node (lf 981871590655615122) (lf 9150611991234194735176) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104466155389082) (lf 101165405372442) (lf 104466155389082) (lf 104466155389082)) (lf 14832853149) (lf 3293521))) (node (node (node (lf 11074183301) (lf 1026919681288339508) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 1103489670777962516) (lf 55528894275619) (lf 55528894275619)) (lf 7822338331541218279556) (lf 66528037642341)) (node (node (lf 1433745) (lf 9371972895929856196636) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 134703731245130) (lf 26391299309580) (lf 26391299309580)) (lf 42336164282380) (lf 2007253)) (node (node (lf 117110136283269) (lf 9150449853951027707962) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179428) (lf 666609716570521612) (lf 3557179428) (lf 3557179428)) (lf 1794259) (lf 3227925)) (node (node (lf 86322065875085) (lf 9150611993433217990732) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 828759099465662500) (lf 12953575583) (lf 12953575583)) (lf 1826975) (lf 85772108619804))) (node (node (node (lf 9740205138888510980100) (lf 1035937875659374664) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 134700912672800) (lf 125905692565637) (lf 125905692565637)) (lf 15503843527) (lf 62129856897071)) (node (node (lf 5435957257) (lf 9150485875051465343020) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 828744803935240200) (lf 3154468903) (lf 3154468903)) (lf 6376005711) (lf 2105565)) (node (node (lf 1253527) (lf 9150666026733141884986) (lf 1253527) (lf 1253527)) (node (lf 12819259543) (lf 101164465848332) (lf 12819259543) (lf 12819259543)) (lf 1098999269653250196) (lf 3211559)) (node (node (lf 6375596059) (lf 9372062998708729348180) (lf 6375596059) (lf 6375596059)) (node (lf 4362469408) (lf 104465953521726) (lf 4362469408) (lf 4362469408)) (lf 140752388325536) (lf 1035926877187244043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035953265466703883) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1103463281693196296) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 7674755370644922777670) (lf 15235375299) (lf 15235375299)) (lf 57181383442468)) (node (node (lf 86321394720901) (lf 1144039659879252068) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879620745) (lf 1103492971191943216) (lf 11879620745) (lf 11879620745)) (lf 48933703852041) (lf 62129856913457)) (node (node (lf 10403094675) (lf 9150449850652492824628) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 855758701897170952) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 62127843418185) (lf 2105593)) (node (node (lf 85231410240267290920763402) (lf 8412670170690432434248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 7674755343157132083220) (lf 16711688377) (lf 16711688377)) (lf 122610245066955) (lf 3227973))) (node (node (node (lf 1409392645) (lf 1116978479696379932) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 1103478675124649996) (lf 2617548835) (lf 2617548835)) (lf 125908377182403) (lf 127008828350631)) (node (node (lf 385041) (lf 8486403079600620503068) (lf 385041) (lf 385041)) (node (lf 11611234467) (lf 134702925938750) (lf 11611234467) (lf 11611234467)) (lf 120410282221763) (lf 811091)) (node (node (lf 99516071190675) (lf 9150566944242804670516) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557187619) (lf 5682263784414951669772) (lf 3557187619) (lf 3557187619)) (lf 132505178579089) (lf 3293449)) (node (node (lf 1286173) (lf 9371981927318366765128) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 891797394520850458) (lf 35738356244527) (lf 35738356244527)) (lf 14832804045) (lf 3162463))) (node (node (node (lf 1105927) (lf 1144013271600185396) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 134700107366420) (lf 11611185315) (lf 11611185315)) (lf 8412670172896167501956) (lf 13282160193960349040712)) (node (node (lf 1695879) (lf 9372062967922403770396) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 134706147213400) (lf 97318390292621) (lf 97318390292621)) (lf 112713566560397) (lf 8523800679)) (node (node (lf 7822230218758660702340) (lf 8855337977568157040698) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 828747003226963980) (lf 99517816152213) (lf 99517816152213)) (lf 14698569875) (lf 3277079)) (node (node (lf 720662262378037388) (lf 9372062994310682837068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 891802893152731172) (lf 12819325103) (lf 12819325103)) (lf 17114587355) (lf 116558434197588))) (node (node (node (lf 110511187370117) (lf 954875281389813836) (lf 110511187370117) (lf 110511187370117)) (node (lf 1324114368157466630) (lf 1103489671851704356) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 48933166964805) (lf 17114734831)) (node (node (lf 9731940489) (lf 8043735273822407524396) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 5903651732698609958920) (lf 7449600047) (lf 7449600047)) (lf 7449731147) (lf 69826438225983)) (node (node (lf 84122774184073) (lf 9150485886046581620800) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465954128022) (lf 828750302298767380) (lf 104465954128022) (lf 104465954128022)) (lf 14966907031) (lf 3326247)) (node (node (lf 10805829787) (lf 8855473103149164445786) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 114361558171728) (lf 869299194036617376) (lf 869299194036617376)) (lf 1859683) (lf 1035930175722176523)))) (node (node (node (node (lf 1597573) (lf 1080990361923141643) (lf 1597573) (lf 1597573)) (node (lf 12953329823) (lf 1103478674856214536) (lf 12953329823) (lf 12953329823)) (node (lf 55530505150531) (lf 936857581124190278) (lf 55530505150531) (lf 55530505150531)) (lf 134155788370116)) (node (node (lf 112710479126669) (lf 1117024659184746608) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882275492) (lf 134702926594110) (lf 101166882275492) (lf 101166882275492)) (lf 110514274869385) (lf 62129789796400)) (node (node (lf 12013723795) (lf 8855337974269622157364) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 882780300735184904) (lf 12953460911) (lf 12953460911)) (lf 12396716465226540187664) (lf 2105537)) (node (node (lf 102815008792731) (lf 9371900862525073948744) (lf 102815008792731) (lf 102815008792731)) (node (lf 34088820293674) (lf 999880487445659668) (lf 34088820293674) (lf 34088820293674)) (lf 999920078253867210) (lf 3260743))) (node (node (node (lf 4630814725) (lf 954857689203769388) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 134699570364428) (lf 11476967587) (lf 11476967587)) (lf 125908377215173) (lf 127008761233574)) (node (node (lf 647179) (lf 8412634117704157593628) (lf 647179) (lf 647179)) (node (lf 12550758563) (lf 134703328591940) (lf 12550758563) (lf 12550758563)) (lf 14698504387) (lf 2007251)) (node (node (lf 117110136283283) (lf 9371972909123995729972) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 6272559594774731063308) (lf 12148170915) (lf 12148170915)) (lf 16174948497) (lf 3244301)) (node (node (lf 18143888187405) (lf 8412670172889455689804) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 8781442900588476366880) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1576312102422429726) (lf 3342697))) (node (node (node (lf 581639) (lf 1116994972370796602) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 134700241584150) (lf 125905692565667) (lf 125905692565667)) (lf 12027736542807803314182) (lf 15235375275)) (node (node (lf 927837191354318982) (lf 9371756731943835041836) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96768634470540) (lf 5682227753418909384712) (lf 96768634470540) (lf 96768634470540)) (lf 990906280989769924) (lf 8121139288)) (node (node (lf 1252017190627065862) (lf 8412697184591615311930) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9002839869819446395028) (lf 738667311682322444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 48384216547396) (lf 3277083)) (node (node (lf 990879889489035404) (lf 8486529211176512684116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 140200551866527) (lf 7305703380186586021930) (lf 140200551866527) (lf 140200551866527)) (lf 14967087313) (lf 126454038577163))) (node (node (node (lf 13490069641) (lf 1144026465739718732) (lf 13490069641) (lf 13490069641)) (node (lf 1433767) (lf 1103503965503078436) (lf 1433767) (lf 1433767)) (lf 57729796874311) (lf 132507192058063)) (node (node (lf 10805715081) (lf 8412697176895033917484) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 720650713075810312) (lf 16040468655) (lf 16040468655)) (lf 14027448523) (lf 69826371108926)) (node (node (lf 88520954912905) (lf 9150566950839874437184) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526453) (lf 855785094202769428) (lf 12953526453) (lf 12953526453)) (lf 14899789974) (lf 3260715)) (node (node (lf 10671579287) (lf 9372026973210245202010) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 882809986475393086) (lf 1597507) (lf 1597507)) (lf 15504023779) (lf 1035937872303685643))))) (node (node (node (node (node (lf 548869) (lf 1117009263874179079) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 9150666049822886068324) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 891820485338775620) (lf 13624713411) (lf 13624713411)) (lf 15504007363)) (node (node (lf 352267) (lf 1144030863786229844) (lf 352267) (lf 352267)) (node (lf 11879637157) (lf 1103478677137915946) (lf 11879637157) (lf 11879637157)) (lf 48933703852101) (lf 16040911055)) (node (node (lf 14027202705) (lf 9371981911925203976236) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 792708307113869320) (lf 16040452263) (lf 16040452263)) (lf 14966972619) (lf 1153061708313116862)) (node (node (lf 720660063086346376) (lf 9372062987713613070400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1515673) (lf 1071957876316946452) (lf 1515673) (lf 1515673)) (lf 1794139) (lf 3309873))) (node (node (node (lf 1597603) (lf 774704908015599644) (lf 1597603) (lf 1597603)) (node (lf 12953329821) (lf 1103492968507588616) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 114356189331536) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616135)) (node (node (lf 112711552966797) (lf 9371720694350722990108) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 16443179096) (lf 1400875) (lf 1400875)) (lf 110514207752328) (lf 140753663541424)) (node (node (lf 1220629) (lf 9150503893848021368884) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 891787499989942280) (lf 106114751766673) (lf 106114751766673)) (lf 132505178595529) (lf 3260675)) (node (node (lf 120409073901723) (lf 9371927884122838220872) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816351084699) (lf 82470352125974) (lf 102816351084699) (lf 102816351084699)) (lf 1810651) (lf 3178833))) (node (node (node (lf 10000375941) (lf 864790094702706740) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 1103478675661520916) (lf 15235113123) (lf 15235113123)) (lf 125907840311429) (lf 66528037642343)) (node (node (lf 81605370723245044590002182) (lf 8486484144393913319452) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 134703462809670) (lf 24741897609229) (lf 24741897609229)) (lf 42336231399437) (lf 134155586912434)) (node (node (lf 99516339626117) (lf 9372026952319524274228) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824099) (lf 7305577262904345001996) (lf 12550824099) (lf 12550824099)) (lf 14698586323) (lf 3293455)) (node (node (lf 88521223397525) (lf 9150566957436944203852) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405471) (lf 1071944679627227168) (lf 106115691405471) (lf 106115691405471)) (lf 17114587355) (lf 3219847))) (node (node (node (lf 1122313) (lf 918844285347528776) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 1103490771094913056) (lf 15369412773) (lf 15369412773)) (lf 13893181639) (lf 130857051963562)) (node (node (lf 5435957261) (lf 7822320301741961707564) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 7305577260705321746440) (lf 3288719399) (lf 3288719399)) (lf 1695823) (lf 16712106168)) (node (node (lf 10268893331) (lf 8855473085556978401338) (lf 10268893331) (lf 10268893331)) (node (lf 12819308711) (lf 882806691430170636) (lf 12819308711) (lf 12819308711)) (lf 1098999269653364884) (lf 3277089)) (node (node (lf 6375612447) (lf 9150621005030519259220) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 936849889374634032) (lf 35738356162593) (lf 35738356162593)) (lf 17248690337) (lf 1116987273641295879)))) (node (node (node (node (lf 286739) (lf 1035947767908483083) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 9372063008604333998182) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161600707) (lf 999906875724726340) (lf 14161600707) (lf 14161600707)) (lf 1876069)) (node (node (lf 80999653353768227677749252) (lf 1035953268822163556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 134702523875376) (lf 11879637129) (lf 11879637129)) (lf 48933166948361) (lf 9372026984762097385646)) (node (node (lf 1812111379) (lf 9150422829054728552500) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 101164197412872) (lf 62126769446957) (lf 62126769446957)) (lf 16040845519) (lf 2105599)) (node (node (lf 828750302635262088) (lf 8855355999663247949896) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 882786897804951572) (lf 12416622745) (lf 12416622745)) (lf 51683154018330) (lf 3309887))) (node (node (node (lf 1409359877) (lf 1026906487148806172) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 1103463281961631756) (lf 12953329809) (lf 12953329809)) (lf 125907571876035) (lf 4353927054535982596166)) (node (node (lf 918828892453732493) (lf 9150422815860589019164) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082665643) (lf 1103489673596534846) (lf 102816082665643) (lf 102816082665643)) (lf 12175202411205714526218) (lf 974947)) (node (node (lf 46732801122309) (lf 9371900851529957670964) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174686353) (lf 74773770731528) (lf 16174686353) (lf 16174686353)) (lf 114912724066449) (lf 3211529)) (node (node (lf 981886983952629915) (lf 9371972920119112007752) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 102816283967642) (lf 7305793443383040573466) (lf 102816283967642) (lf 102816283967642)) (lf 1810645) (lf 3342673))) (node (node (node (lf 13221666949) (lf 1035926880543096884) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1103490770289606676) (lf 55528894341157) (lf 55528894341157)) (lf 8412634141899923931268) (lf 62129454227529)) (node (node (lf 1695889) (lf 8855473069064303984668) (lf 1695889) (lf 1695889)) (node (lf 24741830492172) (lf 1103512764146368586) (lf 24741830492172) (lf 24741830492172)) (lf 43985633050636) (lf 2007221)) (node (node (lf 6641530511650192507012) (lf 8043681238323460374586) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557179412) (lf 8191020978444014092300) (lf 3557179412) (lf 3557179412)) (lf 1728707) (lf 3162391)) (node (node (lf 121506572230797) (lf 8855473095452583051340) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 792723701350400036) (lf 17114341567) (lf 17114341567)) (lf 17114587343) (lf 109961364430920))) (node (node (node (lf 1188989884648439812) (lf 1080973871933161544) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8412526040113556504708) (lf 1103475378200330276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8486430125394151096454) (lf 13503521126143398363182)) (node (node (lf 3288604689) (lf 7822338316140471222316) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 7305586267904576503816) (lf 4228243499) (lf 4228243499)) (lf 7449747535) (lf 2007261)) (node (node (lf 1237139) (lf 9372062984415078187066) (lf 1237139) (lf 1237139)) (node (lf 12013854871) (lf 7674737324360576057356) (lf 12013854871) (lf 12013854871)) (lf 14967005383) (lf 3227943)) (node (node (lf 4228112407) (lf 8486529214475047567450) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 909834889216999492) (lf 106115691389089) (lf 106115691389089)) (lf 1153043565163184288) (lf 1116991671687872519)))) (node (node (node (node (lf 1106053) (lf 1117018059967332363) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 1103464381204840456) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 8191264204709729747014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 55531914428452)) (node (node (lf 95117487743109) (lf 1080990364607578214) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416491657) (lf 1103496269726875696) (lf 12416491657) (lf 12416491657)) (lf 57729796874249) (lf 62129856716849)) (node (node (lf 12013707411) (lf 8043681235024925491252) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333661712) (lf 7305793433487435923464) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 62127843418129) (lf 17249018049)) (node (node (lf 85232590831888008332066826) (lf 8486457146985404858440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 909808494495481876) (lf 16711622809) (lf 16711622809)) (lf 122610245066907) (lf 3162439))) (node (node (node (lf 2483134469) (lf 1144000077460652060) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 134702523580428) (lf 2885984291) (lf 2885984291)) (lf 117111747322053) (lf 131407143297191)) (node (node (lf 647185) (lf 8855337961075482624028) (lf 647185) (lf 647185)) (node (lf 12550774955) (lf 1103490773510832196) (lf 12550774955) (lf 12550774955)) (lf 13758980291) (lf 811059)) (node (node (lf 117108257235091) (lf 8486529193584326639668) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187603) (lf 5903624713299868942348) (lf 3557187603) (lf 3557187603)) (lf 16174948553) (lf 3326217)) (node (node (lf 18143888236565) (lf 9150666034429723279432) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244511) (lf 891797395594592282) (lf 35738356244511) (lf 35738356244511)) (lf 14832803997) (lf 3277151))) (node (node (node (lf 73735) (lf 954865385785163834) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 1103512760522489876) (lf 12148056227) (lf 12148056227)) (lf 1630279) (lf 16040878283)) (node (node (lf 1433759) (lf 8043591158634331406380) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 134705073422430) (lf 95119232770189) (lf 95119232770189)) (lf 114912724033677) (lf 2039929)) (node (node (lf 7822230220957683957892) (lf 9150485882748046737466) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 828750301761896460) (lf 101716973625493) (lf 101716973625493)) (lf 1744981) (lf 3293463)) (node (node (lf 990879889489084564) (lf 8486484175180238897236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325087) (lf 7674737338654227218470) (lf 12819325087) (lf 12819325087)) (lf 14967070879) (lf 116558433779723))) (node (node (node (lf 13490004101) (lf 1026932875427872844) (lf 13490004101) (lf 13490004101)) (node (lf 1324114368627269638) (lf 1103490771363348516) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 57729259987013) (lf 16175194319)) (node (node (lf 10805715085) (lf 8486457131592242069548) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 7305604282303086018568) (lf 11879702699) (lf 11879702699)) (lf 6375989319) (lf 69826908110942)) (node (node (lf 101715094462613) (lf 9150503900445091135552) (lf 101715094462613) (lf 101715094462613)) (node (lf 101167016493206) (lf 828752501322055700) (lf 101167016493206) (lf 101167016493206)) (lf 14899888326) (lf 3162411)) (node (node (lf 10805829783) (lf 9150621008329054142554) (lf 10805829783) (lf 10805829783)) (node (lf 1153027620231119024) (lf 12348883032) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 6913040483) (lf 1116994970222805003)))) (node (node (node (node (lf 1204359) (lf 1117019159478976523) (lf 1204359) (lf 1204359)) (node (lf 88521223381137) (lf 134702523547656) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042021443) (lf 999907975236354118) (lf 55531042021443) (lf 55531042021443)) (lf 134155788370084)) (node (node (lf 112711552868493) (lf 1144046256949018736) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768164659336) (lf 134703329247300) (lf 96768164659336) (lf 96768164659336)) (lf 114912455614601) (lf 62129789599792)) (node (node (lf 14161207443) (lf 9150485879449511854132) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 7453376393276635529224) (lf 16174686383) (lf 16174686383)) (lf 114912858317001) (lf 3187075)) (node (node (lf 120407194837147) (lf 8412697192288196706376) (lf 120407194837147) (lf 120407194837147)) (node (lf 34088820293658) (lf 81370840498196) (lf 34088820293658) (lf 34088820293658)) (lf 999920078253867162) (lf 3293511))) (node (node (node (lf 9463472261) (lf 1026915283241828396) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 134699570495500) (lf 12013838499) (lf 12013838499)) (lf 117111478853765) (lf 1071983720075411622)) (node (node (lf 385031) (lf 9150503880653881835548) (lf 385031) (lf 385031)) (node (lf 837765199746654370) (lf 1103492972668338246) (lf 837765199746654370) (lf 837765199746654370)) (lf 981897982156300482) (lf 2007219)) (node (node (lf 86321931657349) (lf 8855473082258443518004) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 6493920523659648335884) (lf 12148170899) (lf 12148170899)) (lf 8855378520966094717072) (lf 3162383)) (node (node (lf 17594132414484) (lf 8486457149184428113996) (lf 17594132414484) (lf 17594132414484)) (node (lf 11732696719620923834398) (lf 891800693055733792) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1576329145188204574) (lf 3285391))) (node (node (node (lf 1122439) (lf 1144016570135068730) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 134700510019610) (lf 12148121765) (lf 12148121765)) (lf 12027736546106405347334) (lf 15973761226)) (node (node (lf 1187857) (lf 8043618180232095678508) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 5903588682303826657288) (lf 95119165653132) (lf 95119165653132)) (lf 936861435992506508) (lf 8121024600)) (node (node (lf 1252017190627065862) (lf 8486484160886587736122) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1098977826827436180) (lf 828755799320117260) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 48384216547348) (lf 3293467)) (node (node (lf 1302559) (lf 8855464092651374805076) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 792726999885283370) (lf 17114325167) (lf 17114325167)) (lf 17248805073) (lf 131951596986480))) (node (node (node (lf 13490135177) (lf 1026937273474383956) (lf 13490135177) (lf 13490135177)) (node (lf 15503581351) (lf 134701181108260) (lf 15503581351) (lf 15503581351)) (lf 44535120453641) (lf 132507192058031)) (node (node (lf 11879456905) (lf 8486484153190006341676) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 7305649318299359805448) (lf 11745452199) (lf 11745452199)) (lf 14027448519) (lf 140203773386943)) (node (node (lf 101715631349909) (lf 8486529200181396406336) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515701) (lf 882806691967041556) (lf 1515701) (lf 1515701)) (lf 122059885166742) (lf 3178801)) (node (node (lf 12819095707) (lf 9372063002007264231514) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 891817185730150462) (lf 4765294659) (lf 4765294659)) (lf 1876195) (lf 1117002666804314119))))))
set_option maxRecDepth 524288 in
private def p26013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef23dbc7930f751ece3c987b28f5f1e4c3d747698f7e1eda3b3c7bf0ecd1c863e387208e571f1c3b440158e560052393c72700291c8e39180148e431c8400a4ce581d2015c6724d2f80b634ba65dc11100b232ea371c6c90dc51ba636486e88c3f1b2c30f435d8d9e0d721afc6cf06bd159e366856688df0194237408180be020230ec6cb0c39188e36586228c431b2c310456d8d9a15b22b4c6cd0ad1159636685648ad71b342b5435b8d9e0d6a1b0c6cf06c10d6636783588dcf1b243734c5f8d9e317a682c70f0de134061848cee8eef1ddc1554ce59a0a01a2038c49500e1331e305802899530ba407783e706211de666387788f7302140f5839b0222016c17882390f7132760f5805b1a011ee61568ca90ef51e3e3d0878b8f721e3a3b7c6ed07ed0f0617881eb073632741e0876f0f861e2a657c08301ca0b2401b808e8e7f03bc0448ce5195e1cfa6adc10d02b9356601284529aaf08046a64d5583ee03726a9c4690af51d063a082ac988f0114623427380b609ca3a2c1f703f615e2063c745018d33962748ce48e4b016c3924d51820e353e27f80dc9a9b041c6a5c50101b9352628680dc9a8f0c7406e4d45863e03726a1c50d0aed350607f80dc9a7f0f9c1054d3d8a6e1ab269dc08719cd34e63cb872c9a6f0e1c1b94d3581f602ba699c0fb0151337e66f82109a63100c2584d2f85da32723ccc7990f4b1f1c3d24d2d85ee0372036c057018e1cfc3e2872d00da001464f479b809602aa3a1c0c70e7e1d0c3e287c30e5a1e6c035800708b134ae03182f901b934a629886ac80e301c467482109a4f07ac0428cac9a4b00b40494d238e621dea66ac0eb09e23352690c4e900ae100c23f845a9a3f1e9c28d4d1d81f21ab268dc53501b9170637a85c09a331bd41e04d17818e1cfc3e2872d00d9345602580a882bf015c0af4cd5890a015c66a4d138e7e031a64fcc9f04e5342e02b8d0a9a230bc43b94d0f8e621e0a3a7c05700d61cb43e2874f02bd343602b80709a1700c40344d0981d20b9c3b94ccb840e0dea653c3e706291dce02b87a10f721dcc138800f000a329a3d0c0570e6a1d5c665478d8f7e1e320cac1eb010a06523cac7c30f291d7e3c987a0832b0ef40ca878f0f721d7a658c39b018e32c40ca4c51818e1474628873e9a0f0bf43524d0599d2082a681c7310e793406088815c99ff0bec1f142a9810e0aa267ec3b907d133ee02b80e903c6082c0ae8cdf8ea61d9216cc0f905b2337a3a3c747018d33e6199834e98d303ec35647778eee31a41884cf786660e8a67ac5310d5533ce08a81b299e30a241bd4c9581ee3252677c50301b91dae07a876a8e83031c3a0877899db1f143bb4ceb8f861dba674c7650e631f0c3984ce780b232aa672c0f3018d338e199834c99c31de4663831282fb01040be473b8f8e1cea3bfc77f0625337e02480a88e4b031c3a187250ede09da66ec76d19b71f1c3bc4cd9844e0fea667c05b199d330607d84d7009602b23b5c03f01511ca601f804103b51c7e3b587730e3e1ca4396879f1981335e3a180c699ab031c39f87430e3e1c94396879b198333040364cd38f861e6a668c7730f721e7a667c23904e533362018460999701a4001815c9993023c188873b198f1f1c3c04cc589fa0372661ccc3018d1d4e3e1875299871d4c3e187428f0f1ca43c34cc1800e116a64ac1d1192932fe3e2874e995b01646564cbd80b200c40748c9780d2031c64b872c8ebb1efc3ae4ca399461daa65dc1e902b932e61828376996f1f143b54cb587060fea3adc7c70eb51e5e3e287969967031c658c75b0e831f1c3a043f187e20f8a657c71f0ec20832656c1111957031c3a18ca98e4a1d4c0af47558eaa1efc3b84ca782ba01a4652c74f19471f14396474b8f8e1d2a650c7290ee5327e3b980c70e521d1a64ec23904e1326e08d81b299330c443bfc0c70efe325e3e2873e992b011c0544c938da21be2648c6d50df1323e36886da991b1b3421b85b50ac9322e19583fa991305b41bb4c87813a1392642c6d10df532063678c8099070c2c1f44c8186720d6a63fc6d50df51b8636487130dc10e2e364838b0dcd31f611f80288e2f150c2c641418d9a15142db81410acd1b9603f84a8872b1c5c36483950dc931ee09086c698f31b243704c778b72027411281d898eb0c0415f470b8b5612e426e46e38e161b8a639c019004a1132638c5750ade04922f3c40d0bcd05ce0b98113029d273e63889cf0c8219344e849cf93a6190c4e74c71939a272c32389c898df31bc595847d164531be6328b2d09022c82636c31318d71dac634c7c50efd319e38886f098cb124c23d8b2682fb017c07e817d0101318e3ce8c618f7e1d5262fc33b06b1090606a8028847f08fc12086c698bb1a9435682fd18b7143c06e4c598b62138262bc6c10af11ba638b86e88f6b1f143da4c558b621392629c6c90dc931463e287a6989f0bf434745e78a0a12fa2f2c5e70bca1bc2626c5df0bba1bc2622c4071889312e27f8065093610142374c4980be13fc24f846e988f017c08084a1010131162688c4389fa12fa620c5b90de130fe12182be987b16c43784c3b8d8a0e1c61cc28106ed30de05186ed0a660894272804f03b930d608c812303ad1496292853901b930ce09181ac986315242a58028985f1acc1a64c2d861e1a82615c30f0595) (q (ReplayFast.packedGroup 6 0x2d2a725c4eb08fe34e422f4e498d2e331a723c04d02a93916681808e9c870c0406e4111821a044459a4e41824206ca691c1f901b90aa669182a89c7f01440144e3d8e1e1c0238ac71518f138ee30386c68ef30b941888779055138e6172823705860aaa71bc4f90c4e116a714c5051c51330e0f18cc302c538d61d982a7075138ce1e18e3186820ea2717c5b9014e0772716ce2d07f5389e11685af1c4d38b66ce85f29c5717dc30a4e2186420fea40fc5af0de105662d7856482a7056400c81528297052c40f87151c4138a6206846e9c4f17cc2f683fb1b3a0fe2712c24f059d115635b86168897112c00e84549c4703ec0564c53880e11321cbc39718a538860a58c79103d387e2d485470acd38762a3856a9c370ee41d047e3834a076a3eec4430ad51a0e38d832d0d4d1a062a2856882971a0434187e30fba08840a546838d021a0c3ee4e198e3a17a270bc1030bd207ec62e46838d06052a410c7190de1201638c85370be5052e0a5807f0ffb0e1c0c746818d02208436887fd0dba052c2c088051c2b16bc708c5450acd203e22186208fdb05b41ba414b8fda203c09380850112020c6f185910386201435c814b0fc51fb62a681270fd91fd615b83ae8fdb169c3408821010a020c0e187e30fda1fd470881a5190a16ec2cf4e138bfe197a708c3b3034a1fe61a083aa8fdb1a044108085010e0e8c1d0833307660ee43f687f906fa383e38e822707f138361d983aa9bf716ac6fd4e078b5a381a705c4190ac938260b685789c0f06942cf4e0586620d3a122c245048e1b1a701c6030051380603f84aa9bff02140448de29bf31c6c19683fa9bd70c041f1414b829637aa6fbc6af0c2537ae1a787ec9ab7180c6ad46818e1e1a026c1c1a5100715342cf47cb8cd21c02340c08501121a042a087cb0b22203a3e5c54d0d011a0e104808501060702340c5cb1bd617a440185cb0e021a0434187051bd61f2c29e80dd03fe167c6fb880e903b089410b80dc902b0c3c16648039bd637dc4078dc7103a37e440185c70e0219a432b88151b06207a6fec12d0385205640a869b0a2617a240ac0890106193440a861d083213326fcc5c71bf237ee25c859c9bf31af43784df79bd602140448de30b1e164440285bb0a8215dc2f48c4b0ac937ae04280890b4e16bc6f54df587660faa6f9c6bb0cbd37c615b86609bdf17fc30f4ded856e0ea26f5c8051bc6203a6f4c32107ed379e2808de58a7a03726f1c5430b21378602d879f19a6328466b800b04e5377e07b80dc9bbb16ac2d14ddb880612146eccd3908b5375e0fd81051a95319602c8c6518c605721dec2e907ce0ef26eac03301d612440354dd38c0a197a6e8c2e907ce1d1c3c583bc8073039426380390125373e2d981dc9a7334e40354dcd8b4e16c40d680190155372e01f80aa8ba7174c2a6859c8be307f408d81aa8bd717c437685ea99cb0f9c0f28ce49b9307bc0ae4dc78a9a169c2e1859c9b8b04540fa81c7035533860d581af02461672663c2c3046e3382612c03100d5305e3068cc6982b305c27684f71829305e61284eb182d18ce31986c69b871c3c2e585e89b83104420786c69b7f1d7c22c4cb1810e0bbc6584741810e0bbc1cd87409947328c1394c9d993a1d541384dbd9aca11326ddc4ff08dd36e62a285649b6f1a043804db58a86162a6d9c2351ae6342a6d8c33906b136be030820301b936b638785cb0e0905e60bc82309b571a2c3804da98bfe18726aac0611aa9369e2fb86169b4b038401680689b471c443814da18b6a1bc26cfc3e306820eba1e3c3c701b9367617d82071a99316e1038c5a9b371a3c3028664991b15146464d998cee0372680c20300c234023b1c20d01221cec3b14d979aca11426cac2730026116a6c6c50f1b1919be17386290d2a19ba62dc30918b5364e2ff86649b23181431e4d8f8eaa09da674cce90419363637f8d7e9b170ccc1ce4d5f9abe342a6c4c4050899361e013844e9b0b12646864d838d921bc2636c2e70c521a5463682729b031dd43af845c9a3f1ef468f4d7f86121a3a6bec13904ae00a26bdcd5d0e9135e633285ff0c1a09ba6bbc73100d535d6286840508dd35ce3968cb704e135c61848d489adf14b43564ce185ca33841554d519aa21cf26b6c73100d135ae20284509ad301a43968cbf02bd359e04382c3046e1dda6b2c40b08121b1a6b1c069194a32ea6b0c70f0b961c026afc72d1abb32fc0ae4cc981ca00dc1648cc8899714542654d5b8c0200a26a8c75302b934c63b88c6102b9349e67582709a4b09dc668845a80e3015c038477785ca1dda664c0831991327e02d8c9e99ab022466a471f80ba1c7a65ec1e319790f0602d83c09a2713b428e4ca785d2329a684c0891a61170627d85c0999b0bc46934c6589e633323e3c1e31ab51f160328d5082bf078c0af47c383c634223e0c0831a491efe24a8c6480d3015c034406f80ae01ba035c05700d509c602d82708127020c04942ab810e0aaa0cbc085032d066e042819a88bb017422e445b80ba116a047c083011d12be04484ae88b3017422c446180ba118222fc05d08bd09d602d827484ef016c13b416180b205820b1c05902c5057602c815c8123020c04842ad810e0ab2258c0890961066604281988e471f0c391474d8f861d323dec7c51a251e8e3e287a28f271e4c3e047bb8f26) (ReplayFast.packedGroup 6 0x23c09881bd00ca28e46268e4e826306dc0da80d10192007c00b80ab09ae134c0988dc7035904c60328baf091e2ed2047c06500be1774585808f164502460de80e30121023e02f806508e2008400b808f0aae156c58b844d0262065c2d881ce832f017c032806101a2007c0cb8af70afa170c0d6413188e2023c2ab8021002e019402f855b162e11342dc8131039e049c0ee41cf80be019451286f1183e019402f85e3164904c62388021002e1134032805f09ae1efc590408f80be0194030812701a2007c789808f15c604c457b81ad039e07240c38e110fa904c602f80651e26023c5718a250192005c09880ab032e074c03280610e9215f20e9c06500be136426d8b21090e2c5a0cbc05f00ca01840938afb030e06dc3e6413180be01940308aef021a07a40ae87510e961d6c0478ae3024e03540da8131032e00ec58b8ecd163e162459281d3030e1f542db8e1083a7017c0328a2503a61d262f186f0811f017c032806115de04340478af703d235ec788408f806a017c032806115de0434068801f035a06cc0da81310e921d3465f873d1b92057458980b3074a023c57f8b029e27019403085c30af93c4601a81bb02613c3601080170b5e3c323b1c1bd0ec52c16360856a95ff0b141638b0505262bfa787c06500c618f2674cce900d1024e16480929e1301946034c23846a09c2317c66b0c5d17762ee8c1f8b76393a607c0eb05ce1ef4673872d000601a2593c06500be3c5c7884ae780ca017c57387bf164e3c4c5904b278902120c5964ae795ce3c247894ae780ca017c6378b2e8bbb11c45738b27183e11fc23c848318463c3c60785dd1815308e5938c23183d3c6e11c8c9e9e33093c1a94c2388e211e42418f1918461bc278ccf0515753c5e2418f09890a11fc6134c1f964e01945c88b27183e308c03285dd1e122b0c3784f158c523b72667c2ed199d3c265938499183e17746118065158e1bc260fc065183d308e0328f091e26177c60fcc1f0932308a789c06517213c2623f8485090630a42ef8c26964f019402f8f0918de2c9c032805f1e2331bc597806500be31bc23d8b2c9e1f008400b85631e1b16c422647818e561e02784c06500be3c247868f0316453c36784806500be3c2c58b848d164d3c2e02f847509022c72784ce4f08e23c146264f0783c60842782c021002e1b34365845096132c3c23b8b089e072c6c23b8b2e973f1acc1a74b919722125424b8c209723306c24c8c1c95cf2e7c02f806515ce2e4c24c8b90973f3c0c2428483173d3c0e02f8f0309022baa781c05f15d13c062fe861e9dff1b042bd4efd83c61dca5fbc71b0de12fce2da8e1097e32fc424c848317e52fc65f8848517ed1f762a285b50fb93bee1788cc29df3029c2724ee1846a3b82642c3b9190932b60f48cac95eb034400f8c4103592b7e2a1855c95bb2b7456f81bb15e92b760de81b715b93bde12786189deb019402f8b0b08fa2c3a6ecc013000a3762779c32907f5343e68783129de3019403085450af534c636a866b0ded1ba6698827281a73bb41c480d301a2018c030837906ee1ba41a083e29ddf16b40d281d69ddb0e243714eeb8b5a1bc2774c06500c617f431e4ee78e661e7423f8459000e01aa772c65b0cba18e21dec1e507793b8e65281629dc30b9c64f471f8e3e09ca76fc3ff08ea116276ec2351db70bcc1394ed982aa053c2db85649daf14646bbcd770f553b5601f80f501013b4e120846e9da314342374db78e1a36da767c6050c713b3626a8ecb880e12fa2cbc5970365066e2c4819a9a3307cc17a8d189d9303dc0e480a89d8f153c20a86c6919f16642f346338da636b46b08633119d3b0e10483ea9cd7195c363496787b236b2467c3d90d0a259a40dc5e91c9e1492319cdad1ac20c242e5870f0da63b1440d868b0c663b0c46746339b5a1b4c762863313ea0ecc7354ec58d0a3582761c5b3103a17b2760c22f0a6617ba735c6b31cd53a1e08285ec99e707646798dce8c6736b41d985cb0d66169c4018191073d0db62e58d611b5a1c3c74385e906da151436685770aca18cc6254ebf8b9639ca75ec84d105e04b443f4ebb811a071233dc67b0e013ae62a286c69d6f19346474eb58e3a1bc235ac6b50c2d3ace35b83509d631ac42af4eaf8b6617ba739c3cf1ce53ab63268eab8c2a1abc36d4ea983f2390a753c1d903ae011c0564ea58972138a751c5fd0c393a863228e9f8bee184a629c61f0c3a01446294e9d811a133a74dc6ed0966138274cc0a705b93a5e21784410051356600c8d589d2b012c0584e9386161a72748c4690c79328e651806a9d1f01fc1524e8d97c22db41628be896bf0b245af4e8b8a2a1a6a744c22d03113a1e2a28e858b9615e2741c22d07f53a0629585f29cff01fc0c64e7d884e184a73dc5b909c139e633486f896eb2dd45b981b9168139de1d98dac9ceb049c0ed4e738e221c12738c02d1bb713c46ed4e6f898e1582736c6cf0de139ae0c9839e8f33172c2f644b189e2100c2308799096113d627a84030c5a1182734c62d08bd399e17881f319ad39960ff83a50355398e0818d229cc3040c72fc1fb01b90b4e17b82d31cbb08f415f4e5b8086020272cc6510c9a26c24d5c6470c96190c4d54e5788c600a2727c0611c9d395626284c31689394e18783e89ca334e422c4e4f80ca15f2726c10501ee))) (q (q (ReplayFast.packedGroup 6 0xeaa7a1c08d059d3d0604684cc9e7f01240554f33850218fa1a8cf3306a13cf619282da9e770c2c16d4f39850218f279bc4271e6b04b464e4f338d721582798c2db05ba1ab413080fb01553cbe125834c9e5b0a943e682e09e5713f428486aa993b32742b04cf3880e33ca794c3411e4f0f5c1d44f259b9606b2791c3af1e430ea40ff81ac9e3f15142bb4f1d8c9a194448e4f17822615e2789c38306f137166e285ec9e2307fc1f14f0d824e33e2297c52f01b93c2e28986a09e13153c014421384260372782c6d10b021b72781c19d03b13be638887009adb16c438c8d6c9deb064c67b4ed7825a33e220ac4151dad3bce32386da9de30ecc37c4ee786ea3b6e0fe811b03593b5e203861c9d73193434e4ea582da15f2750cb9f0db539a61ec87049ccf1b042bb4e638bee19043094e59825a393e2a1856099570c846554d5184963542725c34107ae0dd26ecc12d106d3736014834915bb154436347bf95ba1efa6e5c55102de15fa68fc0f31a3d360e1dc89649afb0c841704b8780a213925c1c44704da18825becb7d170e1bd45c14d7b91a604b44f54d6d8a6217a26b4c66b19211d6e194875a9aa30c2c1704d3d84960d4a689c12d069d330e02c8cc29a1304b41a94cf384c61882674c3b907d532f613186229963098c30f4cab84c60b82653c26105c117c62f885788abf157c64ec6b9069d31be0768ed698cb16cc6794c3f84ca35f2614c1eb19611d060f5874080e303b40384777810e1dda071c64305a9024607180908c5f1b543174c1f81da3b9a60cc4231d41301602d8e6697e303a41064beb89da16fa5f2c0ed1c952f8e0f88c6481270bc464e4037806e024a0cdc1ed03352f762d58ea497b31b3475c4bd789f239a25eac6431cb12f4e17d8e628f331c3c3cc4bc18b6637325dfc7191a792ede0788d12976b03bc6534bb389e234222e0c1f30b812dbe2d68b6e80ab080402a4baf8b723be25d3c71b1de52e963208e2a974716b46c147c780b21f1a3e0c0e10f812c063888b008b2f08042cb467b8e1a19ea5d0c2ff187d2e46024826e96e318b438f4b6f834a1682598c1a51653167c36283ae964f02140438cf6964b143c58fc30301b92c361278eac9617049c1a94b09844e3aba583c34106e52c0e2e185e896030f3c38147438e8600040068e5095ff11445f9844e95fb376413a4afb81d61c7a57cc6c506ed2bde19d83aa95eb0ffc22e4af3858632a238fcdd90e3d2bc6387870495df01340ab49638c9a191c4b14aed825a21242c08852905b20b4415858110692b9e2d7856695cb041c08185ea95c7193c324865314052b7656e8c6e8f7f2b7459687bf165d2b8648c8995025a22ca56ecf171721296e4f3842713a126ae320864f0c9a26ca3ecc9ad135626a22cbc1230b2d1f563aa81628fa308d417882708f9b03d46e547c98d8e35943b1c60900511d6e38d86aa885300f4244861108511d3630584b70cbd1d262d988208bbf00742038ec706723b622eec2b705b5136e17480f305b31a6462842d58da61b6a047c62d1db5005e030808f002e0b542418485174d0b56030805f15e2120457941cf8b7207720cbc5b50ad503560e480aa81a31b2c2d88d04812300d43b140558b3206b201dc1e3032d005e0478b270bba005c04784790906049c030805f039e061c60f803b1c2a170c3ea8adf0fb100ee0478485090630a200bc08f164e177401d808f039e049c238806500c2017c0c3857d0bbe38542e18f0b0042005c78280d500aa2bd42264055824e017c56e81d50f9900ee2ee810d011e049c238806100be0b6457e818703c6015427584f1165605745948ef10ea20b543ea873b1636108401d87d10122134c572405580be1774093806105b2061c57e80d100aa023a0cbc0ef19cd01563e481e300be28ac086847100aa136c65580f101c62cac0cb8ae489b7018c02f8b0105ce0bcc5838b3115ce1a8c59787df0712194c3f042d9811e073c593419781aa3c0a068c05f01a2065c77a8b0c832f017c068808f1612065c26085dd00be03442388a1f01aa2b8401a806115da04340e78af903c6354404841978bba049c2388021002e385422640d581aa032426b853f0e323c3437840d180ca2fc2047c0d1032e023a16ac021002e13446228e1f08990aa60f8815c83a70c3c1f641cf8bc2393a0cbc19700ca17945c8419788e2019478281968263124455b40d1811e01940688bc100ca12645df40d18262023c24b80d10bba03a401781cf00ca01845d241318262023c2ee806100ca2e8408680e9005e35a2068c131011e177407480d1019201940318061003e005c0da81bd036e074c5eb8ba116de2ecc0f180a903560b041cc84db05b20b545e98be31a1608d417682a889b701840328ba100c61d245eb41d3811e01940308497174a023c24b806500c62f642ee81b5011e125c26d81bd00ca074c5b8474b8b5613820e9c0d1003e06b404780c9002e02ac054874b05b20b5424b848b00ca1d6c52d84d50e9a2f545f2808903a5296e24b848b1e111d6e03284ed09d21d3426a859918091d360328c188e97078c07487498ee6019400f82e705e20bb45f58e6517b9136e0db8065176d074e1768cbc839f078c67441318262078c030806503ce2e8c52d8c4c832f2adc2488ac68263023c2ee80e9005e04c46b687648263023c074820d0bba) (ReplayFast.packedGroup 6 0x33121f8c1f907e1345e02b8d169dbf13dc76f50a989d63b7a853c4f108061162123c2bf048e197a852c1e717e1428e2ff8660a14319d4353509f81d601aa1dac3b507d1427612582a0a13718146f85099895a197a84bc24f17494256199839ea1271b0c1bb5091854e0b6a847c71b06521a9a846cdf1056e3e2260ac5bb1829319e0538c66a03716b480d4b098e3a2c2201bc0e5006d200e2d388028bbf104c2ef4efb80b63bea713c71d1c4d37460f28dd0a117334413b4e51891600cc0354c1f800a09ca0afcc1f08fe31840af801100063942656c085195942261318f00a10f010404050858c3a3e0c74b5083820a33ba1e9c2fd1cc10f461e983d101b90db62d7836ca10301fc0b6818aa0ff012c02781d4a0fb19845d0863ea053099c1bf9028a0f71b2c3a4507982de3bfa83bc16f0af640e42bc507582de0dda678ccf106e905960b28376a0e71b141ba5071a04a2b72837c0f5015941b630084350c3931962d68c64a0d711247de506986f20a1c30f86c306e9419e13c8248a0cb089c6e7506382da15ea830c20707c5319663285a30ba6080406e4dbd868236f282fcdeb03f207fc0ec505d83ea06ca82dc1dd03b204547235059809e05527dac02903423ed282bc3411911415633f8638a0a719e482286aa9007170c4015051854e06441d0504f8ce61982826c66117b72e8431d4bc9827e014a5afcbdb16be2f22825c1b303b1412610383aaa08f0ee41cf504585ee0bf4330504380a21872820c33b06b540fe0ff81b28f23101c01446718ce21e4c3c8503d82ba00243de4c1589e6305281dc413097d0bbe1d98374832b0bbc1cd8194a073142c23750378bfe384c332823d204d40d619c86c6a0671544092419f833e167a5f2c03117c940c64ad8ce3125940be81286c6a05b0ddc08f86c6a057033406583e2a053187c3618358a04f199433c82be867f04e4014433d867a0cfc014502586860d140144c0f80b6303a811c551068a1b1a810c5b7186200a409d85669fe305b4704857d0a9e11ba7d4c0a71cf53ba60b683789b3f15dc36283728e8701743a14cf387720e7208bc11702321b1a109c21f0425319e2dc84e298cb16b42ce4c4f8bfe32c25fbc11503b11d0611c874096530ee46b447cf903a037404d8c64878f1b6c64787ce804317fc15b866100420f1c0d285ad16520eb418486ff040e367a1e3c3c7056e029c13182de804317fc15b86610d96408401081a50b5a2ca41d68bf718b63ba46c64021878e1b2c15b85ff0cca19842849021004216e45c18e99096e3fc46338fb31dd2313a1e3c2b70bfe1994330850919e612fa1e2c3c5078d0fce2d98eb480430ebc1d4819d034a0f1406e8021097e3ea41f98e98a043026c19382dc9cff05b41c38e7ea03f144c7cb501d8282215241dc83d0b0220ea49fc6430c9a24fa80dc1a50b454066482824f128137962948de4a02f0a8c72d829ca02b191450550139fea0d62802c427200919ee2e5867aa02308843cc500f879236b2806c28501b92e8e2e18ba2a01724241278944a013172c73450078496185a802c4251321400e299852101b906560878194a0031b1c3b1c6070ec53f1e3048fc69fff01fc1504ffd834a0eaa7fdc4310ad53fe61c18f598e363d627fbc24f1fbb0d4c1a681270d6e3f742b54ff584ae099401444658502181c232863c9fe70e4c6fc4ff18e3631027cfc24f1f3d3fbe03f84a68e7312bc3d187389fdb1abc30a4feb8bb21c027f4c0f30d2e0bac3bf4fe79ca627aa7f2c427084a263a7f1c0a3039d3b3e2dd86fa9d8f06440eb4dc188d23b3a20bcdc11d8e153c6b28607082d3f8661582a706820ea47efc3b31ca50e461c886e69fbb106430b4b9f973e1bea7edc6c51c193f662ec84670af914be28f852e9a9301946a44fd7808e05527eac54f0d8d3efe7df8fd38096076a7e8c30f0d393f3e1988f2e9f9b3d5c6154fcb8a9a1b1a7e4c46909513f1e13d863c9f8b0e1c6444fc388d218e27e0c5fd1d213efe0eb81db01ee02b236ec01b004e11322aec6dd0d6215727dec2690c453eee236863e8f9f1b4c4a14017802e1f3a7dccfb307513ede0828c869f6b0eac7d9c347069200a27d8c60304913ebe14085fd0c753db67b6834c9f5b16dc6dc4fab824e34f27d4c6cb18813e9e35b834c9f4b1abc37c4fa3861e3d6a73ac08b1ce93e861a083d907553e7e61582a71f3b0d041ec83a89f37156c36f4f9987661fe27cbc30f0d3d3e561278b0b1c3d3e4e221861c9f230d047b3cf67022a0eba7c7c5b5014611142724f8d8b6a110c6dc4f8b892612342408c009f131b0c1d44f8786822f627c2c04f089d3e0e30182590c3d3e062a385a90ac93dfe1c38f6e9efb09ec30482489ef70d041ea83a89e773cec1f44f7986163d327bbc4230c25321e2dc8c8688ab11541a64f75884e15727b9c05108a13dc610485ea9edf0a045834f6d86620ea2296c52d175d3dae2a1812d1ed3109c2b040a981ee02a27b3c3411e453d9635d86389ec71b0c31c4f618a6e1aa27afc5370bd53d7619786ac9eb70fb47ad82d09c07188c30f84471c05320e1d98c829eb706f41a94f59865a0fda683cd070d593d5e125861e9eab166c3634f5381ae08c27a8c24f1a113d3e29885ee9e9b08241f64d45865e35127a5c4690aed3d2629886a49e8f08b42f64b318b5a2cc27a2c3410786)) (q (ReplayFast.packedGroup 6 0x49c37786cb0d7e1bac36686cf0d7a14ec33f867d0a7a115c2bd85770b9a170c6f385e1063e41543538d0106060ea464d81d71d7a190c436467d812a087c29d85590d9a19fc33e855b10d119fe89486ef0dd617a468385f30d5a1724730467d812a156436586cd0a62112c55b8095043e1b3436585590a62112c54f853b2252049c37786eb0d921b3c424886b10d2190c096812f10da20b433f8a2300de1cb465f867d0bda29942ba87c714b119f689486bb0dd61d1488e867d0d4d19fe37786bb1daa0a440ed81dd0c7607d488e453b8d961b342c0913e843f156489486cb0dd61b3410f8481092612642468ab90cfe14a429e853108962adc5118081003a36ec29d8745223a3c7406e467f957231a433f4ab98d961b3455c8a29158243de0228d6a8cff049c33f807321ee446c899912d22830e1c0c4513383062a7a896c17b153d446e36586cd1ad543de35e857b02f62a8233fd1290dd6061c5118a2509fe312c06e867f1e3b0c7c3534c698d961b3403c8a23145214d4225453ba2521bbc37585ed0b9a14ec6f3421f824e1b2436686cf1336247c09688b910e23c7437786eb043e0cbc63481dc9e3b44a437586bd1e3a43242bb84ff0a1a1a92864c0d90dd6140462e4f1da2521afc3758f1d21ee34de18f86a706120c1c69b4f1d8d7a38222acc1270d921b3c8648f1d2236156448f812d225a22e287bc21301ba080487b512d8d921bbc37582210bda43dc2dd85c303221c5c4d245599e3a446c2ac90c9024e1bbc36586eb0d921b3c896893b025a232c11085ed21ee16ec2e181910e2e27c2896d11b024e1bbc37586c90d9e193c4a2812d11a608842f690f70b76170c0c8858d13f5446e36586c90d9a44b278ec6cb0d9a3c7489986510ca6277a78ed0c9024e1b2c36686cf0ab2160478e8ae1223608842dd85c321ee267c0c8858c9e3b049c37786eb0d9e3c74326812d116e08842f690f70b76170c0c8858d1345432636590c922821604437864d10d5450636586cd226644fe328887ea2671b2c36689950c9a2662896c9e113d6193c4cd50c98d961b24449889d0c9e21c204ad129225a44bc89b80952265332e36586c90d9a44d204ac0950dd614ee18f85278cf21a9a04ad129225e44dc04a91330a76149c89486bd01b2432435f913f0aea332a89fc53b0a4e1af40b885788e8b1af43a24527a252149c06e51318b92206a04ad129225e44dc09386bf0d7a44c42338279012a05bc2bc81250402037429d9132a26f1b2c70b9137111e44f63238890a277214c1278892812b44c42338463225e44a435e8029012a037489cc1710b9a15e2893c6c90d9a221204ac1270dde14ec8938095103a0772893c6cb0d921b343678ebd224e44de3268643112d44c635e85770af6081489486bb226201f406e850f0a0e197a89ac9e113d619044f351338d961b2488f889d0c82224a898c6bd0aee15ec10291290a4a12a2893d127106944be35d90c6a25b049c840c3872101279636586cd13ca191c32689dc93cb1b2c36689df0c8627920c3c6bd02d615e40fd81868a771bac29d8f5ca2571af423385770a0212a2894c6bd00c201942bd51278d921b3436791270c8227ac0968944a24f1b2436686cf13ce04b44a0512591a219044694e178dde1bac70b512387a61a9270bc537177e385c40245278dd61af406784670a4e31742bb51218a761ab288fc6c91131447633f9082a0ab1bbc35d86eb0bda379c2ba905481eb03ec07a84a8a2371bbc36586eb0d9a1b3c4358ae1223308842f651178c0a198288ac6050d0a1982889c2b71f39444638883cf1bd10f261e483f6a21f093c755510d8c0a11a431c510ba04a442630286c68c731a1431c4d878036361a883c685160141c6838802887a7143c1e94b6f89722dba882c5db0e0941261009048a2071a1431d51018a9a40ea664c3e705d2332285dc54520c541be2db90ba807f00fc83750ff8a8a382287ace150b5e413e02785649eab3d541d74055856e0eb41d486c3024201543324b558c0a413a0ddd0f503762d5287ec1150232167a87dc5b70ad536c61bf8db0a1f319cc6e950f78dde075a87ac1bd16a943ce6b488a099a30bc413b4af599a22bd2878c62b21b1349631582f11a4943be7e3860700512dc627c8b70a1db03840354e878e220f443824ba99d0e17a25abc38307e92d565ab81b716a906ee0dd8ba8841f083c875c7670f09091612282be99c307fc1d28ce0a1d3100c278845aa1cf032c06c853ea1cb16bc2f950dd80324372871c201035543863c38bb48ef308dc1618778a1bf2cfc59c8d6716794376012844e8f732d0c5998b3516761ee459e4cdf83c6337c0ae50db85ca0c523ddc04102a919563148edd0eea1eec32a50d99bc2116c86bc00d193f004c64f50d59daa0a6a869c4b91bb943460b6818c9b5f0e0c1b9837705460f2c1958dae9a1f03ac687806aa19f181c8128c88a19b17f486350cb89d2146a864c5770af6081406e853b00fa12a2863c4691e714316028826e8cfb0c7c197828d01ba19f431d46078c0e11ac31e50c38a0e12fa860c6c50af142fe140829ca17b181431d50bb9862159285cc2a71b15086610c90b7879a0fd285ac5510af50df61be8c80a1670df46d850b181e613b464c50af80a21e426a8c4cf0d4218640458d5095f70b9c57d50ad89fe15da855c1f5020a) (ReplayFast.packedGroup 6 0x12348b1910aa2cb2d4434a917aa2172ce462e86549b1f363c0b14ee388e2124423784051689308e28680fd00be3aa41818b4301ba355417881f516662cd465d87571942308c8c74d718c5618a45a38d7116a5003e0f780590dd2335c6738ceb001d1ba6004800b0dd131ae34b80f305c60c141808b3b167a459459c8ccf18d645c268fc6971a3d0dc65998371168539960838b4b09d613b48af8b4698f700c4771806898a313b4628473f874a0194103850b1c86037c39f8b3f01fe0b4c56d8b3918f636cc59d4c7b86462e8239fc3a50b2e081c517873f169216640d9865d18f51cfe8c983a50b2e28bc02c873f036a399400c80252215464e02c8e2920722d240128e65036a1cfa76ec7d51dba46463148b509dbb3b748c7d1631671004600880130dd146363ce879f18c232840ae800f801e09ca81ec7ab0f4e1d4c81e518b88fe460c57e4d4180be35028c4c4831699461e1cc81b5035538fe6b28e3ea30b2d041b58b32a30718ac5a8518189de2d4a8bfc0ed00d545f60c18b4089b703f48b9805f09d601748bf800d08062d248c0917d0a12460c3158b3b060e03740ef81f91686136c8bd5183a2e613ac22f518196a6454c8bd517fa2e613ac22c917d99a61eac8b984eb22ee45ee59f917985322d028bbc0f30d3214728bad15316a145ce23d8b4ca2e30b0c189516f86d62d028b6c1f5166d45ae1b38b409e37021c78d5165a2ce45928b4c62d09f2334c675845b0026023a8b3c0f305e611fc5b850c980be040462d4ca38c52328c864516595b6458e14b8b40a2c32ccc8afc575169d45761b48b40a2b72cdc08481e518b62d0a651c0010016328a036c08909d201b28acc5751665455e3b98b32a2ab0f9c5a151538d2e03cc313847d09d6117c66987ab0a392f965f2915185122d025f2cb510c4e2f9459c514f969a12045a8514d811e2d1a8a5c17b1681452631683ff09f21182107cca907ce07941075147865e1ab408082a4a28b1c341ec86750e05450e8a18b1b08fe302a8a1c47308f22caa8a0c359190201340a84b7583762dd26c1cd831301082e074820aa27f25e4458812d122937666ec8886907b40941ba4827907a209c0968838833f16b40cf51058e1a4412899c5b909b944b672a8b8a972b44b45ca84c7169544b626484c31691432e1cd82ac9aef03b46bb90caa25329ec04a8a40a24f2b64563862d1505447602884528ffb012c36586cd0ff91ea63d487a5095d438e02781568ffb101c3fe50cb8986432a864c2f300d92b2607684951aee1472542cac3012a293a540ca810c5218ac5644a81950a189c54050bd8096446a856c40708a1421e33990bca0ab086c2f54dd99bb221527f9c3250496177278ec101210d39462448c1a9bbb314c2254db78b6608844024d9b85020a8a6bfc5b903b135462dd90fe9a870dfc6404d058b66341269bc7191a570c943534d019b36198a637c2c3167d317659c861116892c1636183728c73181431c416782ce062a407c5b508862c144074ab9804a154c6ee90e30b390d262ff8025056e0d246f88d93075e14240d484be81f30adc2ee82df01f202aa301c60304ba203a54bc25f05b52a463278e8a94b30cdc094834e905b28b44168ad0927f14246bf47c19a061f023a2c7451259212e23f848b109524e637586ac90972ae4563482d88fe2b1a3ebc93f126e191c49c4745884e249a37bc4670af5087e07680eb152d04ae695863a812b1bdc3eb8127012a2964095855b043e160441686ef0dd61af42bb87450f8e17a23a2d1290e8a21ca416c7d7024e025452c812b0ab6323c10f46f78fae049c04a8a590256156c10f8c8f0b961f5c093809514b204ac2ad821f0b021b2c44a8873225e038c44d421f8d921f8437786bb0dd61bdc10f8e17105a17cc829881c905b1b2c366853108962af237bc6c90fc21d1445086ef0d761bac44e882d0dee19a432f884b0d422a444329065044e17cc576c4d301f613f429f4a9186161b243658893061e1864421824b05c23544053887a909719a435d86c90fc21d1445086610dde1bac28986970bd217cc2e685c9044a089c40e8d2d1c86219415d8a910772217237bc6c90d96224c37786eb0d36144c2f485bb1bee1bda416c6c90d96224c8978e9f11311f5e8948a59012a1b2436688850e8a323c44347458dde36b46b08dc30f320c243a290828fa7089c2f6441b856e38ca13ac5bb0aed04ae52c86cd0d9e1b2c75e86c9105a04ac576884a8257296404a882d18ba1b34096912f10d20a043eb87d3224e04a409586cf0d963af4755824d0c4a2a0c13a876d0e4217e420d861298bb2964416812d224e0254366812d05aa2202416c6cd0d9e1b2c75e86c9106a20b489780e310612bb662e8aec98d31bbc375913101b9317636786c910a644bc071884e95732af4028911a94b30e1c52c4a65891e2af252cc09515551ff626a845281eb129c25480f509ae1e6a3e3c49b157919f636586c90d9e24ec09688ca8ab303b4728453b898a31ba22bc22d1fe5087e37786eb0b9214a42f441878bb236da04ac127012a156410f818708ae01e408287fc88af15640c3853b024e115c0b58745228114ee89486bd219242b222bd1290d7e1bac69b80dc830f049c37586ad065e061c37586a51a0e44a435e8c5d1a8603720c3c16b030e1d1414c8188843f025410f85592252)))) (q (q (ReplayFast.packedGroup 6 0x2d3c102820704022ccc5a18111019502ee0498b4b04ee2b6c3dc8b3709da03b418a8b3b00b6077c05d8b33040607f45a18b3505e20214063876702d6084205dc093169613b413b8adb0f722cdc05d847101da057c5a3831516760efc0ff8b4305e203c43128e291692022466143bf84ee2b6c18a8b3b077e0b9c8bd43bf966a024c5a584ed01da32b213bc0bb01262d2c129c49716a102ee0498b4b01da02ec2768b4f04a645c456d425381262d2c05d84ed169e081c5a18205166607ec59b8201022203b4065c16b19bd02ee0498b4b01da0c5459d81df019602ec1298b43040607fc1038b3302222d3c5a68ce702ba0bcc3ac87b30f6e16146498bea84a7024c5a580ed019603c20b5c3e722f503c618a8b3b01262d2c07680bb03be0bc439240bb81262d2c07683151676021405d8b3503fa07fc599800f168503b607680f11ac5032e312815f168e0c5459d825315b6032c24e8b51168a18a45a9817b02be2d1c0498b4b062a2cec02d81df02d609dc06387bd0ed21e9c28c84c10bce161c2eb85bd169d09de18a917d167505ae0498b4b16922e5420087a90a31032e3dc8b3702be2d1c0498b4b062a2cec06c80cb08de38a400e8405081e2d2426f8081011239540b58b331df62d0c0ff8207166a16945a785891315094e1298315194a2cea129cb4d16a230140008c9682f7021c0448b3d0cb62d220afc09302be2ccc0fb82050bd5057e0498b4b02f62cdc07884eb062a2cec02d81df04ee2d0c0ff8b35010a0efc0af8cd719a645cc22f415f862a2cec1738b3f01262d2c0bd8b3709d603c40af8252877f0c548c18b3a84ef024c5a5817b166e13ac078831516760bc48c1800e82f7024c5a584eb062a2cec26d81f503f22b6c59a8b4301da3332049c17b167e024c129d17915b505ee5a8809315b61ee459b83151676077c17380ef02f611c424f84a1168e2d1431583ff21b2360413b417b81262b6c5a8831516760efc87385b104a61e8434a8b5302f61cac5a18b41052e1f4459c472b862a2cec173820716821ee418a8b3b01b2035c14b8b390bda08d438782730c4a1a3a0bdc1df168205ec3ea8b3284a7032c1df90e70b620c5459d82e716a2024c56d8c470102396c62e8623003a00ac59c823515fe09cc3b6872b04a60b0c59e84e30cb619745a9863b0d2a280257fc6250c562bfa1dfc09315b62d443489163077e1e846238c5d0c4621aa57fcc49168d1e8618a8b3b01262b6c5a89163167208d4185829d0f722cdc07782e700b6077c0bd8b330f421e0c5da8b4303fe081c59a8b4f010a335c3ea827709e609cc5a38b490c4a38a23d0c31516760b9c69343bf96a2024c56d83bf0f423c045a68c4b09022d1a3d0c045169a12045a3840515fd0efe5a88b45091a2d32049cb51062a2cec6ee80e9166e07dc0fa81f916662cd45a183bf01261d5c630800519421ccc3d0862519a1377686583151676077c6ee8b470c56121486c8ca585e22d0c8858ca51a1937766ee8b490112432c5a68c05862a2cec8b88b4f093234343968731197e30148858b429bbb0c5459d90cb03be3774238849b168a00cc8b68b53192e45f6176865b1679325e18a8b3b00b6077c64b8085166a07f48ab516d85e6328a6eec315167638a43128ddd168a00cc248806b0e5a32dc6678b3d0c0a196c31d4ddd9c52134470a86051bb9432e06c80cb016e45b45a99171169e13dc2798b471692432c23884911c522d1426886730a7d432e8b68b53016e432c8bac72d1a1945c618a8b3b03be08141038b331a222d0a8b6c0b7018a0c5459d81df09f62d3c102915684ef031418a8b3b0c5609da865ccbf19da02dc18a8b3b03be442c5a190cb169e08146888b32a19702dc06283151676077c2798b4922ae07f459a865b167a08e4865516581de03ac6b1cb370f722b6a3c9c2eb0f250c568a883148f4301a403780ed092212145a58b4518962d1a18acb39062a1e821dfc1f703ea0efa18ac78115b600c407580690e5a32fc8858b4106d62d445998d63062a45b459a510b840607fc1dfc3bf166535c68b58b429a4b1da43ce4c6f8f022b6a3d0c78f167d0c563c78314877f32ec59a43159a4a2d4c56d80e91686077c06c80d7167e0ba41f383bf0f421bcc3c58787077a32a418a839905821a445d0868f167a18dc1cd8b4721be2cd46378201169d349656d80e916861e3c59f8695176a1e0c8a887311a162ce23c7c28d16810efe07483e70f1e0efa637c0e903be121427b874305d20a1c59f47938d2a0c52337c06501ba390c171830505f62cf459d8b3f047235c413987750f2619ba611c4e709fe2d2c24b80ed0a392bf6242862b15f92bd61479175167d1ee626d878185222d0226dcb4d22162cec5a880fd00be45945a2848d09b62d2c2818781168e0ffc3dc8b3d1d520c0c5a18dd7169e13dc69247b996762d443c08b470c5645945a2848d15ea333a3c0c4db1696127c63744dba2ca442c59d8b5101fa017c26d8b470a1a308c59e878101ba35540fc81f50f711e068858b3b16a20bf459f80f30d32458c11c82ed168a2ce462e803d058645c43c0825298df2cec8858c23167a08e45a8916501fa45f472d80811672317400e802b1da21894667876d0e562d04129829918dd442e8859165a2fa01145a880fd0102311c24e8b4b09b62d1a885cb5116762d4c5a29165169a) (q (ReplayFast.packedGroup 6 0x1182102c005168e023c599810b003e024c06f80ed01ba2d2c28084fd169e2f8c5a442038322023c1a2903282f31e0459d4161806603b46bb851b16921304467411d874a2cf2002c08f16660ffc085800509ce142c28284ff169e2d245a581f1011203b46734005811e2ccc1ff8025012600142378625023a2d2c0b08adb0f72103c59b81e304fe363c59d416182f22cfc8b28b4d02c231843998d8516a105e608e8b4b004a0014237801f0126041c0af8d2d222d0476012800508de18941ff80ed04062d3c5a6805915b605e40b08495167e1d5c630811d19421ccc59d8c1f00d505e65a6816118c212543998178840703b4012800508de18942a8808f16660ffc0858a2f03e213b467380850dd22cd459d812109410016238816118c21ccc1018adb000a2cec08e8b3f02f34594686411d812628bc0bc82f90f8a0a6408e8b4a800b080c56d816118c21ccc3ab8ca108e20ffc0f58005167e02dc0bc420382c21d643d784710f72127c24e8b3716962d145a6827704062cfc0bc82052301001623883ff000a01aa0f5d09f000b00141384161811e2ccc085816082f3023c599810b02f20bf417c82fb05ee2d4c59d8b43167a2d443148dc903371d546674179811e2ccc1ff810b003e024c06e87c51a82037c0818b4b15b62cdc0f1815d19ce3184000873304a601aa08fc78f167504762748b5308522d22047c3ff021628bc08d811d023e2cd4042851903d6023c5a982fd06120c0c1838b3f16862cf459d91650736016c0bc8b470aea2d3c7358b49033613cc65941798a32023c5a9830716760c0c59e823907fe05e48c1827282f314640478b53060e2cec08d8b3506122d0c1818b3d073608e41ff8584811f14640478b3f05ee0be459e8b3b02f21db41568625199d0ab60bc876d0a32023c59f82f916760bdc59e8239229a14640478b3f05f22cec08d8b3505f62d0c17b8b3d073604741d8866918e21c245a78b510dea18a44b5417982362cd428c808f167e0bec5a182f7167a0e6c17c8b3b04720ffc156408f82f22d1c0478b3b0b4a2b6c02b811b166a14648b281eb01b602141ff802504fe137c2378cd708e21cc46864179811e2cec2d28adb00ae046c59a8519060a2d0c17f8b3d22ca07ac066808507fe042c04984f90e8e30a43c381b50e820f941f38b3702f22d023a0d1650f262d422d2c11b166a14640478b3b060a2d0c17f8b3d07362d0c3dc8b3707ce45943bc828b1671023e8b281eb02362cd4042808f169e13ec2d28adb23224594770918e8b4b07ac2d28b510e7f12645a645a5a2da2d42047c4df00b645940f5851902362cd404283ff0e8e1e1c650808f1686169456d87b9166e2ed434a8b508b4b07ac02d811b166a02141ff8cd70aea2d1c8c49168811f0c0459e8239011e16920f5c519019a046c59a83ff003e02cc0f681e103d62d3c59b8b4318b61ee41828b5315b62cec2ba8b4723122dc2395d17316e22b6a32bccd3214d146628c85bda2ba2d0a2c2c76d055b336c15645198a32147408d8b3522de2cec08e811f0b0a016c51786c70cb21d0459e4585945e16145a784f30a5d161651785750b0916962ba8b468b0b2d1c278852f9cd62d2228ec01f0126037c07680dd0a062d2a28cc11b166a45bc59d801f01262d4c28c80df01da03745a584ff0a0213f45a38b4f1692162427a8d250b8114665a9811b166a07ac8b78b3b00b602141ff851909be031c66b876919a614745a3862d193e118228ec11b166a07ac012801f012615d45a786f50b822fac2c3858916962d246dd852f0bcd146608f811d145e442226fc11d023613ec27c8b4f18e22d1a26dc62716a1128631a86c687ff0ffc3c78b3f05d235c2214c657204510461d28b34881f007c0808d4e8803057463190a687ff2cec1768b3d05e62d4c517865920450efe0f9836986d22d0a18ac62905e609cc3ba87af18450a6627784f916961f145a342038f6e1d7c5a2820321522d1a101c47101da01c45a784ed03ce146426082030bcd01c62388b5122ee13bc0388b5284ef03b42898b49172a13a428c40718412144c032830b04ee456c038427796a2019413b8b4300fa316a13bc69901da0f9c5da87850ece3c1c8ac40718412144c1858adb0212316c8aa8070840b143404982fd1a81080e2c385bc82d72cec11a8b47011e1dd43af84f90c5a453c22f415f85fa33ba05dc0e900d501665a88059081a2d242028b4507fa02ec5a584df172a13a45a5848901da14643d5879508522ce414a8b3f0d32263c088c7190d5902ee02c801d0202020405d914b166502ee02c8405168a2d342468101003a020420887b9166e056c0c4829705320e4c62e8621167e25cc1f38b4321922d4c3dc8b3703c60a4414b8b3b16721f5478a40598a161ee459b805f012640e42ba8b4d166602ec59d863716a62d44088805916960404806405989de0162088c09305c60bac0b5405983c601640768693092640f428e40bb822202ec5a5850b0f722cdc049815f05c60b9c0b5cd41167d057e81c86250aea2ccc0f180f1168603b478d8cad167a1cfc59a41118f722cdc2ba8b3303c640e431280c51b1d03c63ea8cd081771ee459b850b0aea2ccc0f190390c4a017c049810101762d4c06e816306061d5c59e80cb9942333a05dc7b9166e2ccc0f18edc8127024c5a580ed04ee2b6c3dc8b370176) (ReplayFast.packedGroup 6 0x2d4434a9151198e2ce2001c0630126000c5a58cc5169201f40368b4680fb000c5a580630126353a036c0031696018c049806d1a962d3a036c0031696018c5a8801100b22b6c04980dd0a062d4c31382eb19aa01b45a0400380c60044185805915b6024c5a8849701ba04845a3915316a6143c2848b4f1692057c8c28401214e000c3af873700b501b61df81f1166500460088b3e80b711fc8bf401196a2047c00880930c5218ac5a98b4705fa3522008c05915b6016c030806300ca004459d8b47090a2d041498b39046a00c4035872d0f2e32dc13980c508bd016e02d8b5300b22b6c049807d167601b469680dd167a032c6678cb70e5a343402c873f15b501f6140811f00b62d4c02c8adb01260bcc0368d2d01ba2cf40658ccf196e1cb403e8b4709f202f203ec05915b63b8c02c8d0d15b501b6179805915b6024c06d84e700fa02f45a387c50a1614145a58b4f16921a4c24b806d062a07b40f98239166a2d0c59e83a505a608d459c40bd890a1c7a03ec05915b6422c085405b80b22b6c049803b05fa2d2c06e80ed09ce14342848b47169234843cf8ca11bb600c459c82871676016457e8ada80b345ec8b1807d16a6017c02c8b4b0202024c02d84ff01ba2ce40bc8b510d2a0b8c8b287b9166e18a411a827318da33ac1618783167a2ed41808b4280fb017c02c8b4b0202024c02d84ff01ba459418587b9166e0c0c1848b4307ce458c86f407181e206aa02dc059169604043dc8b3700be024c5a3805b00e22d4c28180dd060e0c0c1848b3b167a2d0c6678ceb0f062bcc8c74071a2c62ce43c0816a80b704045a8805f012618ac3138b3b16a60c1c677405982f22d4434c87b9166e0164599805b168e01c43c487af169a124c5db915e80e31ee459b8bb50b79016e17384eb08fa18ac8bb87ab19a633ac6ca405985ce45945a887b9166e078c02c8b4709d611f48784059969a02f43dc8b3703c60b9c02d8b510d32459402f849318a22d3c02c807d02f613bc5a98c5b00e22d0c87087ac82f70b9c02d82d8817b1ee459b81e305ce016c8b28b51017a2d34249903d22ed048659f869922ca048411d82431672331c59e41218a0a2d242858b4f0a1a2d4c8b2800502be31bc24b812082bf07c40f983708243015c04482eb09ce347c68b8e550056101412040f187320ef205bc03101be01aa05ac2e70e6233ac0f540b3a2ee2d42037cb3303de455a008cb3322ca2cfc0768b4b0126019c06587c5168e121405b80b3016a01bc5a78d4d00c62cec3158011231a116a037cb3322ca2cfc0768b4b0126019c06587c5168e121405b806f0216117c031862b167501be242879d0ebe318439b82a9000601ba065cadb22ca2cfc17e82f905ee2d4c59d8b3d0c52333c3ba875f01962d1c2428bd68197459459f82f916760bf45a9862905ee2cf466787710ed21e3417d8b4301e200140498575169e1bd468c85c107820e642c380ca81e32ccc8b28b3f05f22cec17d8b4305fa2d4c31480b301e1042e04980df01da2d2c8b28b3f02be2d4c3e280dd168e13f404784031691032e0d98b34811f121471b403b820e057a006d16b167500165178005168e080c59a81210246003427c84f10a5e2d4a006c203166a023c59983ff0216007c049800d169e032c13b8b5302f6143c06e819b169639346ab8b3700762cfa0cdc0cb001a2d3c0cd8205167600145a3808f16660ffc14c8b3703c609fa14cc005168e081459d9173003e09dc5a9800d169e0f4c59f87b915b6460c57d4277819600345a7801f04062cd414c8b3f1aae2d2c0028b47040a2cec316819b011e2ccc1ff827703c62cdc3dc872a853300145a38205167618b40068b4f0196066c0478b3307fe007c13b81e3166e1ee46eb8adb22ce2d2a065c205167600145a3808f16660ffc14c80cb055a2d4c316800f16860bec1808b3f167a31ac6678b4b0eea1d7c27a9149169231145a240cb840a2cec0028b47011e2ccc08580b322ca2cfc17e82f702ba2d4c59e87570c5a032a156c08f16660ffc085830906062d0c59e81ef1a750a660068b4f04062cd40478b3307fe042c2cc8b4901120a641568b5306122d0c0f78ce6855b080c59a800d169e16645a48587040a2cec0028b470c5a12c214cc00d169e023c599810b016605743a887a504062cd40028b470b0e16645d98b48840b081417c8b3f22ca023c5998305168607bc17f8b3d010e0ffc0858ce6840b00345a7808f16660ffc085819b040a2d4c0bd8ce703de35c2102c20505322b6c0028be5168d0a660028af5168d08160068b4f0336023c599801f01262d2c6eb8501166e03740f1810115b600345a78203166a00145a3808f16660ffc0858ce70e86022423c8b49168a1664622419b803e024c06f80ed01ba14045a5400d83362cec0068305011e2ccc0f88203166a048c09083ff021628bc1028ce7010e022459e8b490cba1b1a102c005168e14745a984db04090036006808f04062cd40908374801b00145a3810b011e2ccc15487590ebe066c59d81f107fe0a3414c8b3f08b245940068ce685330a445a8848515b5066e1568b3f000a2d1c2078b530c5a0a640478b3302160bdc59e819b05510a661028298881f0ab459f808f166607c41ff810b05fa14740bd8ce6876318b413b42ada2ca0a660478b3303e200145a383ff04ff460c13bcde121ae))) (q (q (ReplayFast.packedGroup 6 0x8ac2f540c9819e36b41f085cb1ce61c3c40d85eb1fb216cc0b68230818717441f08af081831b4c35986850cea1a3434589f50b961c3c1b68dad1ce639a44eb83b307c225ec4af839d054e0fa4369880d0d660c2c18788ff0f9e2a5c4638d13126502f6012801d029d02e62838e5e8017002c5b28b5d05862d8205bc52b18a902d610081b281670d04720409386520fda03ed14309162c8a038c60b1fa901be320869a80d3445c16d86691d25016e15b866480b312e4332401381923edc08290af09c1004637684dd1a66138a007c3091a4500360de8cc88017002c5ef82c7179d002e16482c5179500263ec8bd5135626da003c68f0a121992002c0a31f69000e2598dd28003001408f8b410002001c599805915b6000c06f80091672342c3968cbf0182058a004c00105ce0a4c59f4005967e00041748b4305ce0032000c001000a2cec06180071666000c06f80590ee62b6a002c0c3000e2ccc00180df00b22b6c8a88c7b167100060008b3b22d60022000c005167208d46b98000800b00240038b330006037c02c8adb00ae00141f280010e5a1ccc0058767166e078c10587bd010a070a000c00301be016456d8069001e0004009400b87de2d02002c00b167e00240038b330006033402c8adb0126004400981e903e2078c59a8b4f166e3934007872d0e6e32dc3d78005168e459c5a986ff07c634bc08e40058006001c59981e3166e39340f88b4f03d22cd4064805915b60014517856f00b601bc5a281610d322d42037c051080a31f202dc003000e2ccc0f18b371c9a01641298ada801f000c0038b3303c62cdc0078e4c8027002c59f8007166601646078ada8023001c599800301be016456d80b90ee5002e0038b330006037c02c8adb02063bf459b4009800e2ccc5a181ef0006037c064805915b600140058b3b0022021c0448009167a2d241218013168a42bc6af8b38802700440048001000e2ccc0f7800301be016456d8013167e041c5a5848b0e9d004e0088085166a00240038b3303de000c02c8adb000a024c0098e4d166e0f9c0ae8cfb0eae06d43c580708027001c5998d5d00b22b6c39685588023001c59981ef0006037c02c8adb00ae1ef466b872d0ec21d4c00980110ab22d12009c007166607bc00180df00b22b6c02b800501262d2c7268107166e2cfc65d83e71ba22cd48c3820a8023001c59981ef00b22b6c00180df019200145178b4106c6004459c803104a6345a008c23b1c7d002e0038b33168607bc00180df00b2344456d400780b6004465b8003000e041c5a580df00b22b6c517916f16760cac6978013167a0d0400582f316a61964363918b0ae62d1a005d16f1676004465b8d2f167a000c003832b0026016c0818b3701be016456d80571b6609c459c800b05261ef458381e10821016e0018e65000d004e8b78b3b002232dc6978b3d0f6a000c00380df00b22b6c1698b391b661f4473280c105e62d0c5a9902b0dfe1bcc2df8b4e80231cb40018007020e2d2c007c0df00b22b6c5a684951a19001e5a6805915b6001c24c8b50800f001c5a38575169e016456d8b3f22de2cec05a87650f56003c5a584ed0165003e0038b470aea2d3c59f800301be041459b81e704222d041f38368800f2cfc8b78b3b05ce001c3968797196e453c8c1827300261172003c05915b62cfc8b78b3b0006037c0648005145e001c5a78571169a120c05b806b167200cc076823f1c7e2d12003c2e700b22b6c00184f7001e079c59b8e4d22e6016c0f580071b7e1dd2007c00301be09fa001c00f169602f40018b3b0022016456d8b4d092a02d43d580b2801f02f403e8b4700ca00440018b3b05ce016456d916500ae024c27f800f16a203741818b3d010e01bc66b8f1b0e6218946ea8c4b168901be007807d168e019427f809301ba0c24037400f96a2003c5a4808916a601f45a384ff017a00440018b3b05ce459404986290cde1c94037cb4303de07cc8b0400f96a602f403e8b470022000c59d82e700b22b6c8b280cb1686003c714847116a201bc651857503e62d3a007c625000601f45a3801116a6032c5a180bd16760b9c02c8adb22ca003c5998575169a2d3c0f98b510932328a076c3651681032e03e8b4709fe02f4049866f16a102f603e8b4700ca00440018b3b05ce016456d91650126139c05e806f1686390c59e80cb169603b40788b5318962d1401980690e5a2d4465b8629199d032e0658b4f0022000c59d82e722ca016456d80bd00de2d0c03e8b4700ca13bc62d8b5281e3024c03e8b4700ca03b4273801100062cec173916500b22b6c05e806f1686390c88b40ed81962d3c008800316760b9c8b2805915b602f40378b4300fa2d1c0328c5a819700440018b3b05ce459402c8adb017a01bc5a1807d168e019404984ed09f613cc5a58b5316920c2466240bd80fa2d1c032805915b600440018b3b000a024c51785730aea2d345a784ed09f613cc5a58b5316922d442068cc509320c0c59e8d2f196e1cb484f8dd500562d1481287c9189501f605e80c300f902f602c8adb002245940018b3b05ce460c05e8b50818b3bfc787407d8022000c59d82e722ca01f45a984f9076101f6008800316760b9c02c8adb22ca2d44315848519aa2d2432d8b3d199e32dc8ba406d806201ac3968ced1c71000e00182ff167a0c1c5a9801122ca) (ReplayFast.packedGroup 6 0x3872030c71909e9017e2c384be802f005c0328061018a018c3ed401781a6005c03187e0802f1b4c00b8ef30fbd005e02f8063002d1f7e3ef8063870e018a4c7c0a705c1018e032806300c22be42bd405f80ca017c29b84a892f716bc2f4443d887a36a24b5c6050d0a18fa4afc5af1009243615e83ae919f013c7e948c786821fd2446c5471865091632f86650606091242bc5231a3521161a2876c90770f84882401f804a007c6a18c3f1b6120ce37586a6902725b4327895681cf039c5b580f316c5039e07280e717cd203628291008fb30234000463585862d62141c49d008a0a0c0408045093a09e420282811da6154481c8e088507101424e80452236017c067902508de0a0c31a87b88fab11dc72847d3982230842398c268b2b1654283903a8fa302cc1d481b28f9315ec77f86c50f711f16618856a8f7b109c26747b99faa41c23dbc6c70f6715543d947b5844216cc0eb47b38aa600a20fdc5f303f617a23d7c74f07811cae387872a8f572bbc87186208f53016c2848df085db08ac084423984720bb415547a78c1a0ad433047a580d60fc401780008f430adc16e479f931a26fc21289c88f3b1b346d047518ea2315a3ccc24f19c51e562a685788f1312ec3c44793858a1dda3c7c0e51acd1e36419812d10a11e2e48289090c82240a3c4c5a70b8a16823c2c70d21411e0e2708d1509b91e062848eca8ef30ad430690668eeb12e46e941b1836206bc76d8123004a0364237857e8ed315142b290bb0ed243fa3b9c07f21a11dc66f18e6f03851db60b6838706e91da620290388ecb151470890bb026e10142b24761a04a00a43068bd88cdf2434840866e8eb3142425f4757895a198a3aac025003a055a3a9c0c10db51d4681c8efe8e9f1a246e947478bce40ec2bd473fa04a1cfa3a1c25504c200a23a0cc7321c51cfe65c883c8e6319bc42241598a8a0562395c7051b8604143cc4725910a20d4096885288b3116470a471f8d66411a389c6c30c751c2667189568dd31ba45dc869517891ba634c8693177919be414812d10ad19b61048ce88c5b092c671462b836e33a222cc8030b8637120a2c3b9212904de09b8145005104160828458896b12d455c453981d63432208c71d0821118638e8460819714e406546298b6a3fea303c3832221175e30291028ba32794665457586520b6a1f8c02d21d90bee17d83f084330e1410c41eb8b6215d2055c1d10155071e0e381ea8b83151487a41fd83fa326a2dfc345205913be2778fe88b7b03ac6ed45a58d9e40d22c2c5b11d0115d638e8ec08ae3197c332850d163d035607b80d48adf013463e4559829e054c0278f808a5f060478e407d80fa450c241847b08ea2c6203ec07d0a5e123c2438b208a5f300424a8b1680fb01f4601451d8db61abc3598613069e106409385688a370c34336869c8a3319a47d743d386163c2a111c32b04460fea0b1d08f07a6058a27ac6cb0de113ce38e85b31c5a383a26fc42d0ac9136e7d0834107b23b9a258c1930b1912860938ec688ff11a478f44618b661f4a22fc66b0d35117628985ea88b7088475744598a06003a214cdad001e3582208c5af1e8d062e366818a881f1c642d88f4e80fb01f460d40938e36024a200cba90a7e17a21ffc24f1c55067e63284bb01ba175c0cf43ef811a0b421f1c6851ba50f4e2818f591bf2041400743c9887218721e0c6650cbe0efe181868e80df19ac03743bda2461ab21d8c5b50ac90e5e15e8248870317dc73e43658a8a38442b2804f089e102c202857b06ca2f621b8c3c306821fb21b4c71107910d8e7d3861486bb17d43578e790cc10c5602c86c121a50bde2a38fdc85e7305c33242e39fca266421189c085b320846c642ad9076210a154c4390c450a662bc857702de395a13fc08b058a2d7a13bc01b00460542139c0cd1ea509c601180270dba380c228425f86ae391a129c831110204b4427424381ee02ba120c04b1b2d08fe0ec804703ad08d6026804903b5084669c90a6841709e4644420582323c22101c5c90bd613fc2be41f1870e05b4140810b18760ddc2bd86bf0d8611ac817822d00e606320f6c2b70692008479141ad822a06b20f5c11503ea06b2055c0f7008e02aa085c28119123ba40b690570d8a1afc36185790af640ac285820708d6037481782fb00e6042c14d41e98cca0b7c2848ecc8013002457181e90ca2192c50041e995c6281c3078ae32029078e01382bf06061d320dec60d00b106ae389839683370adc16f41978e3230f20c5c719103d05ee8428f831ab63a5c7de417982d2392a0b5c6732135058e38d83290d59058633c8d9882bf11140cb415d8dda13920a1d0b3009a0df2090c3390702050c1ae411f86720e043f6411d8a8a384485d8565028a04dc23590250f91030608e80c11ac1047636986d1102627e4446816d050230ec1c38e090af632241bc85c908d64094039810b031a2f4c14d410b809a010c0c540ed86720e0464440c18da61b4406089f90ce603b2078cbed17c20e6c5d640ed8da203b41c3888c81db1b444fe86d313f20a046c886d10da627e4140860701da042c4f988130d5e11a407889a70d8a409487a89db084a184a085c6d10da627e414088130bfa181c078902504d20a84022862081e31b44644888c81db1b4436989f90c9a194c4f98fc1134d037e12f8db08197)) (q (ReplayFast.packedGroup 6 0x15ce36085730c791c4e03d856f8502421a2b5c56f0ad5191e1928bbe812302441684169840e037203dc6d700f605a400486430c9a225c0f8c16d03e20e1c03f8dad0b9635847ec90d10196003a0b4c64700f619343288c1310de0e0c1408fc517621b0c03981688c8f01ec3288c1303622edc085c387021510a629287c501b90f8629284aa838f39cc2878b0081930d041e18ee71e8901ee36b807b038e0024064889103e305b41c3807f21a208b4115821b03e209f41bc905719fe0a8a0f8c52501ba119c37240c99b5a172c6b083e107be14942f580c9112208ac00741c780f62244140816d070e3f141bc871321821bfc0f8407b8c8e01ec447864700f61b5c004816d070e01fc868822b08522814116897f0f2a42040e3820919d2258c1a08df5075510a67ec842880f7194c03d8c3e8f9305bc3e442858b821d8203dc07b036207c203dc16d1aa611a43608ea50c7a17342e4828501ba149403d8fc8885710ac26e4c5b827a00a2628c22f07060cac1fa4c4987860fe20b2c34502c91cae387872a96472c8c8684c3f982621aa618c3c307063dba26dc7b709b530a60b78b3882d30a046cd863b063a0cac343816918470f3406e416985460de4195816901b90486132812098432cec3dc4c1f93e6169260dcb392165305e1878cfc98270a043028e908baf175c5d09114981f14c44c78fa9175e01448564bb38a9e2eca604c22f1915301608a8150802312dc0084c01897a016a5f7c3c516992f3e1c98bce936316e44d84beb88d615da5f3c60517b12f9633986828f2b170c3ca4bd787d608245eb4be38e3214c42d885f297bf08fc7114bd79d9e17b25eac0a71afd2f4e19090d51af92f3e38e8e82979708840eb44f3844e13cc2304bc58d0e1a2406e41638726058a5dec14d13e514762a2851c96d31b3408e87688e571cac3804559a1fa156218cc319064603725b3c0cf01b208c2264c5d901b9130e26484c509862d9a264cbef09922da23f0c7e103b52ee63028f8687a70f4c5d74bb78c9a21ba150ce2f1ef2263a07fc2a1053a03fc04041b186da06c2424c41915f920ae424882a96b30cac5ac47c5845e17ca00bc0170f892c9600b8b248f93005c3e44857802e215a395c0170e551ee600b87b88ecb005c3b24761802e1d822b7c0170add1d0e00b8742826f005c09b473f802e1cfa2b8c0170ae110a600b8428833f005c0cf4105802e0412279c01709e50ef600b83bc82c7005c0b14bb5802e3512179c01705e5047600b811c83e3005c0f840b9802e02e2138c01704e1081600b82048ec7005c3b14bb3802e400214cc0170531042e00b810a9763005c8674161802e0582002c01700092ea600b8cc496e3005c71f4b6f802e42ba01dc0170075003e00b800e907b005c41e4b6b802e31a25b2c017205d2d8600b8d5a96bb005c6e64b59802e351a5a9c0171d0d2d4600b906e969f005c8774b4d802e3ee25a5c0171c2d2d2600b913687a3005c1e84b47802e420a5a2c017215505ee00b817a9687005c7da4213802e084a3c8c0170f210f1600b83c49683005c810433d802e0cf259fc01720052cf600b8de49677005c81247cf802e1f3a59cc0171fe92cde00b8fb2966b005c7544b33802e34b2598c0171cc12c8e00b8bd29643005c7134b1f802e377a40ec01710392c5e00b8de6960f005c6eb4aff802e30fa57cc01718b52bd600b8d4c81bb005c06e4525802e1492014c01700512bbe00b8c3095c716cc8084849825a2122433c42710cd275e1a083d90ed906c63879009036126c600b80a71c5e2ebc63390ab03b506c60d889a38b4e275a4cfc191054e33da4c5c60520f9262612783628d0b156c1a742df814e0b7a31ccdf70db5165e2dd84b0836306c42cac0170b622be20d8c1b104eb19d438687850d4a005c3818d9d0e01075604581d483633bb431c8275032216544c5898915f61c5c2dd85b3036116560048ae304ea00245778595084e26c22cac1fd084e06442ca8597024640fc57845959cc6268438b85bb0af109d677682750b2a1a141f186c10bce3cca31cc63912a7179c1f1459580122bd40048ae304ea00242258afb0dda2bbc2138aff207616546d542759dda2bec37782750c0a1a141f186c70bce3d8a13ac00915ea002457d8ae30012112c59084ad0bce09d42138bb112a62c5c4d14953963e109c4a98193160d09d64cf854304ea162a590c00908962bbc2138aff97622bfc4d18b1f92aa064c2d988b695ff109c57f8b179cc62682583ce630b6622d24a9c4271cc6254a57fc4270b96162257ec5f50c252bee00b8af98b961cac6b04af593220b544c64aef801226b416a89a893633a7c4d84ae393360b544cb4adb884e398a2c4cc13181216245d84ab9802e434c0d48dfb09720e94179866318b614d404c874a952f0adc7c4805a945f19741d740b181623a540248622940328041d290d2940312e402c86630c0a36324fecdfb16de1b042d584b900b233842d049f9933640144d649f587b23dfa4f9c017182d275e00b85c70e56275a4f2c1351391276e342909a93af171c71e49c9802e404a3dbc01704ae3fd430587b69383026c3d049ab8d0a1c024ccc2a705991ece00b8b311c0e0acc3d947e1a0ba07721d8c43107611f7e0758d5e867f005c0a3833e8fb71c74069c22d07f1031638e8cd880cb169c41040638b52) (ReplayFast.packedGroup 6 0x50c6d88355071a302438e899518e2306c1e683cb01ba14944d485b10b9238624d4c38d132a2b840a1871d1b620d546388c1b07960f342928c0901ba099c6ac89a8932b36c412b89948ccf14143334c1b87ee0a1c1bc49a988ce128a4cac1430b5e26544d48564976727cc3dc4b898b761bf2135c25702861b3c1354b71896e19924efc545183d09ae60d8b7104d5174e25d85d29233109c4f543599a622822135c463094d096e1ac825b04d624623dfcd750f7d220644089de91df108c21288ee965f056420287c4965b240c327890887bb12dc6c9414387ba0ce436781432166095c3dc860b0d8241dc4f943dd87ba42ca58cc031042114fe280853e8c03180476844978f7e36241adc49706b61264246849316312cae3028add95ba2ecc0144b1d972a44b45c4449786b6125c24784871659125e58e849518191226012845086b7125c1ad848909162cba1adcb2b0922309a19ec33d06b530460038660963727cc33044979822302c24b8b1a9913013c2284c85804a00740a84c7d805e00b40004c098e3a30221adcc3f06b531961258ba48f2b05b43ca4c55903a08fa368c6d120392fde0d889208db33ac436c462b828a18ac67c480f8a6e3802301c07b191d110e2dd8f70802f203c221860304da005a441cbb50d55217e647885e874706441d143d387a6263a3c6c78d1105176e2d98afa8993176c264427384e62c7a5ebc1b113392d86367874885670cec15941f18bfa07c222cc5a708b1212e238884a969f1c746324b178a6231523f1c5ad0fc52bde2e69054896b16ac25a49af836226ba43cc60110f118a62a4862883d307a43304013813a004a2efc0250bbd2b8619c9140833f15340cf49e58062339213fc30b04fd09c600d8270841f03bc107484b892e212a4e5c04f08a521d6212842310e9221e2c0888687bb0ce41bf828106ee1b3c0b7841716710f6e1ee83db01b926a61c686c50a9615244e44995887e10b461f8aef15cd176603d86da87a3368c2ec83d084f7089c2d98bf720c9092613d8248871f14ac4ca42b3871e27948204249856609224cbc54d0b863d2a4cac4391c0126361908bce8cab063c089818c8acf184432a44df95de137c0a78029085a005a26fc56709be04da4bfc469169d25ce0d0802892a3069c2d1491b8a6e172c0c38d611b5a224400785ea86c30d64132825712310d661ac8361028e0cf21afc33f06bd246619f833d06b515762c084210ab915ae221856a877b0ef416d479f88421e7a475ce15017a1f1245ac5fd1f25225e0a98000911f1c6469448818842272a43fc58110fd21e6219861c90ef012402681dc8427084c0ee486f80522d847ea47dd854a0d9c14f4449804a154483b4435886a11222b5c5b70fba188c09d856a90db0e0c19080c480f701ec431c6cb0bfe37bc6d484c319623e0c42d8b6f16e210241a0824490c33c0442dcf8304d200a2418caef106121062a8816f0af520fe2198c20889317f42248c60906304dc573456ba0da1b2c30e86c10ad520be2a291388e8f1b2c0cb468380fe0e1c15244c38d9617fc811440b8cee3b2a1decf3f05b907c6300875080f707c413a807a83e30ef40f8840b00f5113e216876088171b343a441f183e20ef403d8683098615142e08e1502b2223c86e844f029e102c2d247138d9a2082261c5af0e3214dc4af81fb16ce2ed45df41f18e260ef42d781f10ed10ef603d84c3077a1a0c03d84c30c8e1d1c0f8888f10c214dc418882f06720dfc44b83b318e20dd2417cebd02a600044178877011a20fa418ce95007e12aa3a3c07b09861d1c1dec5b30a6e1c6440283bd0bd11d1e3a3864300f6130c323871303e2210444087130c8601ec0f8853711361c4c321834b06720dfc03d888f106221e463e84271e82225c25683b30772371c1ba885b1db62bda420c6431102190c418884f1ea221023a3c4c30d061c4c32181f110c5130e261886f116a192c4d7864b0b661c4c341886d00f61c64447886b02da08843ca82030be617b43a385bb0b9a321458b8951057619e4331486f8e261a0c261886d00f61c6445a864b0da626bc475886b023e0ecc37c83e917ae19a4185886e91d7192c4ca88b30e261a0c436807b12322b8443583870e3234241a7824b06620ccc8a387ed12a20ecc62d8529112d22d638984c3140a26a478289dc90db25fc3258972898719443898643132e01ec38c84c30b6621b4736891a90db1944389864300f6223c4c6842710da0e1c0b68221193a049c0c444c38ca21c4c321899700f61c6445a8c8912360dfc06f88eb111e112c4c684271d3a3d0428984ad0d5a0cbc05784c299131944389864300f621b40b6888f0f2a26347b589a098fb213c06f884098f70c942ee4aff84ca095c57f860b0f7131c60b7914098df10b45a04c6d8b4e1bc2635c3c31ff102b600c80ac8d0701ec6358683065a1c6c3568383065a1c6c08283fa98d73fe403d46838d0601ea634c21507f1091e123866298cb08b48724c6380960772630c6cd15de2d925efcbdf03b131761ef80dc98b70f541eb80dc987f053462d4bb78b6a2edc2b38565086204da5dbc5b50a922bbc09b84450ad9090626e824109c12ec629480dc96031c647a44963a09e159a44bc71907d20c2c35648918e322b9429e86ac911f1c642988d6d077a2f8a437c6ed0d4d1f162e0844f02b1))))) (q (q (q (ReplayFast.packedGroup 6 0x49c340812700f618e4647860921023762325c07b08d6192c28e86f300f6443c31c8ea10c12049c84088268c9701ec887851d0ee511ae03d8def0c960db431c86db0da63b14235464b80f6323c31c8423078e304c5fb45758b0e179a265c2a719e50e4e1c983211d1d115e2118f770bea132a13bc2811ffd08be647822e8313093c0468b5a82e71f343cd84a482cb21d4325410782e609dc1168383216639fc0c490d1179e0104147810702af05940ab42779d7e115c1c190b31bde09dc21688ea84ef01ec13b445788ae0e0c8598575085b16bc38e8159105e1704708842d029e008c08989df0e7e1724214457588ae42cc6f788ea88af3afc1c1807b2166115c1908f2d08af1eac3e0417388ae05ca13bcc8f04ed14a6116838303124344224807302ad05ce859832d07061c746f785290b5e1704708854511d620140b980bd0af23d848908af9107914a61c1807b216637bc0a985291d7a2e12294c529070601ec8598ebf0aea11bc36c45759d7e1f82294c3830e3a15d46f48ba718120f3459a81610a521d6a36ccdef0896054c6478dd9029a2ddc5bf86d9049e23bc47347e180f642cc3e0cc8f10a91ede74e88ac8f57443c3b9cc8f1d4223ec09688a68ea33af4750884c845f3764750400f845e003a304c60f0ea1092630482488d531c6435447578c162dc21d8c5490761004e2dc801284930d1c1244731957228044fe4559836a1cc2036c0eb00d90dde2d485591c3d015602a870481f30a9c3ab4063856e03e413283770032007403184bf0d863c843fa44bf80b61ea425f4769856e37c47938bc5182111ae4928427125509de466893d00f6278c13b88950b0211ac4d74751884e108c5eb470d8e3a3d1a354c5370b4e2c0a2bfc54716c914fe0508bc889b704fc63144cb9d16132c334909889b316bc3b48360872f09e41cb440b8bfe199420590a288eb0d043b6446f865a2efa069c71d070a034a235c385045a1dca0c7c03f031d09ee2db801902921f82056c0ad04f50f8611385b31d4d0e4608b87aa820f10445a781070a7d0dfe56e80290d8a11ac2bf433d8a8a38444b1833c86c338542e08545067b02f483b814e84f7089c2d9827b209507c60b681f0831308b40b68188867311042178b42863704b47504277825a1b620f4c2b703d1099e3e08da484cb03e4025819a8403080406e421b843608ac0b042578a061e0a11cc22103b905364438872827b428c70982bf01b63b2a09acd2f19ba08e208fc2431a6a17ca06fc68d0d160372038c2a7095a364a00fc0cd06360c041de82dd09b21aaa008c01106721b3c1bf89c880230e44367813d067636c412b82650f72004400f89f2802304f40a68db104ca095c367833b0f720dfc64080df00e2277400889f30c1604d408f8c0502de1cfc14383af075619641d983d717b6215c3544151967e31620a6cdb104ca0dfc19d83d91f42136c08d837482870adc7b3413d827a0dfc06f836100e104f609e833906fe050c08f8d43029a36c41328277190a2fec0a8413d80e204f41bf833907be20ec0c3870d0cea215c441413d86fe1b3c09e8339162104f681489dd1b62092c44e8893174a2262092c475053d01c603886cf0672350c57f8db080e301c419d837f18be099436781250f6e06a4401412580e20dfc19d8c5f04ae410413286cf0f7227cc0b7837507ae182c19e826713963d9c09a828b0576182c1f0875080e304f46a1837f00e2047c13b8db104ca049209ec3391a862f6409e8bbc84d72ffc4fc41199b062822038c36d06fe36b46b083090b961c3c1358339018601c406e80cb19022b8463881190af101c61bf836d0d9e0ce4038870f04d6172c2378ea51b962b8248cc91913a52c4e332865f0d1a3972352c8f91386023446241ff98861a920d7c1af03fe080438249df8052081478b437781f2011c0cd42b38b963fc2092c12502a104d6132825706721b3c3dc83770c1630a2092cc810d9e0ce43dc860b02862fea090c1610cc1047e19c8143023e03b40b6812104fa009409a8551024a0acc788412182420ce436780ed04f22eca179c029097a0bca0a6c13d029a277a4eec33906fe1b3c58989c9850218142df841713910f7e1ef89dc962701ec59c8b1305aa323c44d4bfb803204640b7907705320dd439f906096730ce43678db100e2095c13283390d9e1ee459c86c102de3a12589c33906fe1b3c588cc81026a01c44e449dd84fa0dca26dcc5f06721b3c26d49a98cd63f42008c14d002230fa440c6731b8121ae302904c90cf20740ec47d5998217946e7479f913a394c432438d9c5226a4013838c8c9721a4433886a890f2ffc243864b0f3d11d60228c471eba02021aac7d508ea0d523eacbfb1622120c5fe4475891e11d4589474f8c0a1d3c72e86648fa706942d68553097a168a171c2e311010d861b081e38c16078c5b84651819a033c347438d8c160e320c6c07904560632243c64b0ca2277223ec47d1f16121c606847b180d11f63e987d5181611f46014487890e11d460e4bff97fe2784210842513992ffe2118425138512ae14a84aa97b722748798898962b190444e49a988de3b4471480db048d26565aa86050ce62f6a008c43100221e721c6d0270cbd0d5658a847917fd09ae3458fea82870d540a1838d190204d46d8833900fe09aa1bec2bf18210d561be838d09e6) (q (ReplayFast.packedGroup 6 0x43608687de847b24fc008891d047a2554316899313720f766f781b0847b264c4dc81b11bde264c4dc83dd116e3e7411e8fa103420d040d882690d9621ba4c9c715191e26da1eec993127e1c544db81b507ba02fc125899d985e1b6a49fc71500f626da1eec715136e16c403d8715136e323c57d89b884cb17fc5c186cb01260adc6f8805b07ba2d3459b893f0fea3c9c619877283d317fc01082b70c4607a402c82649327004448e492b849637ba21ac6cb086a36f2492ce53111b38d41654879937625d41dc8956907f09b412e80288f5b03dc79f422583ba076408a87ba83ff01ec75540498b661c6415f84f50f360074028804d009221dc3f18b17044a085c0ff46099376053430441ff8e3220840ff81611be5149e11a879a83ff196c0ff42bf847a0afc16985268f3708f4008826e89971adc265835c8427049c1094793834a3bac35f83ae8f1b093c6d3476b9eae0b2a374c6cb18791a3e3a1898e8c1326743048adf134d18260d889af0c12264a244c019091114a6281868e862f0e0c5bd8b8101e60f2c1f2876b00020a7418b8e5d04661e4c5bc431796f62e045c280f30d3245dc3d68787062e436c1608c7516f113b675e8dd91d6e1e3226ccbe917a2359c5f04445a276210a1fdc6ed07f506565f68be1170a06545d640a980122fb45f49017054a2fe45fa8b0f05d203ac5d080a903e613b402b8be11d1a021c64c42a98dd22f0c5e38697177501ce222826305520c8426c8bd311060a6c105807289b309e436585ff197a2e0c41f4445995630243cd8cbc835b22340d68ae6885b44c406e437d8bfe0df4311407380e621e21bcc5af0ec9089e46180ad0dce3afc1bc84d90a521c940a98223044e22e446888d311aa22fc324866b1d15089e11380b10001089e421808d10f5088e2d886cb1d6902b638e8227018a088c2168c49063a2d6422285c9015a2cfc58440af815e210a491c4190496188a057c87b02a61c9405787d9106923be6d48def098610bc42d48c39f061b2c2ff88c311dd21e643c802891df3e0c6f784c3206e2dbc6d448eb8bfe3042054c049015110c6218876091cf111c31143798bfa3ebc140863d0a1a16fc1bc8b588b7f0a042fe86cb0b7e18f485f885b080a36a2466c5050ae1230e1a086dd8c3a187c02887b886fb1b741be48c18866111c59d48bd8f22138245dc60b1802050a459c4ad0cc922b64f3812d11a1199e47c812d11490de61e6817106f118fe3028bc501ba199c31f412186820c943d08ded0fea0adc04d83d7100a0482454c3411bda444c3fa83d5100a1da419189c0900b182c0d089f30e8602840cd438d97ca11bc635838d065a201438e8c5107ea058443a86ab04fa17846cf48a7832624d2447c1932129220e1a2907484af033c2598257048d02f605e862890eb03740b08f2b048d10fe21f866e8ba70d0c2e948738b6e052446790fa90af12cc899443f829210fc87d4849978a3eea222c71d08890d8600883611c2a1704424814e88c7033c25985210f051116062842d08c62d62216c3cd18d10d86279842d06c10ec61d88b41088a05242b64849868a044c61c4529845a004473f84f30a5120f64a2864112811de61a08dec8ba709543bc44638b66174a221c24f0c290816026826e827f14ac2d884dd016e12b4045858b08860712099c16d210204cc09f8029040a118c2bd420b8686082a1cbc341072d20ee5e2866084a737643c68d6904a520be2a7802884f7028413d4805843a42da21dc0a5087602da3f0c16d187615e42e5810a8f5700b468741fb8642302438e85b10a5637a41fd85e903f60f2c2e480b9163e316214cc0dd16d6172423382991cce1b143dc466f98de2d4222dcf8f086206ca04ec71908b608840c58db70b721d2439884a10f561afc35d866f013a1f82218c431096e44ca3f0d04902c11f062dc80a3170d1ec615a82de8f5716e462c84e51b9e12dc644475b84de08f46bc43f19a060fc23a8c1a11635096e63384b704b5185675986148e63068409981d68cdf1d3433082bd0051128609f8fe287c333e42509094836719bc5a140ad87c202b40d943db8616223a06fc2b70336029404f8757166e2d3479383db01be12cc3314721854e4452381c3310db3092c0944451814a1142337c2bd1699024e25c805b152e1b04398400f8eb6024c5d38677001d192e20c86808637361c86240bf802237bc05f831b124622f403d8ea1024e04b470a89bc8abb12b415386648637004418d8e15024e0db4325855c86ef1e542e183768abb37bc05f860312790c6e6f780bf0cde01ec647855d063635842e58ec50d171c3c3458ff1019614722aec8c1119a15742e5870f0a3a032c459431b991e278c18d893c8cdf01ec6f780bf0ea1192e03d8ea08b071c3c28ec0c301be1c0438185cf18b911ae0ac884917b102fe00880bf08d6180c03d851d06da24a2235c011017e180c03d863908d6160c750812d138a038c76289be8b0724a40718ec5124911ae45488bb1f363a82094cded0183320c2ee40bf802202fc4b386d8817f1b64235864b00f618e42138423083a02fc03d851c817f37bc0d8807b1d423aac1268251058219bc36d86df01c62c9c3d581291346160c06087b10326336c3908cf7017e0aaa3d5cec5118519be03d8ea1024e19ba36cc6d908d51dce3028b648db301ec31c8ea10832) (ReplayFast.packedGroup 6 0x16cc078896900c2282c7298021120902760738983013a282c7298905043b0fac1f48209061638bc7d5898e813b16cc07889690e3213d46208531013a447a10dc5b3032f065c1f5419599c6092c1f48d8b06164242078c195076600444a08ce3049642e407841fb9e1a3b0c71740f181e2039c79d898283531c3c04d851c832b06a40ca40f1802203c20fcce771ca507de4958ce28353034c67180e713060ee46c5824b03520c2c15382c305b624120d4c0e719fa260a0cbc20907c100d601a83b30ef200d41d980e7130625a41dc81959b5a283a01ac7191a5606a40cb8719006a1bfc73440358cd2283c5c481a9031600d43518194835325a40d485b30e922d844a0911f04420f820d4c18b13ce23440698ed712d1065e38c819713ce1b3440f41978c8e26cc0d488d11a6e155c0088941025a065c3658a9d14961d540a9818119123b441aa4197825a1c64636819713ee27442108e4e83973e9430941a9a0f6191c4d987490d9a0c9455a8c0f0896121c55741958a2614dc29889e71366274421084cf01161e820c4c2b711d505a60d482f2820f10640ac8a5a81e32504671901910c6280a073c0e711320e1427940e781ce0e1444c40e780222504064896906660d3c4568b211131034e0088940815f1efc1ad40358022039c01a810701a602bc28680f11d46180430e40f18e3217a44488d071ada1b5c2d3897b0362037482a86030c11039e38c88911a0e06242f54035820e039c2f58d6d0e3217a42d980d3017e1eb405780f10b4e25ec348874100a21e042268001080a05a403d8b9317362bac01a84eb1591062633b8d550af905a60008b9d17322ba45cb8c1518fa14ea083c7190bd202bc2d98d6d01a602fc078897b020e014424b41079ada1c642f485b301a602fc078835a81cf1c644bd85e90b6602bc0b485ea81a7034c08380e682d305a410d886882d3086c41541078e321ab414986e681e30a5435640e7815e1c642f485a70b6625ec6b680f10c1e09ac08380e7117e271c72c89c281cf1c644bd8d6d015e03c4307826b01a6092c2f485b30bd6039c0b481738d6a3da20b4c99b183219cc4f3410781e21c642f485a712f635b449a8927125a041c2a18f6881e3034c38c85e90b6635b42f5820901e224ec4558927020e3aec13188da820f1c644bd85e90b66039c2f540f18e3225ec06985e90bd634f42d980e784361c92069c0af01a6188c30f8f011aea399a069c7150e3217a42d98d6d0bd604441928243015e25ec22585a704d6034c28685e7176a41540a98725171e2e345c58b1d09262642069c47d0c46247c4d68991117223b41358188815f17ac057822b20aa2efc18f80e6815f1c642f485b3177e0cbc3238d6d12f6034c05f8c79015d034e38c85e90b6625ec6b685eb177e2b9406980f1052a12a4202911d08de0a4c11881f703f241a2078d055177e2b9417e80e79a921b9201ac02d006a2baa069c4ab177d03162cc90c2817314040b440ad907a24ea054c0110c06250c039c6d30bb100ee20184ae801f0e0c00880c901520f3c1e583cd00761b9c007832d06560c8417d8b59015a1724073836102a601cc0ca80f10a4a17aa039c0a9079a0044007832b16b2039c1c18321015a0cb41e583cf0e3a032447782270dd223ac1698106801f00ec05483cb079e0e0c06480c506c2003c05c85ff11de16fc0398c11044639741be40b9801e004401d8383018a0d840a986e701520f341e583cf0e3a02e42e98e21181203740738195149203c42f2846703f60a640b98ca6817302a41e683cb0172037406980e78c0a0a0442440d381920e0c38e80a907660f3c1e583cd007600440628361001e02e406980dd09ce1b9c0a9819501e211c429280e717420c5c14d419589da1c92073c5c908ce399c60840d381ba172400881530dce3974069825301e2149440d8467094616c42bb84092239034e140863e81730e0c60440798c0a3ce2007c0a9079a0f2c1c18079001e30245d840798706032405483cd07961c746048874807708b44c680a9079a0f2c1e7871d0706032405c803b07f617cc123850301ba01e429e86510e9e0a9201dc0b9131a02a41e683cb0192034c01d824681a702a41e68b59017208b44c683cb0192091c28785ea81732f3c05483cd16b214142838ea4815331441c180a901ce087405c8f1320e615ec13e850501b902e60b780e7043a0e0c38e8de901a60e3405480111c1e0d840a98ebf0dce314406483f7063a2d6405c8505096614244c581cb017e1c940ca8b7d16ee05ec4a4890b049e28220e5c28705a62c1460841958022034c1c18e0f06c2054c373871d1bd2089c39280f180122e12073c3830e3a0fe2054c3830fb60e0c38e8de9019202a436286bf0d860912054c0110706383c1b081530e3a37a41c68dc71d7e1b9c62880c907ca0dd41b981fd02e20a0413e8ba101ba364c2e480f107ea1dbc1238257085a14a412180a90012039c72d84d881e309f414086e700220a3c0e58009170a03c42ac81948397149425d40c987860e0c0e58e0f1b8e032225dc46709510bd633388da83971c74719865b07060aec7a283c307f20fdc5a2832b017212ec1c183c307f23d141cc81cb0de22ab45548aa5153a2aac34982f489770f0c1c183f91e8a0fdc0fa8b590976141471982bb065602e479242f585ea13ec68c86f50ce1))) (q (q (ReplayFast.packedGroup 6 0x1e44014840d21763b620a1c01102121b0c1a183451c2a17041a085450cbe1994158802902b2101483185770af6053c28781710b861f3a09bc6610eb21992084ce1517b2183430581090b8200a2084c13b02b2009609b816f216a1c5408a88030aa244e42bc85cb093a126c00c802308c6354c2dd8025024e0d1420c801102a61b3421b843d0ac6179c19e81430412257c16c82991a020bb418c810905ae02fc01a82a911390bb620c90c5017e0bb401a42d984fa0dec1ea82d8867b0d141fb827d1b5d050e0b790b5022a200c09b80250022054c21b85e70ac610f436687150aa244e42bc85cb0936006401184631aa616ec09384190286431405f803510420bb6154826d140e402c1a942a99cc60d620a1c01102a61b348118715022a200c2e5816f068a191c18c81430de2178c16c8cf1017e0b6c44e865905510b6616c8deb0cc50a0e6718262826f00941a2801102a6158c5f3833c804b008c0128137050631cc24482ed1e021122176c019004611e2141c3451f8a05bc1418287216a127424d85510dee15e44228e7f04fa081c58f82ed01b90a0e1c3834502de0dd4441802500321cfc01190b513be142c14182070caa037408182a488f31b2c460861b0f7111be2348fc6853737bc22241c7838e2d4c14d868d0991118e23390b5105e15ea22cca490de111362a6880d218615f2132c265077d02d605a857c885f0044136442da24a232a139c64d0069072613981c916cd10a638a81ff90ba01ec42e885f10ba004421488590bb607fc125807b105202fc1318ea1024e2fcc2ac442990ba0044210826280c3444c03044219bde092c204c07b13390fee671824f07850fe60ca826284e707d4139417583ca05d212bc01904ad02de2dc80b6876316dc1d843978b62118a13bc38704ed0dc630683968177123c05d420b870e082a12ac38506e1092612a824884db09b44a240038d0e000a1fbc71d0851007e184801e87c3313c60743d18d9a15fa156c47105590f3e1538c2a879b0ee426543c390c60d821c6c6cb0db90df64ba830f11d90dce3158974844f04b4113436186c21c544d643618c0626ba19ccef106710d767a1855d1e810d6e2178ea286af093c7d1425d84ba07a200bc5b5002d0d56563847915790d2603d825300690cfe0708e450f490bf603d913484e7072413942d38022098e19f826305a62132131c349067e098c428867b109e0bf416a885286930d2417ec2fd04c737bc19f8dad07663afc423826307d10cfe19f884d00e60d5a19fc33f0e2a0d2603d8852867f0cfc42888550692213c3358355108e3f44627883886af1c54429435590aa0d2442786d5072a1b6c429434990aa0d244238395191e214a1a4d08910720cfc42885191fa10cfe370885300e6069c42642d380e63bb44294073867e2144169807310a90b4e75b8851191e190c169433f8c9a038c647884f1d8a215218ac51304960bcc6e142d38ade213a131c30f04c620e215fc8db11f20bd464e42b98022247a0ded0430c3d069e3a386cb034e17fc1a08fd51f9612fc46141a78bfe18742ff861f034e1c642ff81bd0b8611642a6833e837b1c642ff840b19620afa0d3c5ff1bde2efc30e86a905a6102a0b4c2b91ef5026638c834909720c540de866302d2069c33c8161013205421a4c4b90b561bc42d586bd12a216741a483550e950d2635e85ab0b3a25441a483558a4614d45998b250d4d0d2635e901b012616ac68e8782867f169c2ce8dfb18a50cbe3928896844b3b54112432d8b3630ca190c26303d10c7e12583ee84db01ec64786db0c66251a12ec5ff00b609741368349097a00a218ec36d0c06251a18bc533190d07360238115039a053a039c6e110a619ec039884e85fb1b8442842fb8496068a12dcc67096e096c1ab87b1067d068e2dc80a703460b7a056c7d701590bce2d885b3017d0a6e1e88ef884cb143428184a284af008c3e4412b819a0bf4095413d8f0204f20bac0ef1a7d02ee01980ba82ab044c020817502a9094e129913d1125094e3218b1482ab00440aa42478cae1cf2122ca550de1088e3208fd08347267c0ed40f1834a231a029c07700a5034e0d1855521a502de051844709c501860108264806b034c01a8061115a02dc468822713cd02de03088d1006a279c11180f112d2280c0088941115a327420c842514b626cc05b808b0462070a0c4c3b303221fe201ac0f112d2088c01a8061056e024c7c88e14806b088c01a85af00c20db4078896900c60adc12281890bfe033482283bc848b092c1118a03002225047ee85490a961d0a118c191118d088e03088d1120a088c4f38011128222b47a88a03044f32744918d088447088c501906b1f0641b44188898844700444a09019069a0d4c35b8127020f192c30b40e7854e0ecc7b6409d8bfe1daa030c0d301e225a403083b308ea2262030c0e7130616cc0788969013a27dc0d280611416394c48283eb04123bbc11f81270f660d3c35985bb0b8e1bec5074061813a27dc2d980f112d2039c4c1803500c22414501824f07d608245858eee813b039c4c1834b013a27441118a0307d608240838a0b006a40641a686b70c2e296c211895f1365041e0738983013a27441118a0307d20c2c7298905020e1b344f38a5b0a863dd404a8e4e820f03c44b48d05141e041c15b85dd06ba401a111c0e71306) (ReplayFast.packedGroup 6 0x20c06341fd81061c8a0fdc0830efd06a60418c98834702345534185830a01220b7d117006902f618282f907e902760a5809d017a05bc77689fa82df09d40a5415f976a35ba04ec0bd013904f60b790fa80a7028402940e38726012204ec14b1dda0274071911312c20ccc1a7813d0496057c17081a9119204b41b689d8827b338c09e82b712c104f66718f9d12c102760a58eed034607ec4d2897d027a07f4480830f21460a9c04e41fd92fa07f42ff8d931b520f243c041fd8cb224041538fcc827b3bb44be813d01c627c47cf890083f7052c0d1813d01c607ec0fe834107b23e841008def02f6046c6784201961a275c44441fd80f625c40d88fd10cd21b6c3698faf134107ee474807b0db61b4c60988fe827b3bb407181fb027a08040fe824b044e3ab447e4227961a338c4ae4201827a24044f8824f174a304c01a41fd81c607ec09e81fd161a01ec16a85d713dd07f647e88df0c9a07f41998639069e1b7c2ad8c8d11e907f647880bf05da18e209ec13d1bdd07ee071894f0c5a0f7209ec2590bfe04f46d441ed9a26276209ecb13087204f20d1cebf0295038e75f80111dda24d448b807b1222068c18788d700f6004407182d51265038e071801104ee098a071c011189e24c4071893308ca1d0c863846920f1068e7768011122e24d40d186d3126643346e089310cd23ae20d1c0111dda1b6c49a414b817a1c544ff40bd80f61d4a05ac0b5058e0b2454340b594de0b1453840b396be09fc1638bcc811b025452440898a02080203cc4191c9d0126024800f10c90126046801104c60f94059808903fe012444e8079016a37bc125834d066207b4421879f1c6a30aa05ac03510f6004444e889306922e9473183810496111420c888500c616dc0b7856480f30234059808903fe012444e80b5112601e430285e71bde364c02d824b054e30ac42140b58c0a0044131808d0166012444e808903fe0f9430780790bce016c42184450f3e039c61540498ade00d404481ff016621ec024832111263064323887080930234059804910860044131887b112611143c683530832109c093868111090126421887b0bfe37bc30e824b0832102c1ae80491069022600882630346338c22280bd016a227404483250f0a228205ec01104c6068c04680b319c611140ca83b9050222844a9896a816b1a440088263016621ec0d1889319c6111401a83490702052a059c0b3085202d445080bd106a0044131870f1dae1e74442414b8212221205ec0b3085202d445080bd0296092c4c7815f8646160a0a5c0b30852004414140bd816610a40088263053602cc0d18428816b004413183b9016a07ec0fe40b58022052c13140b38022098c05a80bd113a41ec44980b3056e0aec22287190ade2c0401a867706c6191440e858510e102ce05a80bd113a2d5401a808d044e19840af83b3075a0ea40ce80b2844f1aec3a4415f8cd219d464888a0817b02d42dc808d1116004405e888502be089c42180a71d320b7c1858f4d20b5089e72983b3075a0ea40c886c31166378a0afc0b500220a9c15b8843061e0b2c729824b088a0ecc31188e7086606ca05ec0b5017a0af41d840bd868202d47948f7b075e2cfc0d08f8f086102d60088263106a089c4428319113a02f401a815f11260d5c5d28843049602d4094415f844e3e3444240bd844e221405e88b5112502f63028319113a00441138885017a023441a826306ae210c15b805b016a09241d78f271ece0cb40af8c608633089c44285b50e25089e41a801104c6089c4498f5110860bde68987031a11089e008822704c5068e00881f704c503de09381a2811b02344d188a0811b004413182f7112603dc44e8319106a0d5c421808d03fe024c43d8f37110a16a42a38fdd0496018a17bc2f7063302345d181fe85ef0044131883505ee089c44242f780220dda07bc1a7011a07fc04c887b0022098c44980f7108603c441a8f37110a0b3e2d485471fe63f7207bc893011a07fc0088263049e0d341a98331024e0b3c0d28eef1ffa1f8c07b878918b50b3e0088263049e1c942d482f68537111467141fd8022098c671824b053502360088263011a052e3158834811b0ee404685a90022065c131408d8022098c04685ad032d0236442801104c60ccc689883481130ee400883f8810b249c455808d11b5020e042814b1bde092c041408582960214301807b03fa20648878088829702142ec86d30296180c1678ec50fd50b3e0fe80850bb21b4c0a5807b0dbe180c084880b0b02304c40041fd810a17643698ec5029502d63628331069e049c314815f166d005e0f4824b06a60d340938331002e09740f6408783fa095c05a40838106021c16740858e2a0212044c0110fe5021619e80890fca021404181c3024e387c18c433d81121f9404280831022070c0938dff1c2a202218cc8091bfa0c62044c71501121fa400787fb0106021c40a8825034e205c712831881130cf407887150112204219ec715067a1fda044c715010a02246f1810910110cf638a833c868727cc02d433d964e0c6600887f084f702fc1258fec82df1b042a585470a9205bc25f827b00510bb620c84271f5a23d216cca53148e1a5c52b42a98796308a14cc8a7121d05be013860d056a04da0a7c46f0051050e012814e82131514008810906860d1470a85c10286)) (q (ReplayFast.packedGroup 6 0x4ae04d86bb025e036c095412f81361aec097810305020374236863c825f1bbc37585ed15ea17ca080c6cb0d920d22063c09515a5026e3648041018e1b2c367812f001202b4080804900fe2a9c04a809b213a0d4a080c6c9020104be555811d8d92043e0208101870e0122063c6c9018e03b6020804881cf2b445168021105a35d42458abc81cb013c6b540c7818e1afc7e240c7851e0a345538a1f155612645a5802081370a3489586cb0d7e1b24555834916461fb204cc3b90329008601083890dce008602082b90132003c4ba809b117200840d880c71152255c43c8194818f0264007823d00420d84476837d049e031a010c02103ee255a010c09b11720084476800f013208f41be892b018f026411e800f12ea338c72982cb01ce255a04dc09b018e26ec0078372818f06c40fb809b92ae0a0c1b0809b11da0d04007897505ee174c094899b049609842d78aef1fb9026e0078975013208f41ab83c28133004448f81a706c2026c476824f013222e47a883531336049c1a686b7020d026638c85b3013216ec88c8870813316cc04c8713133502662d981a706c2004448f809b11da093c04c89a50e2e0d4c0c88127179621c204dc1a706c2004448f8099134a062c4cd854301361d2419283e1132209ac7ba80951939026e0c5899b034e004448f88b9013616ec79a8d6d04d5026e0d381b11376026c0b58779006a0ecc63f409b834e031c0d8887912ea255c008891f0136065447640c7813623b41948bcf10e1026e008891f07f6255a04cc2b9013623b42c3834b018e06d42d680e506c2093c0768399013206943e980a9016604042a38873168104061b087ff133609ac225861706a22eac2fd85f9021e04bc0cc875d040103b604d88ed01ca0d84127870881cb41ec063c2831172026c47683611ea23e544cd409b8572026c07289570666031c7978dee813703944ab8ce304960c9416d82e10562026a063c361018e264445c8f370212266a072c0c7056e03944ba871b06521e4c79840e5818e09741b080f111720bdc167899a818f02644ab8011123e0ccc084899b19f2344c671812705f622e205ec0e505920c42059c23504dd02a61a3890c8137026c0cf40918d963412043c5b30de100fe8838383007d010e4b2824f121d00fe431860700821b8c01a827500220f94043809106d22fa405480b3054600fc0218b6d04de1e6c072823317c23a343bb40b3849608ec5d08b911d1a240c5d2890881532fa4152829d17a200fc5d08b6d0f1e2f82048c32b038d02365af80b30c6a2d8a043c2750dc60d2411481c680eb02441a9407380821c544bc405383ca0ba40ba8767018d0106029804102b2106470a812706da176435986af00f6323c008834f0c2624f2029c04106da01ec6478f8d087a37bc008824b058e01041b6810900f6323c029899d11b9014e03d804102b210641b6811d0bb2323c204831d12521b4428a87b68083014c762804080a70104008811d00f6176436980530c6601d405e8073126d01d66b085cb0d15014e627808c808302342ec86d30d661abc03d86df191e01044f480a9010e313c5024041808201ec36f8c8f00a61f840a6405388ca176403d80ed00a6323c04686af020201d40a7843b02ad053e23488410ec6431a03ac2f308d205b47529063216a1af437885e3029e0bcc03a815f087602fa0afc4db0a7d055e44a8e7d10f90406234808d225e095c3a140eda1120232029c469011a014c3658def04ae0d6c41f405380f6323c080807b191e01044f187e108d2023436f85d90d661abc1a5834f133a08bc3098127012a092c20c82570502014c4bf408d811a04742ec86d300f6323c0ab80ed141a241c5868421140903b60768157811a010405487e105a50406008892e81db01ec4ce824b0bb21acc1a7808d00821abc36f8c8f01da1f846f78895161a184c2ad88fa81db0234020811d00f6323c085889e811b3b1404640bd9ac219a434d83151339023602085d90da6047403d86331b5a35844b383b30cd2023405e88f711c23b5c2ed88a2817b1a74729899d0586362c4a5408d8022176436988d91ca6244a043c6850c2501061c1807b191e17643698ebf0dbe010444d814d132e221c04e8469019213cc0af8837032600440a98dd9011a021c5b940418e3a08b41c2816d09e63a248688203008203b405e82b3051e040410c80dc81db03b40ab415f8dae07fa08ec165034e1764369807b191e0474502818705aa1b4c0d38a050e32226c6db827b1ada17240af411d82ca1c6403d86df191e220487c86050ce604740a6816d05da0c1422685311ada2f8c00182f8860b1e54339860521f21c648318e090bce11b42988be305f333d48298b3085db153c2069062823b1b342a285af1c2a17043b9811d0bbd0b5629b816500f617643698c8f0b9a05c457b857d08d2226a159d0d10be60a2c17941878bb21b4c03d86df191e00444da83c70b02443c4f48109120d05960d3807b0dbe176435781870cf6246c2e5836d056606c46b6887f02ca184a163c40912410a6e14d83b3009211d4008892d2062093c43189e085370a6c4bc8fe7053625e41f4830b0f090a6e008892d05360324818824f1bde278214dc0110192092c81842838c1e0f0a13fc6cb0721020e0418d168493020c8584227810613ba100c0830e4d00560418014818f) (ReplayFast.packedGroup 6 0x31c24d809b01c2022401b802d007603a40558a62805b00ac01680c7093603d404480e1006609f423880eb005e00c484f812b0e661d9c54281b501f6074453389e5214a2ac405c8ac4805f03ac0da80fb00ae126c13e847114ee13c4095802f14820744530853900a61ccc53987670172429453e402d806e0224070802b018e126c035803b02ae29dc518802d0255055e035809b05c21b2c3668d5908e21b243678031213e1cbc39d812b14720b2465781b521c602fc17a8a4e825711c4108403b8056031c238809b007500de04480e10056031c24d84710136130426b806b006e00ee5498b1914e100de035803714ee065451840378062427c396872f0f461cec01b8a3909e200ea044c0e1018e11c4015809b0256130426884d714f22a540448a3a82570384015800d018e126c019827d08e2026c36586cd025603ec07a87fd009606d455f8a79152a114c018909f07fa1cb439987970ece023c567850301ba20740ef8bf114d104ae36586cd1ab2038401580c7093600cc13e847101361b2436782e102ae438c05f815f02ea29c451a8a470d4a021409582f482eb00ac05f809b05c2031c36486cd0d9e05d4341832e82eb003401580bf018e11c489481658d961b2436686cf00da0b2417a878b1dca29120afc09b05c21b2436686cf14f22a5451d8a5105920bd20abc06b013606d401c8a79152a28ec6128d03195d00e637786cb0d9a101c01c89cb02ad0386015803304fa1bbc36586cd01c2289c20387fd09a200e44e5815f02af233c5a281dc81c3026c50e80c70936038437786eb02ae03ec07a8cc101ba06d4160881d143217b410782071441055e0ab80c7093628940158a1b013628742388a1302be06d41238cae82bf286c04d8a1d14260b2417086cb0d9a356436486cf21c602fc17a8a1482af031c24d8a25080613c40158a1b0136287426084d714261ce401b40c7801a1b2c36480c70011053650d8611144502d604d80b5146a28c41618a32820b0c1c015809b0dd614a415283670e0900ce015803281c31af42808576801b0034015809b0fb9003600680c78056026c140829e817b1bbc375802102be05d402780bb812a0912006c02b013600345168a9b14fe2ad456b80eb05d200c40f980bb0a56008456980bd02be312c56340bb801a00ac375870515ae2ad40f98a2d14fe00c404d8a9b05d203ac3778ad3017a2b1c27f8c4b0802057c05d826500da2a3205ec48309ee020a055c09b01d601ac0558095148d02ee04d8a2d153629fc55a8ad715b203ac01882e903e613ec041408987e200da035c09b01d6038451a403381360a7a006c5e101362a6c516802b14fe03ac0068abd006629b403587350f0e022414f406b80d602ec0ab408981362a6c55a83e705d21afc5798ca9017a2a341608a3f05fe2e8407d80890755017653d8a2b15662b0c53580eb05d2079403580830e6a13e4278878715aa2b2c579865b151500ce0a68a23007a286a006cc4b005629fc55a8ac70bc228b4018809b15360ba437786cb0dd61b3453681e5006613c456687fd080e134451f89cb001a0912019ca2d01362a6c07581648057026c36586bb0dd61b24367802b006601440ba8039051218f40208035018e140c3ad866507820b04158817f158e2b345168a9b1506017427880eb05ce04143828ab5160e29b40f283e703510416015803305121aec02881750c7a01043648035018e1b3c36580390eb61994158817f145a0b5c51f802d1506026c54d82e701d62b1c56684f11b1a041456b8a6d03ce05960b2808282ff0b5c28184190ba21b3c36586c9015a00d43778f35193a094c109842c82cb120c56940c79502449a019c033070e00aa019c03302ca129c36586c908d20d22019c16508e200ac04d86ef0dd61b340cf87c7145a2a6c01980c7048a427c3968cbf02fe097c089811514ba32ec52f417f81362a6c0bb8a5d05122a0c0bf8198833f129c0b2c02102ca28b40af815683331f0c536416582ca00840c3c491091a28aa0b2c0211446057c55d40398d961b3420384d108a500ae015809b0d961b3c50f8a9f00a200e411d8aab218a05d4550848502ca189c55681990ffa061a0ccca1f01362a3c07586bb1546199416b8a37032b00b41084165953e01440ba8aa1090a026c54786cb0d9a059488e8407154643a43af87370a71059604d8a8f01d62a7c26881651ce22a8a0bac6cb0d9a126c6b5403981360a8a015c02b01361bbc36586eb0d921b343678a8f143e2ab4175803305462aac11d86950922343c160820508b22a9c2ad8d9b05f900ae04d82a300721b2c35d86cf047600ac5c882d70cca10642538aec805708ec01c841901361bbc36586eb0d9a1b3c0ba819504de196c102802b151e287c51b8a8908b204c41628021067e06d47f78826832b026c0c3c65b05b905d620c86ef09c61b2c3648281155628dc55184c7139d00e604d86ef0d961bac36782a30c6e08ec0ba8a37151e287c5558dd50ba21cbc39d8aa70ab6116410282c105ba00e432d8aa282eb03ec18386370b0614a20b2ca9f09ae28da098c06702620d520afc49914c9055e55d814f89222b4a0a6c033006229d2098c14d026228920a6c477090a288a097c0210dde1b2c3668ad1145a11cc55e844b091209c402288bc8257093c33e409b825605c404d86bf0d7a0a041bd82070af1)))) (q (q (ReplayFast.packedGroup 6 0x3dc67c40678092052c571801680af000462080168077193c22b401780821c54464806d00ce271c00b89d91e6a342479b84190496188c4f840178e2a010401d807b119201b403580670c5625844fd89c700ae27c400b8901061e0c7c6f740818a2a008202bc715008200ec464806d00d627ec1ab805680cf019c040808384162eda040c07b00d6010438a89fb119201b401d89d90c56258404089f106ae0bdc480408180821c54464806d13b234241258f350832019c1c781f10c4101ee0a585950296030c387809d00d6010438a89fb119201b403389c70a2a0e1c03d8961035e33e476b812713b22b9c34085af0d8a106439583df099e173c04580dd04562dd203dc06b00821c5404e89fb138e14540a5803b00ce27d4889800d185a2402036c01100ce01041c5893480d7019c0208011035624d40d3804100ce06ac4f888c904160de44ec812d193a1064212880f004100ee01d806700820e2c4be406780821c54024405d884a008202cc189037d015e0848900808b000461e403b872a010401d8011126a23240228961066604240f64045883600ee01d89fb18d625840228053920200443cc89348077240400889350076011643189f08077093c5d28ce3006a30c44b04039802224d44c48900806f109c0b940238c1a008c15e83470152016479040319f860082017c0010b66208411085eb094214840d9874d0eae153c5f583be801b1924329803480031af436686c90dd61bbc0068001007600bc03f8037093e3d9401840378d9a00bc006803902aa1af42bc803709461b3c03f86ef02a6000437586bb0be6170c0e884e50bce197a01cc00d005e00dc238803b0002026c37786eb012a068c52b8a4d05b20a5c1488a411486159c1224037801a00bc000849d1eca00ec37786eb0d921b3435e807f006315ec04a815514ae293c1228b49007100be018802f0002003436586bb0d9200dc0298008806f00bc00680370a5e00ec37786eb017500de0178001001a1aec022803700a70a4431d40458002026c37586ab004200ec36586c91eca0024563847b15a100ee000809b0dd61a9c000800d0d961aec364803b15a601fc55382910c760d2201dc001001a1b2c35d86c915a6002431d8291154d00c600080308073189c01a403780720084000809b0dd61aac37786cb0d921b340048e2915b22a6c5688abd09ba1a5c17140018d920104024803700760e1c0228021008200ec006809b0dde1b2c37586c90d9a1b3c14b8ed5044a0b843928053065e290452382c905220004122812516590116010804100760034033809b0dde1b2c35d86c90d9a1b3c07e8183052e05f40408ed5008a0b8400088430e4a02d439483030cb607d42b884e302c22f145a38bff001204bc55b400181360b8437786cb0dd61b241228a41148e293400086110592240a029c00d0d9a1b3c0c08152807700bc006807f1556003404d86cb0d921b3436786bd03461eec089857b1aa6127c49c8348806f01fc006402f9556008401b8021007200bc54f4039801a1b2c36690f6806f2a842408aa6805f1234553400d801a026c5df802e8063026c419402f806200dc010802f09061254006803b0a622b02018c037004200bc006867f093202f2017c037005e00e450b8031012a28540bb8a1e807300840ad80391446061c5164039806e1b2c36686bd012a15ec0728a14806f28ac04d86cb0d9a00e40298a991576112c85e8405098228f47b9803714f5014e0a780208077008436586cd089604c201ccac30042121456940378592099a019c04104d500c604d8a1d001a1b2436686cf012a28540898fd71c8e284c1708a1b05920ab429b8020805f19fc006c09b001a0474151402d80822612006c00d05021b2c364802d15a200e40068aa5005b026c01682810dde1afc37586cf005e00cc01882c1006e2e843ee838706d60eac0808a9b14fe2ad452e82c903de28fc0e6810d048900de01b86cb0d9200e61c38348806f026c54d8a7f05862a32018c033005e026c01682810d961b2401b87dd070e0dac1a4809b001a087c02b8a9b14fe2ad452e803105d207bc1138ad90cb6039c566847109d2020a01bc02f01360034016821f05020b6c01b8a9b14fe2a3401c847101ce392456c403981360a0401782db006e2a6c546802d00da29fa01bc6cb0d9201ec3c54033805e026c152402f805a0a04006809b05122a3c1448aab00f6212c11d8699006e0b04017803305ae2a7451b82e90f5500de36486cb140e1bbc36686cf218a2e4454f84e5123100ce36486cb140e174436780ad04961bbc671896d074a0adc48480b31ea210b2017c28915561a64364807b0d9e1b2c056827d04961aec60886c91f3a338c4b6402d805a0a2450f402d850228b403d86c90d96026c50e800d14521a6450388230d9e02b407982a514360534805824f05c21ff451387dd06d613a45108a1705d207bc0fd400d818e00b42538469001900ae3208272801b0034015809b0d921b2c0638683069100b60638471001a00ac04d849b006609f40168a7b14562a645618031213e1cb43cb80371596100c2de802f011e18945838ad51b1a017201bc09b153229ec36586cd080e1ff4268803913960b8451e80bf02c900be0638471005a28ac04d8a99005629ec018909f0e5a1e5c24d8ac30066003420185bd011e18940828ad4805b) (q (ReplayFast.packedGroup 6 0x1044714129808225b2092c04112b504860208948823f0104458411d808222ba08cc04111a9045e02088da82230104455410d80822312082c041100d03ee322802081eb175400540f38a8e002a070c1211151035e19880b4813b01a43d4805b2076016c15b809c819b181406680d7056220ea044c08901c103ae270845109b901fe03f838702cd02fe29585b1096e10aa051c30d07690236307834108d60234009c3410b660c5c00d8521002612cc061408d811e0d0423584190c32184c12585f506e2025405a9059014630dc05f80839d36006a02cc20b016901261058132801b0034075402f821a0036079804900b2082404189e1005e232c0068be30225016601788cb010627840968059022d020e4498d51011a044408281171412003401788cb11260e1c1a080830b5e1c6408f876d07660f5c1f58b9f035a08240dd400d811a240c4498117140e003472940838106224a046c117005e232c17b80fa805f045c1f2802f01ea02345ea8221009100be08b809b140e240c18783e507d20ecc1a083ab005e023208bc11107ca04644b2821b0222282431588ca8223012457188cb06da0442089cf350832203c13541118222259c4b24111802224ec76b89e0821b09544c041058f2a224a02cc05907d50406105876481fb0ee40cb40fb82122782075c00f130101ee03d81b2805f260472980eb034a002c0ce81a103220ecc3e882bb167e116c4f087170b7600bc44940f5811a2e8c005810913c2029c4c0819d03420644008893b043a0ecc6f187d1095a0abc0a8408d811a3e6407a408d8b6602342ed8a090136281c4c089cd1746002c0c881a1033a03ec4f085430b1a378c25680fd1206394c18783b30dea3e5c3e884c5133103f6402805a81f717044f98f8681ef407c2f540f58136281c2d9808d1302394c463890281e7004449d40eba01e03ac8a28a0681d72604008893b06da36b438789e10766394c48180011196344c76b8d0906621b644b240e9808227aa073c5b1011901f603e84a50041039603d8f8481c7338c67c824b01ed021e4d1800a8003000404340e180021dca063c00106fd019600080648187000412040bf80021f5205ec001165502ee0008416817300041f940b580021ee2059c001104102ae0008b64813b00047aa409b80021d2204ac001204502460008fd4811f0004620408d80023ad2044c0011c7501ee0008d6480df0004626406d80021792035c0010de101a600086c680cf2524199896e80af16ac005405399fa0b0c679400b8e2a002a028c1d920a20b7200bc649004100361d98474801701040298051001627ec02b86470041002e0298057013a00344f88011126a092c00b80510d22019c4be806b00da0d3c093800b1d3e00d403488a9054e33cc4b0400b80a200344f8800b138e005c20c8427027a2762036c0530022019c4be824b00a224d4198833302522582035c05300ae00344f88021049600ac13b804880cf014c02b80210496038c028405780ae00344f889fb0c9e002c22b89c680af002c4e3800d13e2108c1258051064a0b8404584cf0a260442029c011126a338c4b08051002e22a4008893519c625840288121002d014600889350016271c00689f11202093c1a683530d6e049c30b8419084e1a044ec4039849e1152006c011126a00340fb8960801b00340488016801b00e44fd814b0016271c02880210a2a014c01a800d08bd014e028800b1e02096413484351b51014600085ff0016014415e805306b63a8c2208b5c80a7002c01c8051057a27ec0a58017006a19ac36a83391b5101462ff8d93082a04da01cd07b002d002e000800b13f61d2400b401b8682316c1d483ab0576067406e400b801627c46d4800b13e237bc01c89610496006a01cc001001627c421984470bfe00e412c8b5c8073002c6f789f08027147c42b400b801600ac3278c130041002e0338017001600e41e98baf0496144c34d8019056226c4093825b0c2a24d2005c00b12c2014c009806d0016258403380171f52197415a80570cd600d4028801100d624d2028c0171f5212dc05385b900a22dbc0008773022e048c0ed40578002004c00b82b500da3ea432e84b70d3a0c2c4c780511841004e009824b0016258400dc01119c624d2009c41900ce005c16f89010032004c7e8869d09aa25f418583830119004e57e86648017005c009801b0016029c48084191dee004449a400b803601b402b80170b7239ec0378e9b00160aec06e819d10cd002e033819b1202006434e830b001501be25b80570d22019c3798017019a01bc15e860d068e3df4608406f986e25cc63b406d80ce144c622869b00de19a46e980348037005c03385b907a6240400d82bd057601b4334866b0e9a00d40018dd300f6144c2698c2d12fa004449a808917523edc0e781270885022610a8f0280f7015c00b815d190e316c002406d80ae005c34d8fd10a2625f40ae8c872266028c25b84b3078a06ca00dc05700ce005c3ab80190d363f44289897d02ba321c89980a309662fba00cc6690cd605ba009c01700ce16e4036801b00321f0443b80a3046a01442898013033a138c34d8ba90cd219ac15d816e80db005c307806700da24043cd875703662cdc1d983af1ad2068401a8b1b0cd23f44618897c80db005c05382b70f421d5c1858b370d3a1fd4334875080d7) (ReplayFast.packedGroup 6 0x1c5c6f185bb095a19943608e0881270a9c1d281d51c49019607081550022055c04d80e9017201cc1878065001a093c1a0888d01c2394c0aa406580ca00d42fe8f0104b20d041c6406581c2055404d80e902d604c436a866b017201cc37c8223076600341a083ab034205ec00b8fd080c30284030806b019602a404980db0d8a01941d583af00520c0462a40db80c2036c049800b0bc608fc05540db8d821b0c51780f08197018406d80ca8127024c07380f082e3053c016909702b903662a180d882d70f6402040d983760552067c0d9019e23320b1c05d001904d60a6909702790206136808102e503ee01a80fb001903e627e805e80b700bc0ae805b01da16c4386405b805e05747398031026a34d40428173005e057402d816304da144c0888121099e07146b48127006a03e470a81ae81f3104407c41638a26045c08881a70a6214dc0068173039e3a7209ac02f02ba00c409a85b11c3104d638e897b010a17ac1168243035d016e10485eb026a069c006803100b602140b985130a6e073c26741358062016c0b9802f02ba39cc0908209022e04441368d69006a117474e841902b203e620c81991d46003202dc031005e0574739812104121c740f585b1081e17bc13685130a4235a401a82a91862016c1858b5680b709b434f866910d500be018811700b609b47298031022e016c136830f005e021416682a707662bc409083b91c62056a02dc031005e02140888275024203e40e083eb03220ecc1dc805a81f300c40d3800d005e02140b982091ebe073c22e84ce805f00bc136840f04120f6c1f640f78e1e19a47ef8706805f00c408b802f0322044407c819302b60d047068e52805f00c408b8d6d04da00bc04381d3041203dc090826d0cd219ac01a80eb1ba500be6b6826d0062045c18785b1026a08240b18121005e33f40ad402f84c600bc0ab8023176d00be01881171ada09b409a820904c60c3c6f184ad0bd6144c2958f970d4219a40108e13005d058e38785ef0a261f2c7cb41358062074c08b40f980ae03ac07c40cb8096002a018c111058200c400c815b02c609d4136870f010e26ac0c980350b062bc438083b30cd20e7c1d081350d6e1acc13186310196005a0b1c5cb0031050e02580f50015008632780208017167c00540f98b42002a078c5a3001503ae25c800a81cf12f400540db8b8a002a069c5930015031e2e1800a8143069400540938aa6002a032c555001501862d6800a80a316a4005404f8b4e002a025c54d0015011602781428077036c3d74031803200c44ed8321006a09d4136800d1cc60db40cc4031803209d413689db006a018406f8c650019006600c826d006219a401d801f211900ee00c826d02c60574090815b077200c4334809b022204240328157001606cc2a183a101f21642018c01904da058c0ae812100621c6401d800102b60ee408886f903661c7a01dc01904da1c64627800d02d601140c5803518f606642fb900680630064032826c8033313c00c800d00620604302803b0042193c22b81730b5607cc04984b9096a1a6c289870b0e9603ac02583d08077304c0c04031989e0064006803103e6029c25c80d317ba3ea420c85131cc61a6c34f80350c9e0c2c01084650d1d00c6627800d02e600c401d802080630064078815b024221b40ae8b29182600d200cc051001604843d380310cd6006401a82a7056e18146e9815b095a04240ab8db51bc61bd40c881b3073a0444198886d0b6602d40ae866d047d00c66278051001a02840ae80e702e60604548860500610286090805103de35a40e5803480b71fe40ad4051830219a4343868902121814005812102ae150c02d815b03ea16ec02881110366378c2568665054e386c0ae80e703e205ca028c605012a056c090886d0b6620743e7815d02e20ee467e830b0ba6014405080c683eb048437e84b103de0444436815c83e70484334866b0eea00d20c0c121189e00341608181006a00ac36a85f70cd6117c3188d691a621a7417881f303de09220f8c00b02ae150c436898d0222061c0d9877080b7016c25682310b21016e02d8a970c0a0ecc6b4803483df0ecc1dc877902b5072e844800d0c0a3f0c01081cb01ce2a440b941cb8c9e426c0ad815d077204240ab8425039507b664680210ad6193c00641e7849e3f4433483cf222d0796008812083bf026408e41d182e60ffc0ba41cf88460082057c0af004107360b9824f02e9018e79f806283870ecc1a083af07d2064408f81830385007e19283d701361c64059801f167a1ab20b1c16301d906fe3f080ec808311d4076402f808200ba006c0410019044e020811280cf0104033401980820062021c041008506ee020829a810b01040424185808206120d9c041053106c60208842835f010419741ad80820afa01ac041006906ae020883c8353010480541a38082199a0cfc0411af506660208744832b010448c41898082204a0c3c0410e49060e020913e830301043f7417f80821f9a0bec041129905de02089c282eb010447941738082249a0b7c04112ed059e02089d282cb010445f41618082234a0afc04111490576020891482b701044874157808224b20aac04111f1054e0208908829f0104472414d8082242a0a5c041130d04f60208a10826f01044ea4133808225ba098c04113d904be02089588257))) (q (q (ReplayFast.packedGroup 6 0x4247088025029205042a28159165e0c6c2bd80e506de03fa012ce11020201146dc4007800e38442a2806d1b72258c01280450416137a036cb6901d901963cc800c80b7016c13681170242003c60b815c80b7016c007815c80b7045c2e5870f04da03dc7e889ab035500ee090803b0136016a02fc6fb0daa265401a403b834e0ecc01d8ff902b900ee01783b9000e056a019c0e9002209b42d9816102ce3cd4213801d0019006e019801d001a16cc00d819f01d2065464e401b8b66006c0b2817702ea3b5c17b812e803716cc02a801b007601b202ac15f1e6e055201dc24d04a2092c2d986ed003600d40158e630702146c20e810d020a013c52c81fd0ef60aac77a81250182015200dc6ed07c626ac4ed84ad0b76034c00d8db5024900ce0b785b3023e004400e800d0066053c12781711e861c8401a403382de16cc08f801d001a042479b8072803b16bc027801d0066019401d805f01b1019600885ff0b6609fc08f818302de05f419080b10fb2053a01dc033003a16bc027803b00bf16cc020805f00c30474096812480bf17fc04e8fcf03d101062ff834f06a60cc4125809d0c4601e4092403b8066007400885ff0b6616bc13f80b10076059c0b0819f0fb2054a01dc5b3002216bc2ff827f0dda00ec38283b31ca61bb4734812a807716cc058804f0b5e17fc2dd806f0b1612b46c982a71f9a05d40af815503462e5479a4033809e00442d785b3006209b40ae802f01b2045c04285bb061e0b34038858a803b00442d7804f0b6607dc018811102ba00bc06c8596803736d42c78193021900160028013a0f6001a002c16b068200141d583b3000e3d1400983eb041217fc1a08005000e0254048885b0c4241fc0464013829600b46b480350bfa02ec04a88608013378c03882ca800b00241a08091000900262ff8006800b06840ce8191000a019403080e1000e002438b8de30b7612b405b802902d22cfc0a88ec90bd500260d08061000e06f400e4005800e24ac00880b9000e41ec0028e15024e0d4c0ae8fe104d9001e002800d01c205ac04d80b9000e052c09e8009026e00440908041026207b40f381350069002600380110075001e00880090066001a004c011001a026c2d9806b000a017c0048065008209b404780030682006c7298013186e0ecc03d4009801a323404d805f000a2ee4004808f177200d41ff800480bf026c05c800d000a0574016824f00be2ee4036cba50069017e0068005049e115420c8012800f026c05c80e1000a003402f824f035205740e98209000d017e05c809b000a017c136815d061e249202fc0b9000a3c641a681270d6e017c0b78093020e019202fc4550832109c340806480770014006816b0242093c041845480671b0c019803b074e199201dc34100d900ce07080b90b6602cc0308005001a12b401980a900da1b14198833b00be019421f803a80bf150c02f8173039a0d3202fc4271ed239d42664033895a01840c880331bc60192019c0110172064425685b301660184002800d0b22163c2a085bb1fee00ec0ae847f011d007601482bd16361994284805e800f16cc05c806d0342018405986f301c201f400e88770f362c6c1d486650612001c28480890826017a00ec01106e202e42d980b3001a001403b801d00662bbc337803b9fee09b40ae8081061e008435040338b6602cc030806d034202e403e819d03221bcc07080650e2e16ec2f58de31c4612b46e7803b024e14940198e4e80ef16cc05980b900c201b40d0807d033a0014006802900ee093c2e0806501261154213816e80ef1bcc006826d02ba023c050802100ee02ac2f580f900761492055c06f1f9102861878fd10d4219a4289865f018a17aa047c26d006a02b44d4407d801a038436085f50c0a182c30689f3006a21dc4b1835f00ca05c40498199015a184a036c5b30166003400280e101520ebc153852700d601b42dd85e303b208fc0458e25016a02f4305803506be34c4136406d81c201b42d983af07560c0403085eb103a01f4302860b0cb2197428884670f8a03ec22580330b1101f6067807d011b02a405a406d8b6601b45ef407d919e1ca403e40838832109c0ac8064804f00440ae400581c2176c01380050342003c2d980b302a6020c0ba808d001a0a1400984191cc600d43f081b0811b17fc42d8621088e00a459b8279057a3ec2041c2850106218c006408382aa109c73181b1021600d2013c027003a182c1a080b4800b16cc07080a102ea31dc04181d703b6088410b806d000a02fc3a68ed5178a02ba002c0e1014205d42d9808303b616540a68c77015202cc0a980050766006c6b480030069020e07080a102ea023c63b808d192a01b4041408d81c2004405480cb0b66045c11f808d0c16035c1a7408d8b6608fc07080a9014205d41d881550022032c08b8029186a1cc4055800d06a63274308808c815717fc05540a181c2003c0a785b300c2130407381550142049c0eb8fbf041215a47ed83ea81430384008811700c216cc059815301ce05541a783311f420eac0a683b31ad20282073c011022e150c06583531ed2092c06dcdef0019032e2d98127179606c2050cbe70069024e07080610a8601040ba8f69024e06c41c380e10b6608840c782388083024c1d9804081270184127834100820fac1a98209024e03b404983af0322) (ReplayFast.packedGroup 6 0x43400580130262008c0aa83e907de0eec03a83ec8027444c7ad81548023001418781552226007a002c0090696000c0868125000a338c098824b00220c2c1878155000600a48488ef4802339dc1f44009804e0044001802f0b7600c408b8009024234c401a8e53182e0ecc0ad8f7f01d9002600180310002006c022815a800b01cc001810d0c56055a001c0130006000400b814b026204dc00c814d061e16cc00281331ca6074c104801d19c630ac16881210736022c0ee8127028e04e401b89f3001a002402585a4803b000c0008017002604c409b8019029a01bc0f24019803e04cc008812100ce338c67c80ed0496049c00c830b05b60a9c1d187b48033007c0998011024233e40938ce3029616cc0cb83b701460fb410481dd03ae022c0c88cf7046e0b040da8c4f055600343be87bd0ece145c10640178016000c0008013037e00d469885bb01da08840b68ea518ae080c03885750781000e00985db0006004400b801902ba048460b81168033000c076801919c6092c31188c1088e17fc02c40198006005c2ed8013001a00641278155029a053c0768049079a008402e86128033338c00140178bb6004400180e30031000e00885db0016004c001800503c604ac002817d02b6005c3028033050200340f38e910311005e09980350cd6088c0068fd111de005a001c0050bb604cc0098c4f001a000c01a802b0cd62e941258e93131d000e002815b003a0334001881d161638ba00ec0a7000a056c2ed817d0b66092c16f905f0c0a0a840938e0505020dec2b980688037006c068800c8027002c009813d15c603b2009c00b085e002c01685b3000a03f4094400b803a004413a800b02ae004c0aa801f00b60492009c00b0022055c0d3800d002600e2005c01d002209d400581210082056c1dc82750032048401d85bb00bd010613a80190079002e0d3800d002609d4020800b1e6a33e46718119024e092c12780ed029a1ed44cf8f3c80170074020839900261a441dc8053028a0644005812d009a0142005c5611c9e1504358804f1d9e002a029c1a7001a1a440da8ce3049e01461998ce919fa051467980ef03c20b9418990eb041901060d3800d0136004c00882751e6a115408e824f003e06b200ec01d02fa00440ae80731dae026c08f401d84ea007c01e4013802201040ae82750026053c00f817d003a0104009814f00e6014c02a816e80270104008815d0832015c009817d00a2338a02bc01100820574160804780e6047c76b803d02f9010600880410026011c092815700b6015c0aa405b84ea02640984057824a069c03240558832109c65e800c80a71064627852d02c50146125824f00d9013613a8119023a00fc199805280830104023c0ed0832069c4078162808301040088275026204340ab862b007a0492020c01104ea007c018804102620494315810c8083069c006864700b900fe671806106a500ce26188608053000402b80f5009617c40a1401d830633e2000c2750002001c00e803315f5007613a80011b5a0ecc2e58087002209b40148461111e058200dc2750022016a000c70f003a000400880310e1e007401f82c104ea001c00d806a807f0074388803f038e0c9c65a401d801e0104014801104ea016c00e800c808301042d9804703ee00a2023c0290022003476280350056425c0e88e6319f22b6c20c81270ada0552020c029002200740068ec5006a33e46718127039a093c02a864b1cc500763878275003a13d2014c029007a00a409582750252003c0fc817c8053444c003812f0022056c01481250a861c3c000806100823da40064029989e0034889812f005209d409480471d8a00d2023c04707020492023c0f300a2382c731402984ea04a40c4910d0055007e00f802381c20d043fa80230336011c08a804d0051011e01187a103360a4c01187a1056e3dec0cd82950682011c0c281030ed20a1c84940478046066c1a087f501c2046c130802880470adc3bc80e10116043c0118c81008e029404b8063077a0c2c0e1404781c2008c08783410fea0adc7bd8f290ef20c840148123023602246089093008e027c62d84b30cc6140c03b818503922b9c03f8bc1018501de147828b0bb9011e3e680d5030900a61a087f5056e3dec79489f306863044196808880470d043fa81151176011c01489f30046027200fc01f0ef101c602580c70af100f60028014804b015c07584dc802b0d04022834b000e005409381a3030e42040b6820b070e30e401e800d01f6262200ac007008a0054012810f02aa057c0a98341034e03b40b68fc5022605e40c6827d072e0372012c341008a03b41058025007b17fc1c64015819200541a08045069600f40228353002a01bc022403d800e061c0c1816d070e0bbc729401592ce001c02281a302aa05fc1a5814d035a0d3c1a9855f083200f435b8335066e092c311800d0c22017420f8c13002a00d43af8d311dbe18ba037c24b049e036a036c6230019011600880c9000e057401785bb02ae044408b8341008a09b41878e5303a60ecc0638717032206e44cc83ac808b001c01785bb02ae044407680450412069c063800d17c61c5c2a18173036e3da2022c3eb07661db2012cf190019001e43180110b5e1c547088007004a04ec0a480450212078c3b04045804a38440a4813b008a113c7d6404586ca)) (q (ReplayFast.packedGroup 3 0x4217819f19f200f40944001800200340048003008d0036004834b000600040c1800b19f205f4002d11300450006001800900020034002801f007d0016001800d0012338c0028d09002a0472006c001000a000c004824b001a00f4125834b00223b5c79a812b0832188c02140118232047460b815e801b00040048003003e00340ef8118801b0024000801f000a00340968d131dae327435c812f08323da4036400d801200140968d13193a1ae420c8623001a017409f852b004900062ca8000800b0014008824b0026000406f803c8027004412580050012000c086800b004605541ab80da8023004400280090006) (ReplayFast.packedGroup 1 0x30dce0002001c3890003001c007800b000210bc0048003001600040cf8cf9000a04a2004c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26013 : (runProg 6 (evenMask 217) (s26013,get4 s26013 0) p26013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h69 h84 h91 h94 h107 h108 h112 h116 h117 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4511,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),Z5854,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),Z7798,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2541 121)⟩,⟨⟨Z189,(R Z4863 u12 12),Z189,Z189⟩,⟨(R u91 (R u84 Z952 84) 91),Z6422,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,Z1826,Z2859⟩,⟨⟨(R u71 Z367 71),Z5290,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z6814 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2012 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z586,Z5641,Z586,Z586⟩,⟨(R u91 Z1423 91),(R Z7132 u28 28),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2256,Z3546⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 Z797 112),Z5994,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1723,(R (R Z7828 u108 108) u116 116),Z1723,Z1723⟩,(R Z2611 u118 118)⟩,⟨⟨Z290,(R Z4903 u12 12),Z290,Z290⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6542 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z1857,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z430 65),Z5362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z6864,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u112 Z2058 112),Z3319⟩,⟨⟨Z631,Z5682,Z631,Z631⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7273,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R Z2345 u125 125),Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4779 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z6114,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1754,Z2667⟩,⟨⟨(R u7 Z314 7),Z5015,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z6634,Z1076,Z1076⟩,Z1924,(R u121 Z2961 121)⟩,⟨⟨Z479,Z5410,Z479,Z479⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6891 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2083,Z3384⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5714,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u27 27),(R Z7472 u116 116),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R Z2427 u43 43),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4832 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z902 84),Z6294,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1791 u43 43),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z335 7),Z5230,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z6721 u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z1974 u118 118),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨(R (R (R Z517 u12 12) u27 27) u43 43),Z5564,(R (R (R Z517 u12 12) u27 27) u43 43),(R (R (R Z517 u12 12) u27 27) u43 43)⟩,⟨(R Z1340 u94 94),(R Z6980 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3469⟩,⟨⟨(R u7 Z707 7),Z5777,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1598 91),(R (R Z7650 u28 28) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u112 Z2489 112),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4583,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z5862,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z7806 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4877 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z998 84),(R Z6454 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1830,(R u117 Z2864 117)⟩,⟨⟨Z386,Z5310,Z386,Z386⟩,⟨(R u71 Z1175 71),(R Z6840 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u71 Z2019 71),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z595 u108 108),Z5653,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z7146,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2310,Z3551⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4737 u12 12),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z801,Z6010,Z801,Z801⟩,⟨Z1735,(R (R Z7849 u108 108) u116 116),Z1735,Z1735⟩,Z2620⟩,⟨⟨(R Z294 u69 69),Z4941,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,(R Z6558 u28 28),Z1044,Z1044⟩,(R (R Z1869 u108 108) u116 116),(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z446,Z5372,Z446,Z446⟩,⟨Z1223,(R Z6870 u108 108),Z1223,Z1223⟩,(R u112 Z2064 112),Z3326⟩,⟨⟨Z644,Z5693,Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7297 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2380 126),Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4787 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z6130 u28 28),Z859,Z859⟩,Z1758,Z2672⟩,⟨⟨(R u71 Z319 71),Z5034,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z6650,Z1088,Z1088⟩,Z1937,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z484,Z5417,Z484,Z484⟩,⟨(R u121 Z1280 121),Z6895,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u121 Z2117 121),Z3412⟩,⟨⟨Z680,Z5738,Z680,Z680⟩,⟨Z1583,(R Z7502 u28 28),Z1583,Z1583⟩,(R u112 (R u107 Z2432 107) 112),(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4839 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z906 84),Z6326,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u107 Z1799 107),Z2825⟩,⟨⟨(R u7 Z339 7),Z5250,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z6744 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u7 Z1981 7),(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u91 Z525 91),Z5579,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1373 91),(R Z6995 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2186 u108 108),Z3489⟩,⟨⟨(R u7 Z716 7),Z5782,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7695 u28 28) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u112 (R Z2501 u108 108) 112),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4643,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z783 u12 12) u48 48),Z5872,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1701 65),(R (R Z7813 u108 108) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2576⟩,⟨⟨Z269,(R Z4891 u12 12),Z269,Z269⟩,⟨(R u84 Z1004 84),Z6498,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z1834,Z2878⟩,⟨⟨(R u1 Z398 1),Z5344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z6848,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2024,(R u126 Z3294 126)⟩,⟨⟨Z599,Z5661,Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z7154 u108 108),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3612⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4746 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z805,Z6046,Z805,Z805⟩,Z1743,(R Z2635 u179 179)⟩,⟨⟨(R Z298 u69 69),Z4989,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u117 Z1053 117),Z6574,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z1897 u53 53),(R u57 Z2940 57)⟩,⟨⟨(R Z462 u12 12),Z5391,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1235,(R Z6880 u108 108),Z1235,Z1235⟩,(R u112 Z2070 112),Z3353⟩,⟨⟨(R Z650 u69 69),Z5699,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1499 u125 125),(R Z7375 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 (R u112 Z2388 112) 126),Z3726⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4796 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,Z6146,Z884,Z884⟩,Z1762,Z2680⟩,⟨⟨(R u71 Z327 71),Z5049,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6682 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z1951,(R u57 Z3019 57)⟩,⟨⟨Z488,Z5526,Z488,Z488⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6899 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 (R u107 Z2125 107) 121),Z3424⟩,⟨⟨Z689,Z5745,Z689,Z689⟩,⟨Z1588,(R (R Z7529 u28 28) u116 116),Z1588,Z1588⟩,(R u112 Z2437 112),(R Z4006 u12 12)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4847 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z938 u20 20) u27 27),Z6358,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z1818,(R Z2849 u53 53)⟩,⟨⟨(R u7 Z343 7),Z5260,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z6760 u108 108),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u7 Z1990 7),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5590,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1384 91),(R Z7020 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u107 Z2228 107),Z3503⟩,⟨⟨(R u7 Z723 7),Z5826,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,(R (R Z7750 u28 28) u108 108),Z1640,Z1640⟩,(R u112 (R Z2505 u108 108) 112),Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z5970,Z790,Z790⟩,⟨Z1712,(R Z7821 u116 116),Z1712,Z1712⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨Z286,(R Z4896 u12 12),Z286,Z286⟩,⟨(R u84 Z1013 84),(R Z6518 u108 108),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1838,Z2897⟩,⟨⟨(R u65 Z422 65),Z5357,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z6858,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2052 u48 48),(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z624,Z5669,Z624,Z624⟩,⟨Z1447,(R Z7163 u108 108),Z1447,Z1447⟩,Z2336,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4768 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),Z6074,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1750,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨(R u7 Z308 7),Z5000,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,Z6610,Z1060,Z1060⟩,(R u117 Z1905 117),(R u57 Z2947 57)⟩,⟨⟨Z472,Z5405,Z472,Z472⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6887,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u112 Z2074 112),Z3372⟩,⟨⟨Z654,Z5706,Z654,Z654⟩,⟨Z1557,Z7439,Z1557,Z1557⟩,(R u126 Z2394 126),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4820 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z6202,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1787 u43 43),(R u117 Z2758 117)⟩,⟨⟨(R u71 Z331 71),Z5203,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z6710 u116 116),Z1114,Z1114⟩,Z1965,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z492,Z5540,Z492,Z492⟩,⟨(R Z1336 u94 94),(R Z6949 u28 28),(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2140,Z3430⟩,⟨⟨(R Z702 u94 94),Z5766,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u91 Z1592 91),(R Z7616 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u107 Z2444 107),(R Z4018 u12 12)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4854 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u91 (R u84 Z945 84) 91),Z6378,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,Z1822,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z363 71),Z5275,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z6783 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1996 7),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z578,Z5615,Z578,Z578⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z7108 u28 28),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3519⟩,⟨⟨(R u71 Z739 71),Z5831,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1655 u94 94),(R (R Z7766 u28 28) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2515 57),Z4451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4535,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),Z5855,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z7799 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4865 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z958 91),(R Z6442 u116 116),(R u91 Z958 91),(R u91 Z958 91)⟩,Z1827,Z2860⟩,⟨⟨(R u71 Z368 71),Z5301,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z6822,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u71 Z2013 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z589,Z5645,Z589,Z589⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z7134 u28 28),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R (R (R Z2264 u12 12) u43 43) u48 48),Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z798,Z5998,Z798,Z798⟩,⟨Z1724,(R Z7830 u116 116),Z1724,Z1724⟩,(R (R Z2612 u116 116) u118 118)⟩,⟨⟨Z291,Z4932,Z291,Z291⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6546 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R Z1865 u108 108) u116 116),Z2914⟩,⟨⟨(R u65 Z431 65),Z5367,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R Z6865 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2059,Z3321⟩,⟨⟨Z632,Z5684,Z632,Z632⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7275,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2346 u125 125),Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4782 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z6118,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1755,Z2668⟩,⟨⟨(R u7 Z315 7),Z5016,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z6638 u108 108),Z1077,Z1077⟩,Z1925,(R u121 Z2962 121)⟩,⟨⟨Z480,Z5411,Z480,Z480⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6892,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u57 Z2089 57),Z3385⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5715,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1580 91),(R Z7481 u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u112 (R u107 Z2428 107) 112),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4833 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z903 84),Z6306,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u107 Z1793 107),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z336 7),Z5233,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z6724,Z1129,Z1129⟩,(R Z1975 u118 118),(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R (R (R Z518 u12 12) u27 27) u43 43),Z5572,(R (R (R Z518 u12 12) u27 27) u43 43),(R (R (R Z518 u12 12) u27 27) u43 43)⟩,⟨(R u91 Z1369 91),(R Z6982 u28 28),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2180,Z3470⟩,⟨⟨(R u7 Z710 7),Z5778,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,Z7668,Z1603,Z1603⟩,(R u112 Z2490 112),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4587,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z5866,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R Z7808 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z247,(R Z4881 u12 12),Z247,Z247⟩,⟨(R u84 Z999 84),(R Z6478 u108 108),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1831,(R u117 Z2865 117)⟩,⟨⟨Z387,Z5312,Z387,Z387⟩,⟨Z1182,(R Z6841 u28 28),Z1182,Z1182⟩,(R u71 Z2021 71),(R u126 Z3291 126)⟩,⟨⟨(R Z596 u108 108),Z5655,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u91 Z1430 91),Z7147,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3609⟩⟩,⟨⟨⟨Z35,(R Z4739 u12 12),Z35,Z35⟩,⟨(R u112 Z802 112),(R Z6014 u108 108),(R u112 Z802 112),(R u112 Z802 112)⟩,Z1739,Z2623⟩,⟨⟨(R Z295 u69 69),Z4950,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1046 u53 53),(R (R Z6562 u28 28) u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R (R Z1870 u108 108) u116 116),(R Z2928 u118 118)⟩,⟨⟨Z457,Z5377,Z457,Z457⟩,⟨(R u84 Z1225 84),(R Z6874 u108 108),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u112 Z2067 112),Z3327⟩,⟨⟨(R Z646 u69 69),Z5695,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7312,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2382 126),Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4789 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z6134,Z864,Z864⟩,Z1759,Z2674⟩,⟨⟨(R u71 Z320 71),Z5045,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6658 u108 108),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z485,Z5516,Z485,Z485⟩,⟨Z1288,Z6896,Z1288,Z1288⟩,(R u121 Z2119 121),Z3413⟩,⟨⟨Z682,Z5740,Z682,Z682⟩,⟨(R u91 Z1584 91),(R Z7510 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u112 (R u107 Z2433 107) 112),Z3955⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4843 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z907,(R Z6334 u108 108),Z907,Z907⟩,(R u107 Z1805 107),Z2830⟩,⟨⟨(R u7 Z340 7),Z5253,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z6746 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u7 Z1984 7),(R u126 Z3200 126)⟩,⟨⟨(R u107 Z526 107),Z5580,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u91 Z1375 91),(R Z6996 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2187,Z3498⟩,⟨⟨(R u7 Z719 7),Z5786,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z7698,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u112 (R Z2502 u108 108) 112),Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4646,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z785,Z5954,Z785,Z785⟩,⟨(R u65 Z1703 65),(R Z7815 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨Z270,(R Z4892 u12 12),Z270,Z270⟩,⟨(R u84 Z1007 84),Z6506,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1835,Z2884⟩,⟨⟨(R u65 Z415 65),Z5347,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z6849,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2030,(R u126 Z3301 126)⟩,⟨⟨Z609,Z5662,Z609,Z609⟩,⟨(R u84 Z1437 84),(R Z7156 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2323,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4748 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z6054,Z811,Z811⟩,Z1744,Z2651⟩,⟨⟨(R u7 Z304 7),Z4996,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,(R Z6586 u108 108),Z1054,Z1054⟩,(R u117 Z1900 117),(R u57 Z2941 57)⟩,⟨⟨Z467,Z5392,Z467,Z467⟩,⟨(R u57 Z1242 57),Z6884,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u112 Z2071 112),Z3355⟩,⟨⟨(R Z651 u69 69),Z5700,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1553,Z7378,Z1553,Z1553⟩,(R u126 (R u112 Z2390 112) 126),Z3732⟩⟩,⟨⟨⟨Z87,(R Z4797 u12 12),Z87,Z87⟩,⟨(R Z887 u20 20),Z6150,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1763,Z2683⟩,⟨⟨(R u71 Z328 71),Z5054,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,(R (R Z6694 u108 108) u116 116),Z1103,Z1103⟩,Z1954,(R u57 Z3020 57)⟩,⟨⟨Z489,Z5527,Z489,Z489⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6900,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2126 121),Z3425⟩,⟨⟨Z693,Z5750,Z693,Z693⟩,⟨Z1589,Z7547,Z1589,Z1589⟩,(R u107 Z2438 107),(R Z4009 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4848 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z6366,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1819,(R u117 Z2852 117)⟩,⟨⟨(R u7 Z344 7),Z5266,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z6762 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u7 Z1992 7),Z3211⟩,⟨⟨Z573,Z5592,Z573,Z573⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z7058 u28 28),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,(R u107 Z2230 107),Z3505⟩,⟨⟨(R u7 Z725 7),Z5827,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1641,(R (R Z7752 u28 28) u116 116),Z1641,Z1641⟩,(R u112 (R Z2506 u108 108) 112),Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4698,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u112 Z791 112),Z5974,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1715,(R Z7823 u108 108),Z1715,Z1715⟩,Z2596⟩,⟨⟨Z287,(R Z4897 u12 12),Z287,Z287⟩,⟨(R u84 Z1017 84),(R Z6526 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1845,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z5358,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z6859 u108 108),Z1212,Z1212⟩,Z2053,(R u126 Z3305 126)⟩,⟨⟨Z625,Z5670,Z625,Z625⟩,⟨Z1461,(R Z7165 u116 116),Z1461,Z1461⟩,Z2339,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4772 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z6078,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1751,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨(R u7 Z309 7),Z5002,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1064 117),(R Z6614 u108 108),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u117 Z1911 117),(R u121 Z2951 121)⟩,⟨⟨Z473,Z5406,Z473,Z473⟩,⟨(R u121 Z1268 121),Z6888,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2075,Z3373⟩,⟨⟨Z657,Z5707,Z657,Z657⟩,⟨Z1563,(R Z7442 u116 116),Z1563,Z1563⟩,Z2401,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4821 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z6206,Z895,Z895⟩,Z1788,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z332 71),Z5206,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6713,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z1968,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z493,Z5549,Z493,Z493⟩,⟨(R Z1337 u94 94),Z6951,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2151,Z3443⟩,⟨⟨(R Z703 u94 94),Z5767,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1594,(R Z7633 u28 28),Z1594,Z1594⟩,(R u107 Z2446 107),(R Z4030 u12 12)⟩⟩,⟨⟨⟨Z185,(R Z4857 u12 12),Z185,Z185⟩,⟨(R u84 Z947 84),(R Z6386 u108 108),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1823,Z2856⟩,⟨⟨(R u71 Z364 71),Z5276,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z6786,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1997 7),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z580,Z5627,Z580,Z580⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z7118 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3521⟩,⟨⟨(R u71 Z740 71),Z5835,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1658 u94 94),Z7769,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 Z2516 57),Z4463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4571,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z5856,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z7800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4866 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z961 91),Z6446,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1828,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z369 71),Z5305,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z6832,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2016 71),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z593,Z5650,Z593,Z593⟩,⟨(R u91 Z1426 91),(R (R Z7135 u28 28) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R (R Z2267 u12 12) u43 43) u48 48),Z3548⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4723,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u112 Z799 112),Z6002,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1726,Z7834,Z1726,Z1726⟩,Z2613⟩,⟨⟨Z292,Z4935,Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6550 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R Z1866 u108 108),(R (R Z2925 u116 116) u118 118)⟩,⟨⟨Z436,Z5368,Z436,Z436⟩,⟨(R u84 Z1221 84),Z6866,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u112 Z2061 112),Z3322⟩,⟨⟨Z635,Z5685,Z635,Z635⟩,⟨Z1487,(R Z7276 u116 116),Z1487,Z1487⟩,(R Z2347 u125 125),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4785 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z6122,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1756,Z2669⟩,⟨⟨(R u7 Z316 7),Z5019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z6642,Z1079,Z1079⟩,Z1928,(R u121 Z2963 121)⟩,⟨⟨Z481,Z5415,Z481,Z481⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6893,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u121 (R u107 Z2112 107) 121),Z3386⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5716,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1581,Z7482,Z1581,Z1581⟩,(R u112 Z2429 112),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4836 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),Z6318,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1794,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z337 7),Z5245,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z6727 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z1976 u118 118),(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u91 Z522 91),Z5575,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1370 91),(R Z6990 u116 116),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R Z2183 u108 108),Z3471⟩,⟨⟨(R u7 Z713 7),Z5780,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z7671 u116 116),Z1606,Z1606⟩,(R u112 Z2495 112),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4630,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z5867,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1698 65),(R Z7810 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z267,(R Z4882 u12 12),Z267,Z267⟩,⟨(R u84 Z1001 84),(R Z6486 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1832,(R u117 Z2866 117)⟩,⟨⟨(R u1 Z389 1),Z5330,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z6843 u28 28),Z1191,Z1191⟩,(R u71 Z2022 71),(R u126 Z3292 126)⟩,⟨⟨(R Z597 u108 108),Z5658,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1431 84),(R Z7148 u108 108),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3610⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4741 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u112 Z803 112),(R Z6022 u116 116),(R u112 Z803 112),(R u112 Z803 112)⟩,Z1740,Z2632⟩,⟨⟨(R Z296 u69 69),Z4951,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1049 u53 53),(R Z6566 u28 28),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z1871,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨Z459,Z5380,Z459,Z459⟩,⟨(R u84 Z1226 84),(R Z6876 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2068,Z3351⟩,⟨⟨(R Z647 u69 69),Z5696,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z7360 u28 28) u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2384 126),Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4793 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,Z6138,Z873,Z873⟩,Z1760,Z2677⟩,⟨⟨(R u71 Z321 71),Z5046,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6666 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z486,Z5519,Z486,Z486⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6897 u108 108),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 (R u107 Z2121 107) 121),Z3415⟩,⟨⟨Z683,Z5741,Z683,Z683⟩,⟨(R u91 Z1585 91),(R Z7512 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u112 (R u107 Z2434 107) 112),(R Z3974 u12 12)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4844 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,(R Z6342 u116 116),Z909,Z909⟩,(R u107 Z1808 107),Z2832⟩,⟨⟨(R u7 Z341 7),Z5256,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),(R Z6754 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u7 Z1986 7),(R u126 Z3202 126)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5584,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u91 Z1379 91),(R (R Z6999 u28 28) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2188 u108 108),Z3500⟩,⟨⟨(R u7 Z720 7),Z5788,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7739 u28 28) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u112 (R Z2503 u108 108) 112),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,Z5958,Z787,Z787⟩,⟨(R u65 Z1704 65),Z7818,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨Z284,(R Z4893 u12 12),Z284,Z284⟩,⟨(R u84 Z1008 84),Z6510,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1836,Z2885⟩,⟨⟨(R u65 Z418 65),Z5350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z6852 u108 108),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2042,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z620,Z5666,Z620,Z620⟩,⟨(R u84 Z1438 84),Z7158,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2332,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4749 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z6058,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1746,Z2655⟩,⟨⟨(R u7 Z305 7),Z4997,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1056 117),(R Z6594 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1902,(R u57 Z2945 57)⟩,⟨⟨Z469,Z5395,Z469,Z469⟩,⟨(R u57 Z1244 57),Z6885,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2072,Z3357⟩,⟨⟨Z652,Z5701,Z652,Z652⟩,⟨Z1555,(R Z7379 u108 108),Z1555,Z1555⟩,(R u126 Z2391 126),Z3750⟩⟩,⟨⟨⟨Z88,(R Z4798 u12 12),Z88,Z88⟩,⟨(R u84 Z891 84),(R Z6162 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1764,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z329 71),Z5056,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z6698 u108 108),Z1105,Z1105⟩,Z1957,(R u57 Z3029 57)⟩,⟨⟨Z490,Z5529,Z490,Z490⟩,⟨Z1322,(R Z6922 u28 28),Z1322,Z1322⟩,(R u121 Z2128 121),Z3427⟩,⟨⟨(R Z699 u94 94),Z5752,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u91 Z1590 91),(R Z7550 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u107 Z2439 107),(R Z4010 u12 12)⟩⟩,⟨⟨⟨Z182,(R Z4849 u12 12),Z182,Z182⟩,⟨(R (R Z941 u20 20) u27 27),Z6370,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,Z1820,(R u117 Z2853 117)⟩,⟨⟨(R u71 Z361 71),Z5269,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z6764,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1993 7),Z3231⟩,⟨⟨Z574,Z5596,Z574,Z574⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z7072 u28 28),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,(R u107 Z2233 107),Z3506⟩,⟨⟨(R u71 Z733 71),Z5829,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1653 u94 94),(R (R Z7761 u28 28) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2507,Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4699,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 Z794 112),Z5986,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1718,(R Z7825 u116 116),Z1718,Z1718⟩,(R (R Z2607 u116 116) u118 118)⟩,⟨⟨Z288,(R Z4901 u12 12),Z288,Z288⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6534 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z1848,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),Z5360,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),(R Z6861 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2055 u48 48),(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨Z628,Z5671,Z628,Z628⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7167 u108 108),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2342 u125 125),Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4774 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R Z6086 u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1752,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R u7 Z310 7),Z5006,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u117 Z1067 117),(R Z6622 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u117 Z1914 117),(R u121 Z2952 121)⟩,⟨⟨Z476,Z5407,Z476,Z476⟩,⟨(R u121 Z1270 121),Z6889,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u112 Z2076 112),Z3375⟩,⟨⟨Z663,Z5711,Z663,Z663⟩,⟨(R Z1574 u27 27),Z7443,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z2423 u43 43) u48 48),Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4824 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z6226 u116 116),Z897,Z897⟩,(R Z1789 u43 43),(R u117 Z2764 117)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5207,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6715,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R Z1971 u118 118),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5560,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1338,(R Z6957 u116 116),Z1338,Z1338⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3446⟩,⟨⟨(R Z704 u94 94),Z5774,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1595,Z7636,Z1595,Z1595⟩,(R u112 Z2482 112),(R Z4031 u12 12)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4858 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u91 (R u84 Z948 84) 91),Z6390,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,Z1824,Z2857⟩,⟨⟨(R u71 Z365 71),Z5286,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z6789 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u71 Z2007 71),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z583,Z5630,Z583,Z583⟩,⟨(R u91 Z1421 91),(R Z7128 u28 28),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3522⟩,⟨⟨(R u71 Z742 71),Z5836,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R Z7772 u108 108),Z1659,Z1659⟩,(R u121 Z2535 121),Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4581,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z5860,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),(R Z7801 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4867 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z997 84),Z6450,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1829,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z370 71),Z5306,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z6835 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2018 71),(R Z3261 u125 125)⟩,⟨⟨(R Z594 u108 108),Z5652,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z7136 u28 28),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,Z2295,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4734 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u112 Z800 112),Z6006,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1729,(R (R Z7844 u108 108) u116 116),Z1729,Z1729⟩,Z2619⟩,⟨⟨Z293,Z4936,Z293,Z293⟩,⟨Z1023,(R (R Z6554 u28 28) u108 108),Z1023,Z1023⟩,(R (R Z1868 u108 108) u116 116),(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z440,Z5371,Z440,Z440⟩,⟨Z1222,(R Z6867 u116 116),Z1222,Z1222⟩,Z2062,Z3323⟩,⟨⟨Z641,Z5686,Z641,Z641⟩,⟨Z1490,(R (R Z7288 u108 108) u116 116),Z1490,Z1490⟩,(R u126 (R u112 Z2377 112) 126),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4786 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z6126,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1757,Z2671⟩,⟨⟨(R u7 Z317 7),Z5031,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z6646 u116 116),Z1082,Z1082⟩,Z1931,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z483,Z5416,Z483,Z483⟩,⟨(R u121 Z1279 121),Z6894,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u121 Z2115 121),Z3388⟩,⟨⟨Z679,Z5730,Z679,Z679⟩,⟨Z1582,(R Z7488 u116 116),Z1582,Z1582⟩,(R u112 Z2430 112),Z3868⟩⟩,⟨⟨⟨Z141,(R Z4838 u12 12),Z141,Z141⟩,⟨(R u84 Z905 84),Z6322,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u107 Z1796 107),(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z338 7),Z5248,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z6741,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z1977,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨(R u107 Z523 107),Z5578,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u91 Z1372 91),(R Z6993 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2185 u108 108),Z3472⟩,⟨⟨(R u7 Z714 7),Z5781,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z7692 u28 28),Z1614,Z1614⟩,(R u112 Z2500 112),Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4631,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z782 u48 48),Z5868,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R u65 Z1700 65),(R Z7812 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2560⟩,⟨⟨Z268,(R Z4889 u12 12),Z268,Z268⟩,⟨(R u84 Z1002 84),(R Z6494 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1833,Z2876⟩,⟨⟨(R u1 Z392 1),Z5338,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,(R (R Z6846 u28 28) u116 116),Z1197,Z1197⟩,(R u71 Z2023 71),(R u126 (R u112 Z3293 112) 126)⟩,⟨⟨(R Z598 u108 108),Z5660,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1434 84),(R Z7150 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3611⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4745 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u112 Z804 112),Z6030,(R u112 Z804 112),(R u112 Z804 112)⟩,Z1741,(R Z2634 u179 179)⟩,⟨⟨(R Z297 u69 69),Z4977,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1051,Z6570,Z1051,Z1051⟩,(R Z1894 u53 53),(R u57 Z2939 57)⟩,⟨⟨Z460,Z5381,Z460,Z460⟩,⟨(R u84 Z1227 84),(R (R Z6879 u108 108) u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2069,Z3352⟩,⟨⟨(R Z649 u69 69),Z5697,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7370,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 (R u112 Z2386 112) 126),Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4794 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,Z6142,Z882,Z882⟩,Z1761,Z2678⟩,⟨⟨(R u71 Z322 71),Z5048,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6670,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z487,Z5524,Z487,Z487⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6898,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 (R u107 Z2123 107) 121),Z3422⟩,⟨⟨Z687,Z5744,Z687,Z687⟩,⟨(R u91 Z1586 91),(R Z7520 u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u112 Z2435 112),(R Z4002 u12 12)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4846 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z915,Z6354,Z915,Z915⟩,Z1814,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z342 7),Z5258,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z6757,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u7 Z1987 7),(R u126 Z3205 126)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5586,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1381 91),Z7017,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u107 Z2226 107),Z3501⟩,⟨⟨(R u7 Z722 7),Z5823,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R Z7742 u28 28),Z1638,Z1638⟩,(R u112 Z2504 112),Z4305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4687,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u112 Z788 112),Z5962,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1706,Z7820,Z1706,Z1706⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z285,(R Z4895 u12 12),Z285,Z285⟩,⟨(R u84 Z1010 84),Z6514,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1837,Z2888⟩,⟨⟨(R u65 Z421 65),Z5355,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1208 u20 20),Z6856,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2046,(R u126 Z3303 126)⟩,⟨⟨Z621,Z5667,Z621,Z621⟩,⟨(R u84 Z1440 84),(R Z7159 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2334,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4750 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z6062 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1749,Z2658⟩,⟨⟨(R u7 Z306 7),Z4999,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1058 117),Z6602,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u117 Z1903 117),(R u57 Z2946 57)⟩,⟨⟨Z470,Z5403,Z470,Z470⟩,⟨(R u57 Z1245 57),Z6886,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u112 Z2073 112),Z3359⟩,⟨⟨Z653,Z5705,Z653,Z653⟩,⟨Z1556,(R Z7381 u116 116),Z1556,Z1556⟩,(R u126 Z2393 126),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4816 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z6166,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1765,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z330 71),Z5200,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z6702 u116 116),Z1108,Z1108⟩,Z1963,Z3071⟩,⟨⟨Z491,Z5530,Z491,Z491⟩,⟨Z1328,(R Z6936 u28 28),Z1328,Z1328⟩,Z2136,Z3428⟩,⟨⟨(R Z701 u94 94),Z5763,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u91 Z1591 91),Z7613,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u107 Z2440 107),(R Z4011 u12 12)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4853 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z942 u20 20) u27 27),Z6374,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z1821,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z362 71),Z5272,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z6772,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1995 7),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z575,Z5606,Z575,Z575⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z7085 u28 28),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3517⟩,⟨⟨(R u71 Z736 71),Z5830,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1654 u94 94),(R (R (R Z7764 u28 28) u108 108) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z2509 57),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z795,(R Z5990 u28 28),Z795,Z795⟩,⟨Z1720,(R Z7827 u108 108),Z1720,Z1720⟩,(R (R Z2608 u116 116) u118 118)⟩,⟨⟨Z289,(R Z4902 u12 12),Z289,Z289⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6538 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z1851,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z5361,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),Z6863,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2057,Z3318⟩,⟨⟨Z629,Z5681,Z629,Z629⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7168 u108 108) u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2344 u125 125),Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4778 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z6094 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1753,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z312 7),Z5010,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1070 u69 69),Z6630,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z1919 u69 69),(R u121 Z2953 121)⟩,⟨⟨Z477,Z5409,Z477,Z477⟩,⟨(R u121 Z1271 121),Z6890,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2079,Z3382⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5712,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1578 u27 27),(R Z7470 u108 108),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R (R Z2426 u43 43) u48 48),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4825 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z901 84),(R Z6286 u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1790 u43 43),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨Z334,Z5227,Z334,Z334⟩,⟨(R (R Z1127 u94 94) u118 118),Z6716,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R Z1973 u118 118),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5561,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1339 u94 94),(R Z6972 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3447⟩,⟨⟨Z705,Z5776,Z705,Z705⟩,⟨(R u91 Z1597 91),(R Z7641 u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u112 Z2488 112),(R Z4038 u12 12)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4862 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R Z6394 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1825,Z2858⟩,⟨⟨(R u71 Z366 71),Z5287,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z6799,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u71 Z2010 71),Z3257⟩,⟨⟨Z584,Z5638,Z584,Z584⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z7129 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R (R u107 Z2241 107) u123 123),Z3545⟩,⟨⟨(R u71 Z745 71),Z5837,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z7778 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2538 117) 121),Z4505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26013 ok26013)
