import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s26881 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026915282100977708) (lf 122058944790596) (lf 57349)) (node (lf 12148056197) (lf 8412616101106624823320) (lf 12148056197) (lf 12148056197)) (node (lf 99739700883462732043010058) (lf 123153758814266) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 138002266832970) (lf 2056419) (lf 2056419))) (node (node (lf 106507) (lf 9329164342) (lf 106507) (lf 106507)) (node (lf 846773498580123788) (lf 8043645201829859950636) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206673) (lf 981894678385999944) (lf 15101206673) (lf 15101206673)) (node (lf 3318163) (lf 108860778528776) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 1117004865827602443) (lf 12013756563) (lf 12013756563)) (node (lf 12953526453) (lf 8043645206227906461748) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1026938371241181270) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 855775198732140566) (lf 3506491) (lf 3506491))) (node (node (lf 12684845197) (lf 125353654567012) (lf 12684845197) (lf 12684845197)) (node (lf 55531042021381) (lf 112157300195382) (lf 55531042021381) (lf 55531042021381)) (node (lf 1892455) (lf 16442884116) (lf 1892455) (lf 1892455)) (node (lf 3506553) (lf 909831589474156582) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597575) (lf 98965375107124) (lf 15972810856) (lf 1597575)) (node (lf 15503581351) (lf 8265105198911463276568) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 900825485704495168) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 138001997692998) (lf 8523800679) (lf 8523800679))) (node (node (lf 13758472325) (lf 126450682773515) (lf 13758472325) (lf 13758472325)) (node (lf 16040452267) (lf 8412634126500250615852) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8043744298613848326220) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 7305658327697637818380) (lf 3244303) (lf 3244303))) (node (node (lf 117108257235077) (lf 1008923973335646294) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581245) (lf 918833287144243252) (lf 1581245) (lf 1581245)) (node (lf 105784551419033653416149022) (lf 119855224012890) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342667) (lf 891795196571336726) (lf 3342667) (lf 3342667))) (node (node (lf 6375596059) (lf 136347495776267) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 1026943867054456886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108012517094375590) (lf 1130496975696117792) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 810731504870522904) (lf 909828291207708714) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 9463472261) (lf 98963160465415) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 1035911485635477528) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449747535) (lf 8412724209487914467392) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 81372987424776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 927837190414745734) (lf 1008911878707740736) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 112158642618444) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 909831587729326092) (lf 3178785) (lf 3178785))) (node (node (lf 963853893275631750) (lf 1008926172627337306) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115691389089) (lf 8412724202890844700724) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025113761) (lf 1117018060370149476) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490139) (lf 999903581216423962) (lf 3490139) (lf 3490139))) (node (node (lf 15100813457) (lf 774702705905336344) (lf 15100813457) (lf 15100813457)) (node (lf 118211393167559) (lf 1008911876090232890) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 1130500274633703462) (lf 1957999) (lf 1957999)) (node (lf 981868290979348504) (lf 11812012080) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 1122439) (lf 112159514787894) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 981879282806997036) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8043735289215570313288) (lf 16040845519) (lf 16040845519)) (node (lf 210015244697710) (lf 855777396815904776) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 14026940553) (lf 1035937874518523976) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 94566456573996) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 1035944469642133588) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211569) (lf 93468420816916) (lf 3211569) (lf 3211569))) (node (node (lf 101715631349897) (lf 1035951068658057312) (lf 101715631349897) (lf 101715631349897)) (node (lf 13356277955) (lf 125351036928054) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 1130494775330652172) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 855780697229885476) (lf 3457383) (lf 3457383))) (node (node (lf 8338730055520019054755) (lf 83571339870232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 1026937269984591930) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973613744) (lf 1130534359763107882) (lf 15973613744) (lf 15973613744)) (node (lf 94561892663307) (lf 130854232637544) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 286727) (lf 1035922479140667403) (lf 8781560015069509140550) (lf 286727)) (node (lf 125906229502117) (lf 7896125281440327368728) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 126450951569466) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859763) (lf 138003609010270) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 112159514787898) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9150593976835685220424) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 122054918258696) (lf 3383707) (lf 3383707))) (node (node (lf 46732801122323) (lf 963886877550231636) (lf 46732801122323) (lf 46732801122323)) (node (lf 136901614280857) (lf 7527172400960118521908) (lf 136901614280857) (lf 136901614280857)) (node (lf 1810645) (lf 117656200757334) (lf 1810645) (lf 1810645)) (node (lf 3408193) (lf 891813891356016662) (lf 3408193) (lf 3408193))) (node (node (lf 14832377997) (lf 1117018061242564708) (lf 14832377997) (lf 14832377997)) (node (lf 117111747289283) (lf 1035944469373550646) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365607) (lf 138001461198870) (lf 61029808365607) (lf 61029808365607)) (node (lf 3416479) (lf 108862791794726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 918833289090400308) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 8412697165899917639704) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 918839885556187200) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 1130525565817438282) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 9329000506) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 918828890439909420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 186922681647124) (lf 981896876067078220) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178773) (lf 93467883945996) (lf 3178773) (lf 3178773))) (node (node (lf 14295670933) (lf 1026938369496236043) (lf 14295670933) (lf 14295670933)) (node (lf 12886466734) (lf 954862084163272756) (lf 12886466734) (lf 12886466734)) (node (lf 123160269373654) (lf 9150612004428334268512) (lf 123160269373654) (lf 123160269373654)) (node (lf 3342673) (lf 10067181590) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293663) (lf 136348502573176) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172895966150788) (lf 1035953265466703926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498697) (lf 1130512368859136032) (lf 57731273498697) (lf 57731273498697)) (node (lf 83571943882776) (lf 909831589742592042) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 10000375941) (lf 1116991672695062580) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 810742494819418156) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 1026926276613275712) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 82472499068936) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 105562176995392) (lf 3288473613) (lf 3288473613)) (node (lf 1450129) (lf 8412724198492798189612) (lf 1450129) (lf 1450129)) (node (lf 122609976533143) (lf 8412679184486756958292) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227941) (lf 7453376395475658784780) (lf 3227941) (lf 3227941))) (node (node (lf 18143619768341) (lf 119853881704459) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197695649) (lf 1008905281033994292) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564941984) (lf 136347898544234) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277151) (lf 855777398426517536) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 7527082313574408159256) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 918844280247222330) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291503) (lf 1130517866820010022) (lf 69826438291503) (lf 69826438291503)) (node (lf 1026904284635267083) (lf 1556664) (lf 1026904284635267083) (lf 1026904284635267083)))) (node (node (node (lf 1122313) (lf 117657073008694) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 94565113970732) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 954873080621727816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018049) (lf 96766150443016) (lf 17249018049) (lf 17249018049))) (node (node (lf 7674638256168252833928) (lf 109960491778120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916265447573) (lf 1008905279020384308) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066907) (lf 1117009264277127252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 104463537602580) (lf 3391797) (lf 3391797))) (node (node (lf 828750302635278472) (lf 123154631311456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 13624729795) (lf 1026926274868150326) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1130500272888872972) (lf 1876069) (lf 1876069)) (node (lf 3309935) (lf 12752027684) (lf 3309935) (lf 3309935))) (node (node (lf 55528894341157) (lf 1026904284635545624) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614661) (lf 1026938369496236090) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 16443113520) (lf 974899) (lf 974899)) (node (lf 918828891312324652) (lf 999907981678854214) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 130855172161606) (lf 1106053)) (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 981897982156300426) (lf 8456585274) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007269) (lf 1130514570298343492) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 117656804573242) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8043681230626878980140) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1026930674659786824) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 7305586270103599759372) (lf 3260681) (lf 3260681))) (node (node (lf 10268876947) (lf 1035944469373550603) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 8265042163909842763828) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034767) (lf 9150593986731289870426) (lf 53332690034767) (lf 53332690034767)) (node (lf 3547567) (lf 12751912982) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853200020) (lf 126453166194790) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 125907840344261) (lf 1008923970718318646) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 1130494776270176282) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3441023) (lf 11140923430) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 963869285364187188) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 8412724187497681911832) (lf 12416589989) (lf 12416589989)) (node (lf 990906280989769924) (lf 954868682575216704) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577781975) (lf 1130534362313244752) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187975) (lf 9060728890) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 8486457131592242069548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 8486529206778466173004) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227927) (lf 7305703363693911605260) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 117654858416139) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564846) (lf 8265105214304626065460) (lf 1564846) (lf 1564846)) (node (lf 1843297) (lf 1117015860944126048) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 855775199000576026) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293649) (lf 7084324427007554584600) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630151028807) (lf 126450951569462) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960491) (lf 16845635616) (lf 7449960491) (lf 7449960491)) (node (lf 900803497418096664) (lf 909820590197129258) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 13221666949) (lf 98964502642699) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8043591158634331406380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 105561572851776) (lf 14027448519) (lf 14027448519)) (node (lf 2105589) (lf 855774098280972296) (lf 2105589) (lf 2105589))) (node (node (lf 5435957257) (lf 918844284475113544) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 8486529189186280128556) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 981901275455766612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309863) (lf 111060070252556) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527668744) (lf 119855223881735) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9445602264933595480224) (lf 1026919679543509044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 1130511267736879112) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 108862389141536) (lf 3408225) (lf 3408225))) (node (node (lf 3422871587) (lf 8412526029114077249560) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 1026930672914726970) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 138001461362730) (lf 16040911023) (lf 16040911023)) (node (lf 1116976279800709144) (lf 13289062470) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 9740205143287027277830) (lf 125353386082358) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3288703013) (lf 1026915279751823404) (lf 3288703013) (lf 3288703013)) (node (lf 14027448521) (lf 8486466154184659615816) (lf 14027448521) (lf 14027448521)) (node (lf 3162371) (lf 12349145096) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 963882479503720524) (lf 5570207763) (lf 5570207763)) (node (lf 9002857884217955877012) (lf 98964502659124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 981902374967394390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 122055723565076) (lf 3359031) (lf 3359031))) (node (node (lf 10404368998033136959498) (lf 123154363039840) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235375299) (lf 981894675969933366) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1130517865075179532) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391859) (lf 7305676356389798494246) (lf 3391859) (lf 3391859))) (node (node (lf 11611185315) (lf 7527136356769936703512) (lf 11611185315) (lf 11611185315)) (node (lf 114362699792580) (lf 1026940568519524410) (lf 114362699792580) (lf 114362699792580)) (node (lf 2056437) (lf 138001864130628) (lf 2056437) (lf 2056437)) (node (lf 963864887317676076) (lf 14899724382) (lf 963864887317676076) (lf 963864887317676076))))) (node (node (node (node (lf 1597573) (lf 98965106638900) (lf 13556842570) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8412670144302153367576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 8043681241621995257920) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 1130514570432561222) (lf 8523817079) (lf 8523817079))) (node (node (lf 9887797121270329483274) (lf 119856096297018) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1117002667207360584) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 855774098549407756) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 116557293273172) (lf 117110136283283) (lf 117110136283283)) (node (lf 172627285327898) (lf 7822338320538517733428) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825498701855) (lf 1026940570264436826) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227975) (lf 107762206408726) (lf 3227975) (lf 3227975))) (node (node (lf 2214846491) (lf 126452897923174) (lf 2214846491) (lf 2214846491)) (node (lf 125907571875973) (lf 117656200593462) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 136348770959367) (lf 855780697632538666) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1409392645) (lf 1026919677798285319) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1026904285038542872) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990906280989720716) (lf 9150548936441364922432) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161192) (lf 16846274670) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695883) (lf 954868683179196480) (lf 1695883) (lf 1695883)) (node (lf 1450159) (lf 8043744281021662281772) (lf 1450159) (lf 1450159)) (node (lf 1098999269653250196) (lf 1035940071595622476) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3195163) (lf 909828289194442764) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 117657073336406) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926222913568) (lf 8412697181293080428596) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 9150621013826612281444) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490135) (lf 104465953931290) (lf 3490135) (lf 3490135))) (node (node (lf 10805780625) (lf 7895981166252251250712) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768226848774) (lf 8456585270) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 876589) (lf 1103478676735262756) (lf 876589) (lf 876589)) (node (lf 963853892201398296) (lf 891817191635730480) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 73735) (lf 105557411676171) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 9150395803058917769260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 918844282260521032) (lf 14966972619) (lf 14966972619)) (node (lf 2007229) (lf 7305658325498614562824) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 1008916276754251848) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 1035922479409578028) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905947) (lf 8486529211176512684116) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 828750302298767380) (lf 3244331) (lf 3244331))) (node (node (lf 101715631349911) (lf 1026943867054456839) (lf 101715631349911) (lf 101715631349911)) (node (lf 4765294659) (lf 98964503085108) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 1130525561388253192) (lf 6913024067) (lf 6913024067)) (node (lf 3539297) (lf 855775199671664676) (lf 3539297) (lf 3539297))) (node (node (lf 15235063971) (lf 810731504266543128) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 1026932871938015290) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040730801) (lf 1130517867088445482) (lf 16040730801) (lf 16040730801)) (node (lf 810742494416699403) (lf 13960151120) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 13490069641) (lf 9329000502) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 7379562415175108132908) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 8265123239698251857992) (lf 14027432081) (lf 14027432081)) (node (lf 3227907) (lf 999903580008464392) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 1035940073541779532) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362289702) (lf 1026919677798334516) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15101305051) (lf 1008923972731666518) (lf 15101305051) (lf 15101305051)) (node (lf 3522871) (lf 828750302432985110) (lf 3522871) (lf 3522871))) (node (node (lf 10805797005) (lf 1035953267681312868) (lf 10805797005) (lf 10805797005)) (node (lf 55530505183301) (lf 109959619084342) (lf 55530505183301) (lf 55530505183301)) (node (lf 134155788370116) (lf 1103478675661520916) (lf 134155788370116) (lf 134155788370116)) (node (lf 3375481) (lf 12349390886) (lf 3375481) (lf 3375481))) (node (node (lf 125905692565667) (lf 7527172385566955733016) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362699792520) (lf 1026943867054456890) (lf 114362699792520) (lf 114362699792520)) (node (lf 2056439) (lf 138003608961118) (lf 2056439) (lf 2056439)) (node (lf 1008900883591462956) (lf 7453376426261984362564) (lf 1008900883591462956) (lf 1008900883591462956)))))) (node (node (node (node (node (lf 155653) (lf 1026915282369413164) (lf 13154189380) (lf 155653)) (node (lf 15369412773) (lf 900803495471939608) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385855918090) (lf 125351439925306) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 138002669486160) (lf 2056403) (lf 2056403))) (node (node (lf 221195) (lf 105557411708939) (lf 221195) (lf 221195)) (node (lf 846771849111306380) (lf 8265006130714777223212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8265082710607389065360) (lf 8412724213885960978504) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3449251) (lf 8781541966586139164680) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 1117004867103031372) (lf 14161240211) (lf 14161240211)) (node (lf 106115288703129) (lf 8412580087702768582708) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 1035945569153761366) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 91269531746326) (lf 3522875) (lf 3522875))) (node (node (lf 14832328845) (lf 1117018059967332359) (lf 14832328845) (lf 14832328845)) (node (lf 97926681079912863791333380) (lf 981901273039798326) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029942616135) (lf 134700107366420) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539321) (lf 12752044070) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1204363) (lf 864790088797028363) (lf 1071978764487688286) (lf 1204363)) (node (lf 1035923583015338118) (lf 8412679151501408124952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 900825487046672448) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523800663) (lf 1130534361642156102) (lf 8523800663) (lf 8523800663))) (node (node (lf 13758734477) (lf 126453166161978) (lf 13758734477) (lf 13758734477)) (node (lf 12819226791) (lf 8486421102795223040044) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8265105227498765598796) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 855777397084340236) (lf 3260687) (lf 3260687))) (node (node (lf 117110136316053) (lf 1008923970718318603) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685058221) (lf 9150503893848021368884) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664121374) (lf 1117012562812010586) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457357) (lf 111060741341206) (lf 3457357) (lf 3457357))) (node (node (lf 6375596055) (lf 136348770959466) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 1035951066443415606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720617126) (lf 1130500274231050272) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 810731499300257803) (lf 12349423658) (lf 810731499300257803) (lf 810731499300257803)))) (node (node (node (lf 10000343173) (lf 98965107064884) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 1116976278525526040) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 8486511185782886891584) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284664) (lf 828744803935240200) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 1035933476740448320) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 8412697176895033917484) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672326) (lf 1117004866230616140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244321) (lf 104463000731660) (lf 3244321) (lf 3244321))) (node (node (lf 117657945956486) (lf 1035947767908483083) (lf 117657945956486) (lf 117657945956486)) (node (lf 106115691323553) (lf 8486511179185817124916) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890896033) (lf 1117019159479009382) (lf 123709890896033) (lf 123709890896033)) (node (lf 3539291) (lf 1071961175254482970) (lf 3539291) (lf 3539291))) (node (node (lf 15101075617) (lf 9150359763266782461976) (lf 15101075617) (lf 15101075617)) (node (lf 127008023060679) (lf 1026926274868150330) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826438324327) (lf 138001058676774) (lf 69826438324327) (lf 69826438324327)) (node (lf 1008889888475185176) (lf 108864403341382) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1237127) (lf 116557292929078) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1008900880973873196) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 8265096218100487585864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 210015244697694) (lf 7305676339897124077576) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 11879587985) (lf 1035937872303685643) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 1116987274044571692) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224209946) (lf 1035944470984310868) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244337) (lf 12349243412) (lf 3244337) (lf 3244337))) (node (node (lf 720660063086346376) (lf 1035951066443415563) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 7114014774) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1103475376589717516) (lf 15369789603) (lf 15369789603)) (node (lf 3178857) (lf 96768029491236) (lf 3178857) (lf 3178857))) (node (node (lf 1351717) (lf 900803493190123544) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 1117009263874179130) (lf 57729259970569) (lf 57729259970569)) (node (lf 140753461969072) (lf 138001461411888) (lf 140753461969072) (lf 140753461969072)) (node (lf 94567328596012) (lf 13154893892) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 286731) (lf 1035922481624170540) (lf 114362497499206) (lf 286731)) (node (lf 125905692565637) (lf 8043699234030272217112) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 1117019159478976570) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1728691) (lf 16845881448) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 116557292929082) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 1008916276150272072) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 9127657480) (lf 3178761) (lf 3178761))) (node (node (lf 46732801155093) (lf 963886874261880843) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526425) (lf 7822320306140008218676) (lf 12953526425) (lf 12953526425)) (node (lf 1810637) (lf 1117010363788755030) (lf 1810637) (lf 1810637)) (node (lf 3440961) (lf 12349259798) (lf 3440961) (lf 3440961))) (node (node (lf 14832279693) (lf 125353386295396) (lf 14832279693) (lf 14832279693)) (node (lf 125907840311491) (lf 116555346772022) (lf 125907840311491) (lf 125907840311491)) (node (lf 56631493189671) (lf 1103490770423824406) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359103) (lf 8191246172719034187814) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597587) (lf 918833285130780683) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 8486484142194890063896) (lf 12416589991) (lf 12416589991)) (node (lf 121510062301381) (lf 8412670166292385923136) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 138002266128458) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 136348502523962) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 7896161321232462676012) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 9150566957436944203852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195157) (lf 8191120057635816423436) (lf 3195157) (lf 3195157))) (node (node (lf 7822230218758660702340) (lf 1035945571099918422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1573055) (lf 9150539922645040398388) (lf 1573055) (lf 1573055)) (node (lf 123160269373646) (lf 1026943868799320160) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375445) (lf 130851950936086) (lf 3375445) (lf 3375445))) (node (node (lf 35736342700049) (lf 136347898544139) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172896167501956) (lf 125351439925302) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 1130514567882424352) (lf 66527500755017) (lf 66527500755017)) (node (lf 83566776221707) (lf 936853187506864170) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 11074117765) (lf 1116991671687872523) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488291) (lf 7084360466799689891884) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731143) (lf 1035933474525855808) (lf 7449731143) (lf 7449731143)) (node (lf 2105595) (lf 855768600722751496) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 105561572507659) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 8486511174787770613804) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951430) (lf 963886876946251860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162407) (lf 108861046964236) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 119856096428122) (lf 13745439023113) (lf 13745439023113)) (node (lf 7121298999747529801888) (lf 8486529193584326639668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746397716005126304) (lf 1130500272620437512) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3318163) (lf 96767761055776) (lf 3318163) (lf 3318163))) (node (node (lf 2885984291) (lf 7822230218754297856024) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 963880277192015930) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13503516619794991923246) (lf 16443031590) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 1035911486239457304) (lf 122058542874718) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 9739988966106397196292) (lf 119855827861558) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3020251173) (lf 94566456148012) (lf 3020251173) (lf 3020251173)) (node (lf 12396576851988690042896) (lf 8043744296414825070664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105569) (lf 104465953783816) (lf 2105569) (lf 2105569))) (node (node (lf 1204243) (lf 1117002667811340360) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1026919677798301748) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 8265123247394833252438) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 108861583835156) (lf 3424565) (lf 3424565))) (node (node (lf 828750302635262088) (lf 1117015861950873696) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14161600707) (lf 1035933474257109046) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 138001461116940) (lf 6778806309) (lf 6778806309)) (node (lf 3342703) (lf 104464611344420) (lf 3342703) (lf 3342703))) (node (node (lf 55528894275589) (lf 83569997725720) (lf 55528894275589) (lf 55528894275589)) (node (lf 110514274869385) (lf 117654858416186) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 16845766704) (lf 679987) (lf 679987)) (node (lf 954857688062918700) (lf 13557547082) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 999907975907491910) (lf 1138821)) (node (lf 30239724199971) (lf 918817895323631640) (lf 30239724199971) (lf 30239724199971)) (node (lf 981896882577490058) (lf 136347898544186) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007253) (lf 16443277380) (lf 2007253) (lf 2007253))) (node (node (lf 9887652990688889487364) (lf 117653516009483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 8412616112101741101100) (lf 7449468967) (lf 7449468967)) (node (lf 6107586627) (lf 1035937872572366920) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 6125012663782550487052) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235091) (lf 116557293109332) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116998273120764056) (lf 8412616116499787612212) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 69825498701915) (lf 1008926171754922074) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178821) (lf 999903580947988502) (lf 3178821) (lf 3178821))) (node (node (lf 990895282853200012) (lf 1117019160485757030) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 112713432342661) (lf 1026938369496236086) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214755541699262988326) (lf 1130496975293464602) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506559) (lf 130853024677926) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409359877) (lf 963869285632622644) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 8486511163792654336024) (lf 11879620745) (lf 11879620745)) (node (lf 936861435992506508) (lf 8043744292016778559552) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136356019618006) (lf 16846143582) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1433745) (lf 8456192011) (lf 1433745) (lf 1433745)) (node (lf 1369121227842879504) (lf 954857686116761644) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098999269653364884) (lf 1026932872340865100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3277079) (lf 96766418878476) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 117657073172566) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 8412679166894570913844) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 123153758896224) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539285) (lf 7305658335394219212826) (lf 3539285) (lf 3539285))) (node (node (lf 10625612834976808763408) (lf 7379472332187444281368) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56630687899719) (lf 1117019159478976566) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 1130534359092019232) (lf 61030076604459) (lf 61030076604459)) (node (lf 918817895927611416) (lf 11409358890) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 13221798021) (lf 98965375664180) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8264952087519248678956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1116998269160849472) (lf 14966989007) (lf 14966989007)) (node (lf 2105565) (lf 90169080578056) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 954873081225707592) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 1026915280154820652) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 8412724220483030745172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326247) (lf 9396092940) (lf 3326247) (lf 3326247))) (node (node (lf 88520954929301) (lf 119855828156506) (lf 88520954929301) (lf 88520954929301)) (node (lf 9445602264933327044768) (lf 1035926877456089140) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 1130512367248523272) (lf 7181475939) (lf 7181475939)) (node (lf 3440993) (lf 111061412429856) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 8486313005409049673752) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 109958276907066) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 1130511270018580522) (lf 131407076245678) (lf 131407076245678)) (node (lf 83571944439832) (lf 108864000032838) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 10268778629) (lf 125351036895243) (lf 10268778629) (lf 10268778629)) (node (lf 3288702989) (lf 1035922479140782124) (lf 3288702989) (lf 3288702989)) (node (lf 15101206735) (lf 963880278534307912) (lf 15101206735) (lf 15101206735)) (node (lf 3187075) (lf 891817188951375880) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 981896874993221643) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 864790088797077556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029609626) (lf 8412724221582542372950) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408183) (lf 9932963860) (lf 3408183) (lf 3408183))) (node (node (lf 14698111123) (lf 123153758814219) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 1008916274136809526) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 16442818572) (lf 6778560549) (lf 6778560549)) (node (lf 3424627) (lf 8781415882289246978086) (lf 3424627) (lf 3424627))) (node (node (lf 12148056227) (lf 8043645190834743672856) (lf 12148056227) (lf 12148056227)) (node (lf 936859236700815496) (lf 119853881704506) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007267) (lf 138001998348358) (lf 2007267) (lf 2007267)) (node (lf 963864884028997643) (lf 1556584) (lf 963864884028997643) (lf 963864884028997643))))) (node (node (node (node (lf 1138823) (lf 98959670804491) (lf 1071967769371410506) (lf 1138823)) (node (lf 10847144907794593103878) (lf 8486457120597125791768) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 8265042170506912530496) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 1130517868967493702) (lf 8121147495) (lf 8121147495))) (node (node (lf 11611021453) (lf 123154362794042) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 7896125292435443646508) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 90169349013516) (lf 3244301) (lf 3244301))) (node (node (lf 10268876933) (lf 116556688949259) (lf 10268876933) (lf 10268876933)) (node (lf 1414162721943142426) (lf 8043699249423435006004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 1035947768177016922) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293511) (lf 7453376400973216923670) (lf 3293511) (lf 3293511))) (node (node (lf 2214846487) (lf 126452293746699) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1008926169741606966) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 1130517866014703642) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 774702701744422923) (lf 96768432144426) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 2483134469) (lf 1026919680147488820) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 9150611964845915668504) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 8265123235300205346880) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 855760904141242376) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 963875882433953856) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 8265105209906579554348) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 3244315) (lf 12349177868) (lf 3244315) (lf 3244315))) (node (node (lf 84023517438318590189256710) (lf 1008926169741606919) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926222913568) (lf 981883681927544884) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556703776) (lf 1035953267077333092) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391835) (lf 12349292570) (lf 3391835) (lf 3391835))) (node (node (lf 12953329817) (lf 8043555118842196099096) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821735768159698950) (lf 136347898544182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827469) (lf 138001461313572) (lf 827469) (lf 827469)) (node (lf 963853892469833752) (lf 12752126000) (lf 963853892469833752) (lf 963853892469833752)))) (node (node (node (lf 188423) (lf 105562444922934) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 810742499382820908) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714443) (lf 9150503904843137646664) (lf 16040714443) (lf 16040714443)) (node (lf 1810621) (lf 7453232278088559411208) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 1026930672914726919) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9150620983040286703660) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1026937270387376212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 87970862596116) (lf 3260715) (lf 3260715))) (node (node (lf 88520954912905) (lf 1026943869403299936) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033746499) (lf 1116991672091082804) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 1130491476795719692) (lf 7181459523) (lf 7181459523)) (node (lf 3391845) (lf 855777398694952996) (lf 3391845) (lf 3391845))) (node (node (lf 11476983971) (lf 1026904284635512856) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1035940071326974010) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248690353) (lf 16443064362) (lf 17248690353) (lf 17248690353)) (node (lf 810742500255236140) (lf 14899675230) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 13490135177) (lf 136348502523958) (lf 13490135177) (lf 13490135177)) (node (lf 103915460059301) (lf 7527136367765052981292) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101206729) (lf 8412697192288196706376) (lf 15101206729) (lf 15101206729)) (node (lf 3252619) (lf 1071961174046523400) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 1035940071326973963) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362289686) (lf 98963160514612) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853205) (lf 8486529212276024311894) (lf 14832853205) (lf 14832853205)) (node (lf 3359035) (lf 855771900197208086) (lf 3359035) (lf 3359035))) (node (node (lf 12684894363) (lf 1035953265466703883) (lf 12684894363) (lf 12684894363)) (node (lf 55531042054213) (lf 1008918473160097846) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788370084) (lf 138001461182484) (lf 134155788370084) (lf 134155788370084)) (node (lf 3408249) (lf 101166210678822) (lf 3408249) (lf 3408249))) (node (node (lf 12148121765) (lf 7896107267041817853976) (lf 12148121765) (lf 12148121765)) (node (lf 114362699776136) (lf 1035951066443415610) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023651) (lf 16845832296) (lf 2023651) (lf 2023651)) (node (lf 1008900880973791243) (lf 108864805060676) (lf 1008900880973791243) (lf 1008900880973791243)))))) (node (node (node (node (node (lf 286725) (lf 1035922479140667399) (lf 111063962566726) (lf 286725)) (node (lf 15369281669) (lf 900803496814116888) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 1117018059967332410) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056371) (lf 2007230) (lf 2056371) (lf 2056371))) (node (node (lf 352267) (lf 105562444922938) (lf 352267) (lf 352267)) (node (lf 846773498580074636) (lf 8412580083304722071596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 8486511190180933402696) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 111059801817096) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 112159246762060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 8486367063997741006900) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 1035945570495938646) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 93468555034646) (lf 3350935) (lf 3350935))) (node (node (lf 12684894357) (lf 1117018060974129252) (lf 12684894357) (lf 12684894357)) (node (lf 117111478853827) (lf 1008922871206674486) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 137998642249748) (lf 61029942616103) (lf 61029942616103)) (node (lf 3187075) (lf 999903582021730342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 864790093830291508) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 963853891597418520) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082885) (lf 8412634137495366893632) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 1130517869235929162) (lf 8523800631) (lf 8523800631))) (node (node (lf 7527046280383705464964) (lf 7114014727) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 918828889097732140) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 8486466156383682871372) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 7305676342096147333132) (lf 3293455) (lf 3293455))) (node (node (lf 12147925125) (lf 1026938369496236039) (lf 12147925125) (lf 12147925125)) (node (lf 1548469) (lf 8265096207105371308084) (lf 1548469) (lf 1548469)) (node (lf 123710025195735) (lf 8486529217773582450784) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178833) (lf 114359276273686) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 8456585227) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 123152416636982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 138001058627616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 810731505138958360) (lf 101166479114282) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 11074084997) (lf 98963160465419) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1116976278928293912) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1026926275271098432) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 855766401699463176) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1140957193) (lf 1116998269764829248) (lf 1140957193) (lf 1140957193)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672278) (lf 8043744303011894837332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277089) (lf 1071961174314958860) (lf 3277089) (lf 3277089))) (node (node (lf 117657878806662) (lf 1035947770391609434) (lf 117657878806662) (lf 117657878806662)) (node (lf 106115557171361) (lf 1008905279691817012) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 126452293779558) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162463) (lf 108861986488346) (lf 3162463) (lf 3162463))) (node (node (lf 123708011454617) (lf 774702707247513624) (lf 123708011454617) (lf 123708011454617)) (node (lf 127008023044291) (lf 1035933474257109050) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324271) (lf 138001461329958) (lf 69826438324271) (lf 69826438324271)) (node (lf 1026904284635267079) (lf 111063426596938) (lf 1026904284635267079) (lf 1026904284635267079)))) (node (node (node (lf 1368199) (lf 116553870131211) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1026915279751790636) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8412670170690432434248) (lf 1712209) (lf 1712209)) (node (lf 2105593) (lf 93467615510536) (lf 2105593) (lf 2105593))) (node (node (lf 14027071633) (lf 109958276907015) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 864790088797044788) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558295504352788506) (lf 1117009263874359380) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309873) (lf 891817189756682260) (lf 3309873) (lf 3309873))) (node (node (lf 828750302635278484) (lf 123154362876000) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161584323) (lf 981890277923356726) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130496974353940492) (lf 15504007363) (lf 15504007363)) (node (lf 3342697) (lf 792723701350400036) (lf 3342697) (lf 3342697))) (node (node (lf 29140078338083) (lf 918817891968040984) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874249) (lf 116556688949306) (lf 57729796874249) (lf 57729796874249)) (node (lf 17181573296) (lf 1130514568956166192) (lf 17181573296) (lf 17181573296)) (node (lf 900814492534374444) (lf 107764891058244) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 548899) (lf 94567060553772) (lf 122059079008326) (lf 548899)) (node (lf 125906229436549) (lf 8412634115505134338072) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 126452293746746) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224480056518695862450) (lf 138004682752110) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1400971) (lf 116553870163979) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 7527172396562072010796) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1026930673317609544) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 130851011411976) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122309) (lf 1008922873824018516) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711688377) (lf 7896107282434980642868) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 8412724223781565628506) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 101165136936982) (lf 3506497) (lf 3506497))) (node (node (lf 846764701211852940) (lf 125352782102539) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 125908377182403) (lf 116556688949302) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 1130517865746268182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3383707) (lf 909818391173873702) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 918833289358835764) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 981868288764755992) (lf 11879637129) (lf 11879637129)) (node (lf 114912724033677) (lf 954868681233039424) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 1130534361910591562) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 136347495383051) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 8265096202707324796972) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681532436) (lf 981896877409255500) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162391) (lf 765688909446594572) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 1035945568885194763) (lf 1237015) (lf 1237015)) (node (lf 12886466734) (lf 954862085505450036) (lf 12886466734) (lf 12886466734)) (node (lf 123160269340878) (lf 9150621011627589025888) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391829) (lf 6272613645666841002010) (lf 3391829) (lf 3391829))) (node (node (lf 53328528744465) (lf 136348771008632) (lf 53328528744465) (lf 53328528744465)) (node (lf 1630279) (lf 1117018059967332406) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 1130517866417356832) (lf 66527500738633) (lf 66527500738633)) (node (lf 83572212318232) (lf 104465013997610) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 7527082324569524437036) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1035933475868033088) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 828750301493461000) (lf 2056413) (lf 2056413))) (node (node (lf 2214731785) (lf 105562445430848) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1008900881645305900) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 8265123246295321624660) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227943) (lf 891789699013197836) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768329) (lf 1117012562409111563) (lf 18143619768329) (lf 18143619768329)) (node (lf 9445602264933595545776) (lf 1026919678201331764) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430625952) (lf 138001058430984) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342687) (lf 936853186835775520) (lf 3342687) (lf 3342687))) (node (node (lf 3422855203) (lf 7896017195049270280216) (lf 3422855203) (lf 3422855203)) (node (lf 8486466157489772093574) (lf 981894675969933370) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13503584176538181550126) (lf 16845684774) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 83572212711448) (lf 12752191592) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 79791760533807327459983364) (lf 119856096297014) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3020251149) (lf 918828887084318764) (lf 3020251149) (lf 3020251149)) (node (lf 12396644407632502259728) (lf 8265105225299742343240) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105537) (lf 891813890416492552) (lf 2105537) (lf 2105537))) (node (node (lf 1543675923) (lf 1117002668079775816) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1035926877187260468) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 120410684874907) (lf 8412697199984778100822) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 111060607123476) (lf 3506485) (lf 3506485))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 105560230330422) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 1130512367516958732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3482023) (lf 108862657576996) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418740527108) (lf 1116976278525132824) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 114912455614601) (lf 117656200593466) (lf 114912455614601) (lf 114912455614601)) (node (lf 1666396739890462770) (lf 138000521297968) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 954857688331354156) (lf 13960200272) (lf 954857688331354156) (lf 954857688331354156))))) (node (node (node (node (lf 1204357) (lf 94566456066059) (lf 8781650087062056714310) (lf 1204357)) (node (lf 56628540137507) (lf 8043735262827291246616) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 7822320312737077985344) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007221) (lf 16845930564) (lf 2007221) (lf 2007221))) (node (node (lf 9887797105876965343236) (lf 117657073008698) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702699) (lf 900814490588217388) (lf 11879702699) (lf 11879702699)) (node (lf 14430150867) (lf 1117002666804592712) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 12147925139) (lf 1117009264881107028) (lf 12147925139) (lf 12147925139)) (node (lf 172627285393450) (lf 900818888634728500) (lf 172627285393450) (lf 172627285393450)) (node (lf 69825498701911) (lf 1026940568922259546) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 104463671820310) (lf 3162439) (lf 3162439))) (node (node (lf 990895282450497676) (lf 1117019159478976523) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125908377215173) (lf 117654858416182) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 138001461231642) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539327) (lf 999890383721447462) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483101701) (lf 981883684142137396) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 1008889887871205400) (lf 12416491657) (lf 12416491657)) (node (lf 990906280989769868) (lf 8412679173491640680512) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2039929) (lf 2007144) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 9329164346) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 9150539918246993887276) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 9150611993433217990732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326231) (lf 792710507210866700) (lf 3326231) (lf 3326231))) (node (node (lf 47832446984211) (lf 1117010364392734806) (lf 47832446984211) (lf 47832446984211)) (node (lf 21475369008) (lf 963869283418030132) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818512) (lf 1117015861346893920) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359063) (lf 7674611231267590848538) (lf 3359063) (lf 3359063))) (node (node (lf 10625756950164884619280) (lf 7527046284777389129752) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98530627489893313900199942) (lf 126452293746742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 1103475378200330276) (lf 876645) (lf 876645)) (node (lf 954846692946640920) (lf 12349472816) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 7231862348606289805445) (lf 3892756491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 8412526040109193527340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 7896125307828606435400) (lf 16040730831) (lf 16040730831)) (node (lf 2105533) (lf 6272640657369000624136) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 963880280480464968) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 9150611975841031946284) (lf 3691405347) (lf 3691405347)) (node (lf 9076798001593970114710) (lf 1008922871877861460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162411) (lf 828744804740546580) (lf 3162411) (lf 3162411))) (node (node (lf 84122774184073) (lf 119855223881739) (lf 84122774184073) (lf 84122774184073)) (node (lf 9445602263833815416992) (lf 1035926878798266420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806307) (lf 16442785800) (lf 6778806307) (lf 6778806307)) (node (lf 3490145) (lf 122056528871456) (lf 3490145) (lf 3490145))) (node (node (lf 11476967587) (lf 810731502924365848) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 109959619084346) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248936145) (lf 1130512369530224682) (lf 17248936145) (lf 17248936145)) (node (lf 83571339624459) (lf 1071965575314260038) (lf 83571339624459) (lf 83571339624459)))) (node (node (node (lf 13490004101) (lf 126452897726518) (lf 13490004101) (lf 13490004101)) (node (lf 3020201997) (lf 94565114003500) (lf 3020201997) (lf 3020201997)) (node (lf 14027432137) (lf 9150548940839411433544) (lf 14027432137) (lf 14027432137)) (node (lf 3195139) (lf 909831587460890632) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 1008918475777507404) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 900818886352912436) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224362949183415074970) (lf 1008923971389489238) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424567) (lf 130851816718356) (lf 3424567) (lf 3424567))) (node (node (lf 119857170497674) (lf 123154631475296) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042021443) (lf 1026930672914726966) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134550210374361710628) (lf 16845471756) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506547) (lf 104465954029606) (lf 3506547) (lf 3506547))) (node (node (lf 15369281699) (lf 8412580072309605793816) (lf 15369281699) (lf 15369281699)) (node (lf 936859236700815496) (lf 1117012562409111610) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007251) (lf 138002669437008) (lf 2007251) (lf 2007251)) (node (lf 963864887586111532) (lf 15973466222) (lf 963864887586111532) (lf 963864887586111532))))) (node (node (node (node (lf 1204359) (lf 98965375074356) (lf 13959495760) (lf 1204359)) (node (lf 11745419427) (lf 954846692342661144) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 8412616123096857378880) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 16443293766) (lf 8121147479) (lf 8121147479))) (node (node (lf 13758505101) (lf 123154631229498) (lf 13758505101) (lf 13758505101)) (node (lf 11745452199) (lf 8043699245025388494892) (lf 11745452199) (lf 11745452199)) (node (lf 14698602707) (lf 954875278302806092) (lf 14698602707) (lf 14698602707)) (node (lf 3162383) (lf 738667311682322444) (lf 3162383) (lf 3162383))) (node (node (lf 12147957909) (lf 116557561708628) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 8265060178308352278580) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418639) (lf 1035947769519194202) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457353) (lf 108861718052886) (lf 3457353) (lf 3457353))) (node (node (lf 6375612447) (lf 126453166358630) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 1026940568519524406) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846502) (lf 1130534358689366042) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 774702708119928856) (lf 792726999885283370) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 1026904286380720152) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 8486484164185122619456) (lf 5436465227) (lf 5436465227)) (node (lf 25233924200) (lf 76974940848136) (lf 25233924200) (lf 25233924200))) (node (node (lf 1695879) (lf 963875882702389312) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8412679162496524402732) (lf 12953460909) (lf 12953460909)) (node (lf 52232641470487) (lf 1035940072937799756) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 101164465848332) (lf 3277083) (lf 3277083))) (node (node (lf 118207768879251) (lf 1008926172358901850) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691421881) (lf 9150566944242804670516) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025212113) (lf 1117018059967381604) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440987) (lf 891817190159335450) (lf 3440987) (lf 3440987))) (node (node (lf 15100813465) (lf 8412490000317058220056) (lf 15100813465) (lf 15100813465)) (node (lf 118210990497987) (lf 900825483422728250) (lf 118210990497987) (lf 118210990497987)) (node (lf 827437) (lf 16443015204) (lf 827437) (lf 827437)) (node (lf 981868287690473479) (lf 108863462883376) (lf 981868287690473479) (lf 981868287690473479)))) (node (node (node (lf 319495) (lf 109960223064118) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 900814488306368556) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972615) (lf 918844283602698312) (lf 14966972615) (lf 14966972615)) (node (lf 1153058959936684220) (lf 91268592222216) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14026940557) (lf 1026930675263766600) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1035922480751755308) (lf 12148170899) (lf 12148170899)) (node (lf 50033349713947) (lf 9150611997831264501844) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 90169885884436) (lf 3309867) (lf 3309867))) (node (node (lf 101715631349909) (lf 1026943867054456843) (lf 101715631349909) (lf 101715631349909)) (node (lf 5570617411) (lf 105557411708982) (lf 5570617411) (lf 5570617411)) (node (lf 7181459491) (lf 1103472078054785036) (lf 7181459491) (lf 7181459491)) (node (lf 3408231) (lf 93469494558756) (lf 3408231) (lf 3408231))) (node (node (lf 12013887651) (lf 1035911484024471576) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 112157300195386) (lf 57729259986953) (lf 57729259986953)) (node (lf 17181819088) (lf 16845717546) (lf 17181819088) (lf 17181819088)) (node (lf 94561624227851) (lf 1507432) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 7379382255801213173892) (lf 136348770959414) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846773498580123812) (lf 7822284272944942678060) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085524113) (lf 981894677043822664) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260675) (lf 107761266884616) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 112159515033676) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 98964502691892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853197) (lf 1026938369899003990) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 87970996813846) (lf 3391803) (lf 3391803))) (node (node (lf 10403094669) (lf 1035953267949748324) (lf 10403094669) (lf 10403094669)) (node (lf 55531042086981) (lf 1026932871938015286) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099004218327990436) (lf 1103489670777962516) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424633) (lf 1071957877524906022) (lf 3424633) (lf 3424633))) (node (node (lf 11611185285) (lf 8043681219631762702360) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 123152416636986) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 138001864179780) (lf 2023635) (lf 2023635)) (node (lf 1008900883859898412) (lf 8781541999571487998020) (lf 1008900883859898412) (lf 1008900883859898412)))))) (node (node (node (node (node (lf 548869) (lf 1035922481355735084) (lf 909835983359918150) (lf 548869)) (node (lf 99517413499013) (lf 7822338305145354944536) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 125352782102586) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 2056382) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 109955995090955) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1008916274808094792) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 114358336749576) (lf 3547567) (lf 3547567))) (node (node (lf 1220629) (lf 112158642372619) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 864790091615698996) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 1117010363385987158) (lf 14832804045) (lf 14832804045)) (node (lf 3375425) (lf 104465953898518) (lf 3375425) (lf 3375425))) (node (node (lf 12684894349) (lf 1117018059967332363) (lf 12684894349) (lf 12684894349)) (node (lf 125907571876035) (lf 1026937269984591926) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 1130496975025029142) (lf 57731273252903) (lf 57731273252903)) (node (lf 3219847) (lf 7453376409769309945894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 900818890580885556) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 8265123213309972791320) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082829) (lf 918839884214009920) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798679) (lf 16845979722) (lf 7986798679) (lf 7986798679))) (node (node (lf 139271) (lf 7114014731) (lf 139271) (lf 139271)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647172) (lf 8412697194487219961932) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326223) (lf 7453250294686092181516) (lf 3326223) (lf 3326223))) (node (node (lf 14295408773) (lf 1026938371845161046) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 8412670159695316156468) (lf 1548461) (lf 1548461)) (node (lf 122610245099727) (lf 1026943867457142880) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244369) (lf 122055857782806) (lf 3244369) (lf 3244369))) (node (node (lf 35736342749209) (lf 9329164394) (lf 35736342749209) (lf 35736342749209)) (node (lf 8412670170696942895236) (lf 123153758814262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 138001461280800) (lf 66527500755045) (lf 66527500755045)) (node (lf 83572212285464) (lf 891817191233077290) (lf 83572212285464) (lf 83572212285464)))) (node (node (node (lf 13221568645) (lf 98965375500340) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 810742494550982700) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 9150611986836148224064) (lf 7449731147) (lf 7449731147)) (node (lf 140754200461496) (lf 7305586267904576503816) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 2214731789) (lf 1116998270033264704) (lf 2214731789) (lf 2214731789)) (node (lf 1581233) (lf 981879285223211052) (lf 1581233) (lf 1581233)) (node (lf 12618104419007622332438) (lf 8265105231896812109908) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195173) (lf 7305793435686459179020) (lf 3195173) (lf 3195173))) (node (node (lf 1253401) (lf 119855827992666) (lf 1253401) (lf 1253401)) (node (lf 106115288670369) (lf 9150593965840568942644) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564942032) (lf 1117019159881777254) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211615) (lf 91270202834976) (lf 3211615) (lf 3211615))) (node (node (lf 1008911880453030032) (lf 7379508360984463310872) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7896134315035445444742) (lf 105560230330426) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826438291535) (lf 1130514568285077542) (lf 69826438291535) (lf 69826438291535)) (node (lf 1026904286984699928) (lf 114361961480272) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1630343) (lf 117656804573238) (lf 1630343) (lf 1630343)) (node (lf 3288703019) (lf 1035922479140749356) (lf 3288703019) (lf 3288703019)) (node (lf 53331750395977) (lf 9150539933640156676168) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018081) (lf 855780695350837256) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 109960223342664) (lf 14027202705) (lf 14027202705)) (node (lf 169328347742228) (lf 954862082686631988) (lf 169328347742228) (lf 169328347742228)) (node (lf 12765570287405265141786) (lf 116556689129556) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375413) (lf 12751896596) (lf 3375413) (lf 3375413))) (node (node (lf 828746454143238280) (lf 123152416636939) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235326147) (lf 1008911876090232886) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1103478675124649996) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 101166076461092) (lf 3285391) (lf 3285391))) (node (node (lf 55528894275619) (lf 1008889885857628184) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101424440460528091144) (lf 1008923970718318650) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 974931) (lf 1130517867491098672) (lf 974931) (lf 974931)) (node (lf 918828891043889196) (lf 13289111622) (lf 918828891043889196) (lf 918828891043889196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328989228) (lf 13288407110) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 8486421091800106762264) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927853687049044106) (lf 136347495776314) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040053) (lf 1130512371275055172) (lf 2040053) (lf 2040053))) (node (node (lf 1663115) (lf 116557561364538) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7896107278036934131756) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 9150611991234194735176) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 81373255860236) (lf 3227913) (lf 3227913))) (node (node (lf 10182836929063844724740) (lf 1035944471588290644) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136902151184537) (lf 8043681235024925491252) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690034775) (lf 1008926170412744794) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522881) (lf 891817189890899990) (lf 3522881) (lf 3522881))) (node (node (lf 990879889287708812) (lf 126450951569419) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 117111747322053) (lf 981902372551442486) (lf 117111747322053) (lf 117111747322053)) (node (lf 65427854647335) (lf 16845553686) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408255) (lf 8781559997477323096102) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 954862086109429812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 981868290106933272) (lf 12416508041) (lf 12416508041)) (node (lf 121510062301325) (lf 9150539929242110165056) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130775) (lf 1130525566220091472) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187979) (lf 136348770959418) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 8412670155297269645356) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 1008918473831350348) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211543) (lf 855780695619272716) (lf 3211543) (lf 3211543))) (node (node (lf 30238247673875) (lf 1035945571368353878) (lf 30238247673875) (lf 30238247673875)) (node (lf 12886466734) (lf 8043744285419708792884) (lf 12886466734) (lf 12886466734)) (node (lf 122610177982670) (lf 1035951068054077536) (lf 122610177982670) (lf 122610177982670)) (node (lf 3424597) (lf 855771900465643546) (lf 3424597) (lf 3424597))) (node (node (lf 53330676293657) (lf 774702702684110872) (lf 53330676293657) (lf 53330676293657)) (node (lf 47834058006599) (lf 125352782102582) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598311496) (lf 16442982432) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 864774700667502616) (lf 8781541985277836836906) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 11074183301) (lf 98965107228724) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 7896017206044386557996) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448523) (lf 1116998268758081600) (lf 14027448523) (lf 14027448523)) (node (lf 2056381) (lf 87970057289736) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 918844284206678088) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1008900882987483180) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 8412697198885266473044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260711) (lf 8781541968785162420236) (lf 3260711) (lf 3260711))) (node (node (lf 18143619751945) (lf 1117012563684425818) (lf 18143619751945) (lf 18143619751945)) (node (lf 9445602264933595545760) (lf 9150611980239078457396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 138001461084168) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 12751994912) (lf 3375457) (lf 3375457))) (node (node (lf 2886000675) (lf 8264952076524132401176) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 1008916274136809530) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 1103478677137915946) (lf 16040911055) (lf 16040911055)) (node (lf 1116976279532273688) (lf 130854635896942) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 9740205138888510980100) (lf 123154362794038) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1008900880973905964) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448525) (lf 8412679177889687191624) (lf 14027448525) (lf 14027448525)) (node (lf 17248821441) (lf 909828288926007304) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 109960223506504) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 98963160481844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675210) (lf 9150566962934502342742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522869) (lf 114359142055956) (lf 3522869) (lf 3522869))) (node (node (lf 50031738740763) (lf 1117015862219309152) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 963880277192015926) (lf 14161633475) (lf 14161633475)) (node (lf 7047258149) (lf 1130514566540247052) (lf 7047258149) (lf 7047258149)) (node (lf 3359091) (lf 855777398829170726) (lf 3359091) (lf 3359091))) (node (node (lf 10773348923200854310916) (lf 7379562404179991855128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 1008926169741606970) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023669) (lf 16845881528) (lf 2023669) (lf 2023669)) (node (lf 963864884028997639) (lf 114361960824912) (lf 963864884028997639) (lf 963864884028997639))))) (node (node (node (node (lf 1335429) (lf 94567329153068) (lf 1071965570348154950) (lf 1335429)) (node (lf 56628540203047) (lf 8265096191712208519192) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 7896107289032050409536) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 138001863475268) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 119852807700491) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 900814491930394668) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 109959619362888) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 855768600991186956) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 1117009265149542484) (lf 14295408787) (lf 14295408787)) (node (lf 172627285393434) (lf 900818889976905780) (lf 172627285393434) (lf 172627285393434)) (node (lf 69825498701903) (lf 9150612001129799385178) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 7305793441184017317910) (lf 3211591) (lf 3211591))) (node (node (lf 990895282853150860) (lf 1117019160754192486) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 117111478853765) (lf 1117010363385823286) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941351) (lf 1130512368456482842) (lf 135805726941351) (lf 135805726941351)) (node (lf 117656804573195) (lf 8781650069469870669862) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 4630585349) (lf 1008905281637974068) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 8486529178191163850776) (lf 12416589961) (lf 12416589961)) (node (lf 990904631520952460) (lf 963875880487796800) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 2056296) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1433739) (lf 900825487650652224) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 954857687458938924) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 1026932873683042380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3408153) (lf 104465953816588) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 117656804900950) (lf 47832447049751) (lf 47832447049751)) (node (lf 21475368992) (lf 963869284760207412) (lf 21475368992) (lf 21475368992)) (node (lf 193520556818464) (lf 1035953265735155812) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424599) (lf 8191120065332397817882) (lf 3424599) (lf 3424599))) (node (node (lf 10625756967207516225552) (lf 7822194189957278826520) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 136347495776310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876621) (lf 1130496975964553252) (lf 876621) (lf 876621)) (node (lf 954846689523597323) (lf 101166881767472) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 1105927) (lf 9328607286) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 810742498040643628) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 8043699260418551283784) (lf 13893198023) (lf 13893198023)) (node (lf 2007261) (lf 855775197792616456) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 981894675969933323) (lf 5436219409) (lf 5436219409)) (node (lf 3959840803) (lf 1026915281496997932) (lf 3959840803) (lf 3959840803)) (node (lf 1794139) (lf 1008922873220038740) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 82473304375316) (lf 3195179) (lf 3195179))) (node (node (lf 101715094462613) (lf 119856096591962) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 1116991671688314932) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 16845438984) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 10738270240) (lf 3514795) (lf 3514795))) (node (node (lf 12013838499) (lf 9150395792063801491480) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1008918473160097850) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248936113) (lf 1130514568553513002) (lf 17248936113) (lf 17248936113)) (node (lf 83572212875288) (lf 13557497930) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 10268844169) (lf 126453166161974) (lf 10268844169) (lf 10268844169)) (node (lf 103915728511147) (lf 1116987273641410604) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206733) (lf 963880279876485192) (lf 15101206733) (lf 15101206733)) (node (lf 3219847) (lf 12751798280) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 1026932874287022156) (lf 10134659219) (lf 10134659219)) (node (lf 1396146124410372118) (lf 1008905279020417076) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9224371956382669815962) (lf 9150593984532266614870) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473719) (lf 855768601662275606) (lf 3473719) (lf 3473719))) (node (node (lf 10805797013) (lf 1035953265466703879) (lf 10805797013) (lf 10805797013)) (node (lf 46734412161093) (lf 109958276907062) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1103472078591655956) (lf 125909316706469) (lf 125909316706469)) (node (lf 3252619) (lf 891813892429758502) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499043) (lf 8486367048604578218008) (lf 99517413499043) (lf 99517413499043)) (node (lf 110514207752328) (lf 119855223881786) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007219) (lf 2007224) (lf 2007219) (lf 2007219)) (node (lf 981879286095626284) (lf 1071978769856446558) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 1335431) (lf 98959939239947) (lf 14899019870) (lf 1335431)) (node (lf 15503515811) (lf 8043744270026546003992) (lf 15503515811) (lf 15503515811)) (node (lf 5167996941) (lf 8486403099391829803072) (lf 5167996941) (lf 5167996941)) (node (lf 8121147447) (lf 1130525565549002822) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 125351036928011) (lf 11610988677) (lf 11610988677)) (node (lf 12819226795) (lf 8265060173910305767468) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 9150539935839179931724) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 855775198061051916) (lf 3211535) (lf 3211535))) (node (node (lf 14295441557) (lf 981902375571374166) (lf 14295441557) (lf 14295441557)) (node (lf 12953559213) (lf 8412634130898297126964) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418591) (lf 1117012562409242714) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195211) (lf 8191246163922941165590) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 136348502524010) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 119855223881782) (lf 125908377182341) (lf 125908377182341)) (node (lf 1071983720075411622) (lf 1130494776672829472) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 810731499300257799) (lf 104465954062378) (lf 810731499300257799) (lf 810731499300257799)))) (node (node (node (lf 4630683653) (lf 1035926879402246196) (lf 4630683653) (lf 4630683653)) (node (lf 101166211170440) (lf 1035911484293300248) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 981890280339488832) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477940) (lf 828743704423596040) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1695919) (lf 981890281211904064) (lf 1695919) (lf 1695919)) (node (lf 1450157) (lf 8486466138791496826924) (lf 1450157) (lf 1450157)) (node (lf 47834326425623) (lf 1117004865827848268) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326235) (lf 891817189219811340) (lf 3326235) (lf 3326235))) (node (node (lf 83573018345606) (lf 1008926169741606923) (lf 83573018345606) (lf 83573018345606)) (node (lf 106115691389105) (lf 981883683269722164) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345490641) (lf 125352782151780) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473755) (lf 909831588668850202) (lf 3473755) (lf 3473755))) (node (node (lf 12953329809) (lf 8486276976612030644248) (lf 12953329809) (lf 12953329809)) (node (lf 127007083520195) (lf 981890277923356730) (lf 127007083520195) (lf 127007083520195)) (node (lf 630829) (lf 1130496976098770982) (lf 630829) (lf 630829)) (node (lf 981868290710913048) (lf 891809490222497840) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 581639) (lf 112159246352438) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 918828887084285996) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714439) (lf 7896161336625625464904) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640414) (lf 8781397851398063046664) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805715081) (lf 1026930672914726923) (lf 10805715081) (lf 10805715081)) (node (lf 98968060313746) (lf 1116987273641803820) (lf 98968060313746) (lf 98968060313746)) (node (lf 1558297154224275530) (lf 1026937271729553492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178801) (lf 855775198597922836) (lf 3178801) (lf 3178801))) (node (node (lf 101715094446217) (lf 1035951066443415559) (lf 101715094446217) (lf 101715094446217)) (node (lf 6644392003) (lf 123151745237046) (lf 6644392003) (lf 6644392003)) (node (lf 15504023779) (lf 1130493675819008012) (lf 15504023779) (lf 15504023779)) (node (lf 3424615) (lf 765702103586127908) (lf 3424615) (lf 3424615))) (node (node (lf 15235113123) (lf 83569997692952) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 1008922871206674490) (lf 57729796874309) (lf 57729796874309)) (node (lf 17181819056) (lf 1130525563669954602) (lf 17181819056) (lf 17181819056)) (node (lf 94567328563244) (lf 15973417070) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 1138699) (lf 9060728886) (lf 1138699) (lf 1138699)) (node (lf 792728653582860428) (lf 7896071249239915102252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399313) (lf 9150566955237920948296) (lf 14027399313) (lf 14027399313)) (node (lf 3293443) (lf 7453376393276635529224) (lf 3293443) (lf 3293443))) (node (node (lf 10403111059) (lf 1117004866834595916) (lf 10403111059) (lf 10403111059)) (node (lf 1396180759362191382) (lf 7379562419573154644020) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1810651) (lf 9150611998930776129622) (lf 1810651) (lf 1810651)) (node (lf 3440955) (lf 90170020102166) (lf 3440955) (lf 3440955))) (node (node (lf 12684845205) (lf 125353386131556) (lf 12684845205) (lf 12684845205)) (node (lf 46734412128261) (lf 1035940071326974006) (lf 46734412128261) (lf 46734412128261)) (node (lf 134155788124324) (lf 1130517865612050452) (lf 134155788124324) (lf 134155788124324)) (node (lf 3449251) (lf 891817190964641830) (lf 3449251) (lf 3449251))) (node (node (lf 15369347237) (lf 8265042148516679974936) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 1117015860944044090) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 138001998397510) (lf 2023603) (lf 2023603)) (node (lf 1026915279751708679) (lf 114362363281476) (lf 1026915279751708679) (lf 1026915279751708679)))))))
set_option maxRecDepth 524288 in
private def p26881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459c6e880851bde456c13182691bc635ac11b8d4f01b643ac6c4808b0c9205d40bc801d0056369c0cd91110876030420a829b1c02111c7065167811645ca8adcdef011609846dd82e3046a08c46a78de322b635ac1328dd103aa09728adc0cf22ca43ac6c4817d1af603b40a5913922b6459a8bad14f1b2945ce12e9171805243728b7c3e3006e01ba8b1c5f10c0215ec5b68bab03d2458a8b6c2e322d71bbc3888783205545a6163834c8d970b8c355c6ef0e221e0c31d42d9862e0c6416c82d305a2091c10cc6ab229e36546a790eb1b121b2c6b5817d02f235ec6d3814921d636240bc8da7033605f46bd805b02721ab435987850ece1aa43679167043200f46e282291b751b2e13482651b7608cc6f146ab8c92453c6ca808b21d636243658da702ea05e407c8d6b1af603140a586aa8d9743ac6c480cd029a1aae8b2805900d61a2c34687850f0e1b2c35582191b8a459c6b5826904ca36ec1128de2a2cf05f40878d7aa2cb00c40198d6b02fa35ea8b1c30115dd453e8b0914f06594586153915f8532442a8a7c2c7229d457616983168f171e343c590c0a2b71aac3c3868ca2b319248abc64b208617928aac5a10ba5454e22a80c0a2a30aac8a7d10b229b0a9c198514b81f243728a4c063027d450e155910a9b6f0b448a146d784a602b488086d69abf36dc6af8d649bab19246eb90651ba9451e3bb86cc9b6f09bc1328db6a28b1ddc347513980ba44e28a1c2e3211e0c5a8a0c78d0df544fe171913da17a18e289dc25322331b5c88c82b29abf098c6af415b8086056a89cc03300d544de06986dea26b371c2c68e18a2671e1c34c46898d121e2c3315131851a1b7a897c1c306a944b602e9124a1e71a743c286968da3032413782b28d03113c8794673888e112c70c40078d961b4433986810d161c6c003512b8d4202b233dc0ad0d3a1a84339867b0d161c64003c00700dd44a63bb8718a24f1b443a5871a8dcb1b941595125839e086a879c0890c9243ca891c35b09820eea890c02904bd447e0bc8da2a1d7022c875511d8c96178a36fc0ad0d3a19cc36f82b29c3f419470f511b8d3244663c386e0a22f1ddc35851158d621ddc35046e58d021b92003c007076d444e3c286ac8cef016c33b511180b600d4066814d221f01ac05690e7a1ce1a2a886c7670d79442e32585dea2130cfc19551078f0a1b2a35cc7870d7144163c28714a20710fc02f81a1015a1a7435086730cf61c9438c84690a1e0ed2880c7870d3d0d0e14c8343065943fe36081b4a1fb0d04196467781e602b434e869f0d4219cc33b867b0d821ae435881b502e2143c09d50fb81ee04fa87cc6b30ece1b3a87bc6ad0f0a1a2a87ac2c706a943b604690eca1e7109c208505b811e416a878c6810da143be36880ad0d021a92875c64921d543b614f825a8433073c10c50eb81fe05d2874c2b1015a1b7c873c7850d3943963248449088a388c8328e2ca1c702ec19850e181660cc286fd0310c6d437632490db811605d281ac6192069436622e8546a1af0a9c19646f98c260e3c28384b08d0f1a1c37c50d58c26041c28484b2a11f423c37d50d38c26190a83cc3210a1641e2868c4a9219f1cc431d86858d0a1e02866d0b92141432e30c90c9a18242e685c878aa18f0b1c33685e4a18b186c2d58636a1871cc416886850dda0b92860c6190cc5420684086faa17f0b9485ec77b0dd31e2437450bb8ef618ea341c77d0d061c2c19a508ba11614d285cc6890ef218ea85bc6270766130a85ac0bf0a59190630786650c8142ce30786650c7d42c62f582e4a15f186431d50ad83ae00ba855c6890e0d42a629b84870ea6429e39784a8a14b1d54342870d066d427630784952139428e24484e0a1431894331509f835e0cda84ec1290965426e3448707066d426619b82fb212f1c1c378c78d0de1425629a872d0f121d42849c613092a142408f84b28dd71bac19b86830e1542463c5908f8f1a1b9a846c5090cb9422e23285dca1130b3c172508789fa1972842c13305f5420e31786690c1e0c3432147738ee617b2397c77f0e5d1c063a087570e0142063c68778a0ff183c31f507d8386153283dc6830dea0bea39ac78d0e690b2e3bf86ea85770b2c15d80c0a0f306fc04e8192a0ef18ac83ac133098940f630085f3207941ce190865ca0e30a7412c506f8bf617cc333863ea0db14d4835c77d0efe1d4a2bcc6110af141a631282f8a0cf121c253427b802a00ac1d1425783aa09ec12b5065811e115c1b48414a0c73a1c1ec8e808c8f199c3235061863e19720adc06101be056c03e505f8ece1aca0ecc0b9017a00ba0ebc1d703b21832266c631099a019c22b83c8a0bb019c22b83c6a0b7116420a50598bba179414d905788c2030282ac5030869414e33486468c8b18b432247458f0a1d12828c5030871413e307864689a7134c2fe84cca09b15142a1865ca09714fc29e865ca0931854101857ea08f133c266863120891036047836308194116228806707d20d841e450438a82114c295504180c203841f7807c881b1094227840ca07f142c193865ca07b0c8481dc50b0cb940e6150825a8eb71e243ad50378a06197281ac63920671984818c779205f1e343c5502d8c3a18ea815c61f0c7540a624c849b005d3fde16983149fd33fdc7f4858d1f09409e0ed829d04454096287848d09bd) (ReplayFast.packedGroup 6 0x380a0dbcdff065a0d0c19981b71b51378622791b49b83113c07391b70829358602c83db011e192428d8513076a11a41ab8417082519ee33d917d1ba21b5615183308cf7094471c8dd5011e43940d080830c921b5433d80bf050e0a7c14a8415234637146f183630b1a033c8e08dfc8cf71b541288e391baa358433d8e29051a0a4c1968dc11b870cfc6e1467b8c92023c12f802d0826105c20a844f04b6098483290e50342020c02c864b015a1a743c286970cf51b566e8833104a237846df8293234237540478649017e104420a841706ae0d8c8d386d49adb35a43408de69ac3023c06180cf018a03448d2825f003e03042278de704f235c233dc5e304f219ec01880968cf735c46b08d6d07b6163433d45cd8b1a17326eac4db1c4d374e047845b0c9246c26e3c0cf0886388a128c251237609448dc4d5f867e37e2128cd5f236602fc05b84db034243cc041864904a24194208842508ee11d48df8dc71c1e0f8c7104dc787ba0f5c70b4d69819e03146b446d589b606840418059234a37546e980c5006211248e1425185420a9414d828700b2375c6f28dc7019e073c2e88e2b238a38648228e11006e0f8c037868b0f0a1b541338250a38b033c22485871c45470e1eb919ca3830f5c33d51b58c9246d28dfcbd50a262f3a8dec64b0bc946d604791b1882a00848d851ad811a097c00f91aca363192404791b1082146b6327808d04b6097c06081d5235943ce87991b4a3770a9c70451b986623822879c16f010601646af846523660a1c14d82a70542465c6e891931bc60314018826521e6024a8d9cd5f08aa19248d9808f0822105423c91b7804203028d9c4db22070cc47004d5f8106193432491b3011e116c2088415082e0d5c1b184390122357c14382a7232e440c8d14d5fa366023c324845b0822193420a83630872008406080db1abd46ce26d91b2a36b453470451b3a29a38028d8c479018146be14f8330a35b037414251ab811a0a8412f802d0c92116c20a51a98b0243ba14ec4550c0217e4046829d054245528d3c083220703441ed9102a32f38247018d6b09b6465a8d2cddf1aca376426d86811bad1a9e35380aca34719246ff8e0920ca136c70051a19baa136c6ef4e0d9ba20a44706519f8c9617728cec0ad0d3a1e14345806ea337052c09d4e2d80b2053409d4dfb87ba08ac6fd4e2387ba19ee02c867a8ce719cc71184431c59466634e80aca32f1a047005195a31a37428c9c649088a112470090651bfd38a670682931b89387e70f8e28a31716348c550efa1de086a5b1c5c316c546462d98dd08f13170488547718f121dc42f6518f83aa0a12038c05900e1248e32686490bf2192c30180850102021c6d08d651bae37548328681098213542a58dd90a66248a887c059221d46361448de28b3316642e9518b87ae0eda872c44d21c9462614c8330a30f445c35d5101801e02b488086748dbb1d2c36e51858536174a8c1c1d50501460607b914884f3022413c825aa1e743cc056469f8d3e02b28bfc29b0bb945f6046829ca2f742ac19d517780b20314049806d22eb451434d44e1891a143c27051738a1e34aa8b6c2990659456e86e80f9032d44ee14a825ea1cf068c860831721a31e3c37ec7890df91b6e3b386daa1571df4385429d83b60a7412f4db1815a439c0364d8f9b1e36c40a68d56a137122486846858d0a1cc2835d06b0a6d36ee30c86388e771e2439d46fba1361bea3bec77f0ef92f1e35280ac914b36548758d888e5b1ce43ab87928db31e2439645f182920b9212ac2d105c9086610c8255229e45d48758d890db2369c0cd805b1bc617c4327864d0c9205d4014801d005603e40cb8bc71ba222946dd8e0d215610ec22384151c0142ae1448085226d36ee6d38d890c9a17e432586031abe1154230845f1c0638242a58dff09aa14cc2608cf49abf192c06080dd0bc922966f18dd10512021406985f10c9202fc20a8e01114a0a946e281cf227522966f18dd10512021406988a51c192f1e8758d890336034c02d864922ce097c05180bf050e0a842088e0d1c02021c452c4470dbd1b662f88de30c9205d40bc802901f235ac6bd8081019200e404986990d2e1e1c3c286e10daa1b6412f828705651b666b580811bc637441448253039e072c6e28dbb044e37ba347c2a10bbd17c6327808d01120a044074255858e086412a91610659095630085f11bde08c42bd8dbb1c161a3c12a856f1755095612a82ab05a60b6418b468f858e0afc54442d9866a42ac37d4255857e29d210cc2550432458416c421984aa08646ca8def055608ac5b1868f058e2f1a347c26122ce43ac19a8d891ba23714384828f05ea1ba48ad42558432453c8ba8de31bde09848b3864f0c9609545e3830d06020d445b18c0f15f60b3c0bc8d5f03c645b2156d0bd05c509566f782af055a09848b390eb114e22946c48dd122e6098c1328dc51b7635ac0e7823502fa09546a78d7b0db245940a587770d1e01aa8b1c4770bc50b66163832c848f188c28a86628433453c8bb82d90df61e3438382191bc637bc1188dbb066a458a10cd1771b2a43ac6c4826122ce374412382d90df61e34373826304ca35ac0be8d7b01da08648bcc2d105c545de16c86fb0f1a1b9c13082d322ea453c8b38dd1048e456c6e28def22e7089c1158dbb04c6378a8add14f04c2)) (q (ReplayFast.packedGroup 6 0x65a061c3db098201b41da80aba20a1a2a054c0910c9236546e8808b224205d2048c0a90186033c0688091015635a46f38089221605be153845508d102ae04880a9019a0a62048c0a9019e378c0b78091015203440558e030c9218042fc83ad00ca0a5c6e08e390cf63804228871f0b66382c2cd85831a350eb60b780910152031406880ab1c06030c3248d6b1c7202243408e010b66251c2368451075911b66e28e390c9218042fc85a51bfe163468d416f8152033c6f180a9018a05ba1d6c2b9018102ae05480cf015617646f540ab8152034470140a98d4a442c8a683ad015243943c486490ce502a61d6843b11a202a42cc82a51ba637fc2218e008153234436083ad015202ac21d878900b201a4324846d232637147048dff0a5e09e482184c9097636246c780f31c5a1ab435987850ece1a2c367806b224a00dc2c0871888db23441d6816d0c9e19343248443089211b470446c1875a1e2432486c121ca19ce71c844b088e1b3433990651c011b363248e1e8d830eb43528dd1087630221d6c6a52216453436687890d82020c35283ad22fa46541528e0308aa174c2cc85811bfe388c7054719a08a37f21d6c3ad0d9b1a9488543ad8f121b04352808300b20eb4366918d015a1a743c2868b1ab637fc6e281cf1bc241146fe916f1c151b363c486c1075a1c643528d5e8d83066413c86c0875b0eb4352918d010601640568dc50d421ddc3668059224a161c70543ad875a356c14e8ddc9ab71e2470148d18d4a46f23c4c6a51be919ee7018e3901ce370433d80c08e3f380c2288dfe8e33115422f8e1a8cf719ec70047158b3237fa360c1a11c111a968c48e0685330a64196833f0686369233dc649011a46444a546738c9205b4327864d0ce6370c70d44118e2e1e1c38f43b9811e1042128c0e3018106de16280c082df35ac1288dd0812306dc04880c3019a033c06280d104f2368c6ad8299068602246d6845308d102461dc87891c0e02440db8db302da193c326816f0d4a0a6407390e30b9b030404481928773381c8a68e38812302446d983b90b9a442c6d981b70c9214ac232864d0c9619ec70345cd88ca192c15285991bfe0cb42e685e4877311940db8db30772381c88586a58c9214ac326864b0cf70d0c2a6440b815a445409d43b9836e36cc6fa84650c9214ac297864d0c96375414d806720ca35b42e9854d01120f0c1a18d6b086a382c700841b07ca2342048cdb301220ee488581b70106192c15285d3081616042f291591ba619ec8a68de3231a382c6e38e00877302441dc910a84f3192413c446d9b8638021dcc3ad1b6618042fc8e07054e455213cce032086369a048c3ad0c9206dc6d9852b0a5e020c02c80911be60a5c13c816f077238e4339840b052219ec056846d220519ee0cc83311b4d11b61ad84bb00b21a843bb87191bf60ed2205d17d066237421dcc5d90d8109e604882970c9206dc6d9852b1be6440c02c8db3036e192429784bb0a5614c41ed843f1bb102461d68db3036e020c02c8dd51c72112c1dc846d08161c643bb86a1015a0664048816f1b56369c14c867a82df192482183431c0502461d68db31baa38e42258083077211b402c81b708161c643bb86a1015a05bc0cc87150f0a1a5c0b6864f0c9a19241fe82791b420244018809507fe36a4352440b88160d5c1ad8e271b7f19246cfc08f082911b61438291052638a46df8dc9011a039c234d0e30181102e22586490a5e12ec02c83bb0b1a37321dcc3ad1b66375471c844b0c9206dc29585310a5e12ec041805907b637e420583b90b1a11a46e28291068602b40cc8d9e877301646d981b70c9214bc25d852b0a620eb46ea8e3907b60ee2234c3ad0c9244d42c6808f082a36fc016913a8773112c23683b88817112c1d686490d3a1a843c287770e4a1c6423483b50772105c1ab840b226937e61ed83ad1b66375471c844b0c9206dc29585310a5e12ec02c8dd986b60ed4236c7150f0a1c942364db3836e1184229919e9ab719246b890431ab509e61d686490c0217e46ea85a51bb2410c6d58db31b3e16cc13c4dd99c4a38c42d986a49b4719246d190431bcd36863248dd9208636841288d5a9bb335c41288dd89bab18042fc8dd48d4b0eb430085f90d4a37226fac64b08ca17926f9c08f0c9210541b1802108220a5c6e080c101b641422ccc2a50b31379623b85e49bc301648d44dd5853645526e1c6811b53410c0c94d6d8c9a1924325845d0a56030407380e30a993586229852e9abf3774604c64b054246b42f246a58b4a09e62c68c0884a30a5413c41b7836e382412881b722160a646af832c836f09446ea86a5036d1b0670191091be91a96352829722151a963528de122391a963258dc10bb906de6ea81b70d4a033c06280d1232e0a646b646a584a237540db808f0c9202fc20a836306ae0a1c87281a10106016405686a10eee1c648af82511c7201648d18dc5231637f20dbcdd5036e033406780c501a2465c6b6867b9b820d0c6d641b784a2442c12890e50106068433d8e390522016405686a10eee1c6434e87850e4a19246ea90651b823794360808303420a4402c80ad036e1a92360c64920ca35846ff832d0b9b0cfc6f941b78d3a1e1436085cd1bfe06dc1a185331b511a966e28dc306591736352874b0ed20a442e64dc1811e19246e04de58662) (ReplayFast.packedGroup 6 0x387e2b18561005d386e23285349c3312a4253810706e6065c21c81a508ca14ea70bc49709dd3846308865c836f0adc0db4e0f89ca250a706c63b1c1742ac19b41c183820302704c4770a8d380e09482f09c03047c2594dff872a12c26fec083010e142427f8dfc931f23ec2db898e9bfb250c6e889109bf725ec6fcc5b5131d37d61938df39012379e2dc898e9143020c042831911410c6e168831a9bc70a840ea82589bc30af41a64ddd89fe19726ecc77d0c75375622984810181374e09484b29ba31224272400b80ba1c6c89490f12256002c10d4447810e111c38845cd8a1641e419085cc9b9b13f427a4dc98772367c1b190509b8f37240cf8dc69b933bdc0d18f409b8f06847894dc586b60f74055c3b7015601ba0bac0e502e900de01b80cf07c601ba6e1c505032d149e293849d09dd075e30681d7005e15841074dc1830e19726d9ceed02963c8a1b5c36d06d618326d8c32505d936b61b383a29b5711441e44da9825614240c94da7892a12c26d2d0590a8d368e2fd86429b4345d404a4d9ba12e0cd26cac4170129176e2ed865c9b1f141c32e4d8d864e0a0a6bfc4950df135ee07b81449ae30a9c82b4d6d85a20c526b5c451078d35a617186e90e120cd233ec13b20be19f26afc4510905356e345818e8d8b00b41d246918d221b140da4d598caa17926abc71121fd354e09d918702e135461b083ce9a9f19fc3734d4d86b20eda6a5c4750bc9346e1c8903d0af1302615380c0928f1ce42f64923a28a01aa372c0dd085a0292349c6e50d252346387833686cf0d9c1b2860c914b1bc4373478d8512098c0e5911904a51e26332904e8f0f1d5429a4785a266024a3bfd127076d19de0d086768eef01748774775851647123b9c19f21cd001e02f80068edf066c88844cd899a133a3b6c50d12451dae22291228ed302048bb446d833611b23b3c19b1c5901be02c806e80d70164035406d80b201b204bc081012d094e042825282e3020c0b843b780be0eda049c08101250eee02f83ba8277016c09d413980b604e2200c0870801100e0438402812b020404a40998102026231fc60f0c7d1d7e3bf87728eaf1dfc3af47378efe1cda37ac77f0de919e63bb86788d931ddc36447118f0a4662338c7850ce11c3e388870e8e071c4438146ef8e221bba3aac7570ea91d063ab87408e731d5c39c47318eae1cc23b0c76d0ec11c8e3b687228e3b1db438e467f8f1a19fa382c7050ed51d9638287648e9b1c143a647298e0a1ca23a5c74b0ed11d263b387488d8b1d9c36246758f0e19d2363c7870d8d17b63ba85ec8cff1dbc2f6400f8cfe003a33ec67d001d19e633c800e8ceb19d400746718ce2003a392c62d20fd1c86284909c8e3f18bc8694719811a41c2323c60f0c8d1916307864484af023412b47158c1e414a052c089014915ee308857a85e31854178440f811e103a209c08f0825088e032822284bf023412f4259811a096212dc08d04b50976046825c8967184c25944f18c9213c2279c64909e513d632484f489df192427743c980ce0f220a1c06302850516031814480fb018403e414180c605022bfc6110afd15f6308857c8973184c25c44b58c2612d2258c613096112de30984b685df185417742f38c2a0bca176c61505d9190e307864289ef192427b43cb80ce0f2a1e6c06707990f1e03383c68db718b485946cd86d24172360c065204d1af60488d588d6702446a946b181223542356c0911a951a8e1539152827f018c0ac813e82a7018c0a990fa831f033c89c418d831e196c0c646a18692197231fc62f0c7d0f3e03383ce8d3b14ac296849d09e91a6636d86bc86a7194c32d834c86970d4c32a834a8cf7145455c46738e0a1c822ccc4750861132604080c904de00ec049446d81da052409c446980560ea221dc08b01cd106e0488d4c882b00b41d443ad811a40e214cc047208109e615085d28437017410d42198122355a056c6a30159030e04880c281cf039c0bac4530181030e0618d4e81b719242fc86030759030e11b8dee815302fc19840918122458419880918122016432480c31b2a229404590eb02ea036c014802b01d603e410c8e0120ca10542098dff017e10ec22d844f08b2105c054825f1c1a382404281a3053202b210cc091114a3654324808b02ea03e46bd814b0186036c8b28219010e09e46e2917d1ba246542d98e390836443c0d1819b1c12455c6d3441b8876110c38a4279810e02444528d950c92022c0ba80f91af6052c06180db22ca44e434687870d3211a40d1819b1c12369c13c81791ad6106c04a44698186378c04888a51b2a1924045817501f235ec0a580db22721a2c3c286ad0d3a0a2c04380eb00b202b409d843b088a12ec2978e088533016434e86a10f0a1ddc39286b108d2363414c8e2e88d30f6c23543b588f617921d6c4d10a5d036e06680cf223e35a2061c0910432016432480c31b2a229471c808b02ea459401580f91af6052c06d8085052216cc7009065082a37fc21d844f08b20eb47018e0907b6068c6d840db81520a546e840c38122193c3268649053617641d68d951c06022c0ba801d01f2036c04888a51b2a1924045817501f235ec0a5916500b210ec22d846108be38047048dff06b6030a06dc0db01810eb604880cd018a03446d68d7102f2366a14cc4c1233635fa06dc0db01c6))) (q (q (ReplayFast.packedGroup 6 0x42c8c646a186020c2c30983210d4236a28c8c08f0116121424484f50fed463635582e4a2d702240458193031a13fc083915f0fed45962db880e9ed70d1c83d87e2904307fc13f4347861a455c1a3882110ad22a6190808901164592447c5b911512086185830110420b3c3d6808901160c84815877b0dd20b94083810b032a14244474347861a455c255830b06020c846d48347068245ac7b58089011a3e641378ea2a3171d2c5e34f6b860216e47b5516b8112092475788791ed7211c8b591789d873b0c1348f6a9d5f09a41318eae9ec31dec37491789d333a641328f60a30f023c0448477086945de05b916f8662381a8b2c5050386064a8b0c5b911f9457e24484a8a253023c04584fb225145663159084a2af22bc43e82d306420224011801301160c2c18087d1109a36a41a083491c0e455c0ca812b0c2619728abc50909fe245c4a791558912042c89dc4a922730b9489ac6ef0e6536a604480230026022c6d4818ca25702240468280a253125c27a50518646414283dc31f20f5449e0188dc58886371283dc089011a41ea891c7db0b72211a83dc2bd050141460fd82829cdf187c7374fa1a0f61e42430c86105f539be17d863b10c31a1c3c1482d8c2a41423b4c7310f0240aa255c5b910f10dfe047808b04db127427a413f804645241bf8fc9027e008c8a4826d025a02e405b801b0112022c19481bb0b9a0634083811d095621842db8878895712ac41685b7108d12ae30f82d3083f0b940aac8a505f504fe011914906fe09b40a280b7027e19541938321065205521bfc089011605640ab818c82ab023489288131f3e09244d1413f804645240a2826d016e023c044808b02aa06ec0a9813f06520654329850b224a240c75b841f1f8905560119149028a424c0a38089011606340c98107023a055c0aa86530a1613fc8928903129e245c4268489011e022404682550dda1cc4255837706fe268c1ff8eb91cde3e84124876884db008c8a481450112022c136815702a6448c45791250ca619540c9512380464524136811d1042215c1678107111345ac172426d80460224046808b031a04fc44483270fc63aec1368fa29113022404581950a16448c44451258c5e190a891c08f01123aec20f8fd6a2431d7c3c84995863e265288fc04d014909d6374827505cd07760ee81df0c19447619390f4a23303cc2055115881e367c27e8808a223021c2228710a21f1884330510988be0f327dccf511fce3ef48b6834706823ee2795c04500f93c1633585de8f171e2c3bc42ff80c60bfa77ac505092a374a770ce0b205536ce6d98ee102963cac2d98f049dc33b842d98ef485ff019c26942f785ee17a417f4f1987c23c62881c04f025543fe333865ca1f7203c2db87e89c63248c34d4da19b4201aa6cac0c5006215046ca84829b83023414f80c0831306246e04e2f8cea1a323c2c06b0f0a1a32205c05b0815389e3178e158cce41fa707c0ff02891df622e83cc8847115c21147538a6a1d443a986d90efa12b425483d50bce18da6fec2cb0e1537ee28580a3032d37e6817865e9beb121c254472f890e1cba6f9c5151bcf091c29b87550f251cbe12384a90e5e1e424cdc5050a91265615e835492f70c3438a4963823a0bba4a1c1fb05d924b6091830305dd2446280865c914314042584809893a13c2273c3910af10eae1d589631c5e265433388091286266c04180870c7e24b4246851b09ce1d0c38188a0875720244a18e2f132a266c041808709c61cf439783ab122212246fc897b0cca38bc4ca907f0bf6263e2bc8373094d0eae2848dfb07560e5447dc4b10c0e15e2471c4970df120266fa84ff0c9238bc4ca86038c1e43ea1d5ce2f132a19941d5442386d20f221d5c8e30756108c28489108757379c404832711c638bc4ca860f0c0624441d589430c921972301cde710120c9c47d8e2f132a183c25886030cb923ee4c788fb12220e6c6fd4d7581460a1247dcde7101223ec08388e31c5e26543078423064e38c44a1864921f50eae04180871bfa37421d0c3a100320eaa47dc8fb11c6383c4888df3064e108c71789950c1e020470a84291ae938564718e0f122237cc19384231c4d23ee4718e0f1222108c6f983271c2a0ddc47d8e2f132a183c04080a31ae938564718e0f122237cc19384231c5e26543078e1521f535d66ba90fa9c4f38bc4ca860f010e389c87dc6650cb943d606e80a48853013421490f386c60e8a877d07f0bf615ea6fece2f132a43bc39fc4890e471cf439784a68847108c2828962884737f404380810e7e1c8c879894309fa23ec2338377084543ce39e872f0ca638bc4ca8489094e43be1b9837b12f615e42fd907e9c1f383c283898e9c1f439c4a1899b09661254707892d0e82188c28d87930cc5439e27d8497096543960de9070a1c7121c869c6d9094d38be717877b0dfa2282853c30305e5427633682c70bbd41e61ca84b8a0e319ac23d854ca0bb0b3c17d43658c0e15ec2bc805306ca0e8a82bc50120a712542595051863a1972821c6ff05960952820c50d09e140e6335865c869f070c1a75027872a15e27a0c563005d3c8e32a85dc9def142425844e38a26138a707c083010e121424b8e0e9c7301ec1fd4e318106021c6e88489214e1cf2717d0af133538b633690f49c530a7c1964e258cda1972711c1af0a75) (ReplayFast.packedGroup 6 0x168c76c87f100ce018474091ed00c2036c29e853f07a235549038e3d004200441d28e8b01b614f429f920905d20c9c03280611cba019c74085870a82393c063808100c639240cd86bd240617642cf8e8d0462201c41f82930896394c0f287768d7b01940308e5d00ce3a042c380c70102018c724819b0176007c14586bd04ca096473246bd80ae201c36f91b30d7948260308d550cb9481e008911d0cb948160308d54a407018473440db817a019c03180da9bf30c7c14247f188ee10423d4c0210022184c30883a68d7b0ebc3f846ab8f5210ae355825488231af421584110b1f0f6c1ee858f23be25822c7c0650b1e3e42208c411085639344b580611bf225842d58e8a9bf302f48f0852d1db1163e726896b0b1e163431b87791bf225c2208c6bd00c2480c20891ed9cfa0f547454411885639344b5890d00c2480c74486bd07a2019c010801106e60e8c208906323d9104620b8061084a3a1403280611cba3a2c208858712c1480e2158e4d12d61af41eb83dd121a47b68f6863ca4030f741eb9002a3ff3fec1f1900e8d7b10ac726896b00ce403c35e85ab12c147f63bd86e9211147ee80583e5201d47b63bd86d90959168e2d191ed23ad47de1ed8eeea1ef43dc3b351d780c239028eac67f0ef1243e03080630ea706940b1442b8a6210ac03380611d0210ac8eb83d11c9a02f4058806500c23a1c7448e5d23aa120c1ea8587082e39f42128e850822264c3a991f70736243a8eac42b23a947e62af857aa3ef16ac2d68978a3eb181c2fd84d0a3e7018411e51f18c2a46d26d0c4470d151dbe043876e8857475c2158da123be1af28f0c6311df1477e1e880bd01620f5c801901d203e120c20b8425082240626d0c3dd0d7b02f4033900d0a5a18c4721442ba3de479c8eb83d10d7a02f4058806723c2477c1f18da11c3a3fec8058f51090605747cb81c7085638926d0c0cd07c60f4405e80b100ce018c78e8ffb201605342418417085a3b2c0188da0a3c30f5c1ee90031c9a0f448f383dd017a02c48eb901d090610ac71a80651f221af48f0858d20423fcc2ea91d30cb947868f08992a3df168c8f6c3dd1de547ae37482e688230d6c22180bd0b0214b429584bb09ae10441dd45a380ce3baa2cfc5a30bf6167a8f4c50720a5479e03391e2a3cb061432e51e39fa20f747ee51e1a0da18f276bc14d1dad46ce31891b2a3bb186432f51d7a3ba0f948eb91df80ce403a8eed1d723b701840338e80a0e719b483951d9814610e28ebc3db07b247560308e8a882310442005119833e44628e9c0bb1c7f0cf419746bd817a0184324852b0d792226444863c8157052429b400d8162051c0e38e3e800b003400280aaa16f121c85b4e3f80c6018471f51d1864242328e7c10b0959408e1888788a02b019c03083f89ad30b3c6b44ed580ce0184746858d1d0139367268ed49c8702f403380630a5a390c295501380ca018c0308e5d1e0605347a34ef980ce018c24a84d09dab3b5418680bb065e3fc276cc0611d113b567ed8e4d817a019c031852d0a5618bc721c49d09a138fe76a8e4d1c7e018c03081491c8539360318ed500c2393276aced9029a053c76a4ed99db2052c77c4f9781623e5619081c69f17404c7ca8f8b0b063e5a809d0232026161480a50238b0e163481151cd8cc6472e3c38792a39342848e3c335238b1c3c3ca4dfb864e37ea8e1c6e905c947060f191bf855608f28ddc8d90f6206bc45b51b98cba14248dbc50b074546d6192903aa12b425425351b380ce01942af85a0a363189c4a390b6a35b121c85b85350e6a1d3a8d4c10b1be9002e145800a800f001c10d5099833e42628d3d097066d46960e491a38526086a8d0cef70255467e02080d900f9466e0ec83c8a333117c1e444e989d2436a8cbc05b03462f1a8cac3710c1946460cf80f30292354a8c5d18b0b95382e705863ca277116c1b8840e838b018c03081c502c5418630d86368bd319bc83045e78bce17a489d51878a0a152a8b5c55f0af143ce2bd857900a643ca08cc2dd02320bc28b0c02f2052045c25944df8a26137a8abc32701460a02892c387073200ba234c01508d13ae675c801a9ed70224046820905053ae6044808d057a07ec13f488f83f60bca3f1cfa51d7a09947db401b8036223c3f1401b9152006a334c5b91025006e00d8669102625d62dc89a292d316f44c447fd863a0bb2334c3470cd2449433487fd0642183c8bb87f520761f6a3fec7fd0a1a13dc4a0c08f011613fc27947fd89760d1c05c80b7066214b47e544f789ee250428a895689ef143c28d8974895702e4047808b0bfa14b427b44198a06461a00dc3470832006c25547ed838a0d522f6c5ed0e62129a255c8a9011a25a41248fa28037106400d81a5011e022425587550a7611942df91610b9b142c21a401b817202dc00d808b0b9a1f6e2df91608d43170433044ab8f0240ac2554419868e1f7c35084188843080c2bd44198fda187c19088a90ffa1064244919109fe1fda20cc08f0112022c31d877b0f021b643aa916b0952129c0d281070a76065428587e90842106475c46a18fbe1a84044808b06420654083812920561f6c444c77b0dd20952350c50721f50d1e8bb830d22ae0d1c7b5907b0fbe0c2c18086a10a121f6c3ce82d30fda042c44446a186021f6c185879d05a6187c35087ed2327)) (q (ReplayFast.packedGroup 6 0x3a148f086af081a1ed48998e7d06ee00fc3d98095084e38f2208c34900c2002c083835f1c9e35540328e5d04320bd40c783d1017a02c402b8e7708223a2c1ea8e7d081a095c7428e3d06b604e420b848323a6370a1afc18f0a7e0d240308d5504320bd40c783d1088e0d7c33683450ce9151619d853b0eaa1c32223c0610a820bfc74484c1037a1ee21a4c0611aaa086417a818f0016041c1e880b1028e052472784471cfa0f4c7438349038e15142a1854109720bfc74484c112120ddc08588f1236a20c21a4c349068a070c33ac0bd016240ec241444780c2002c0a48e4f028e355410c82f507a202c40108011088e071c7cb83492371111e1e8800b05ea01840a48e4f1aaa0864174835f06920d1432e435f80c202ec1948e768427018c785413980720204076819b012a031c34d8697222e19e4388821302710bd603091e71ce1095e05e80b1002210b4241911d0cd60ba432e418fa3b6019c8f1825700ce0d7c7de83d1088e1ea412b800b23b6063c03380610d660f4405e80b100220bd48fd8483223a41320c7c675020e0f4403391fb1d9610340a580cf017a02c4033806500ae3e24802828b031e1a2c34691331b2a1a14806440d80420044212840d21ce0e8a342c1a3222119d603380631e39111e8ed806723fd10be118857a86bf0aac0d280671f710bd673491fa84af095c0338f5084af095c0f242778336033434242578176019c031825703363c247878e3f04ae066c0318067033a3c7c6c591db00160184359904b00c6019c0a780cd00660f4405e80b10906105c79083e31e2e01ac216868d1d2244cc04a4257a3b6002c1e880bd01621e5c241825704ee0bd41af850b082e053c066803300ce018435980570cba176c2ea842f07c601ac345868d226602547588ecf1d8e0a2c21284471d9110be0a780331d9a3efc04a9175031d0d7e0838657032d0bd605e80b107a2120c033842d084e10bc70e814f019a00cc03380610d66015c32e85db0baa399414982f507c63fe46d0806a85eb0a4c0a780cd00ce015c8038fbf088e356a13bc06700ca3e2212bced507a202f405887970906105c8ed800b029e0334019806704ae0f8c13b8ecc84af3b541e880bd01621e5c241841723b6002c0a780cd0066019c03282571d4209de718809484af3b541e880bd01621e5c241841723b6002c0a780cd0066019c035868d2266025412b8ec7084a0bd212bc0bb00ca018400f825904ae09dc11e42f5829e0334019806700c6015c035868b0d1a444c8839133012a3a447648ea501da1d9c236828f0cea44b417a9111091e0d7c8d84ed5817a02c41e887970906476c0338e69885a47fa732cffd07c6405a491c06523e51e5e8ed800b029e0334019879712461b0a3cbc53123b6002c0a780cd036919d604281cf0ce9025606380948e9b0bfc49a46bd8a12414a174c0210022140417446b58af2181c25b469180ce019431885a08d0b0534348806a812f09bc04b45a38a421d3435a453d84923fda06dc7330dde0b9a005c00b0a0a036a257c685094d036e06d800b07a202f4058850b0905036e00583d100ce008400885a30a7e476c80583e11ff612bc8db400b83ca018c0058e6907ba3ca41e880db0a7a002c0488e651cd20f5c1ee8ed50fe2143417f8ef31f821af43cb904d029a3d5a76ac0651f2139a600580db0a7a3994286809100ce3bac70e8fe70d7a197405d866f065d1e5e2248057034613043cb80cf05161c44205868b000601aa732c3d1017a02c4241841700ca018c02b8e6907ba48047e08f911e52109421680cf0516068c80c8e651da539a61e880bd0162120c20b806700ca018c02b8fbd1e3a3e248ff80cf03460a2c212842d200a3b2c732d11100621a5c04a400b8a7a036c73283d1017a02c4241806700ca018c03080571cd23a047248e5d0892068c74583d50b0e39f4212842d1d0a38f43b580c90015399606d806700c23a040318e490982019472e8d55043214348eb86bd05fe3a2c2c3892b0b3e175432e476fa1fa381a356d1430d591af632a81850a9114f6030853d1c8214f48f745a380ce475c8fb8eea8a7b036c29e81e500ce168c8f186550a1a0bfc1e880bd0162019c0328063046206142a484830bb2167c35e83dd1f223ca481084c10b1a24aa35ec06700ca018c8ff84251eda3d4478e8f892022401422682930edd168e03380610bb23a0403280670b3e143417f806300c2392472e8ed5098224aa29ec53d03c914fe19e84108a7b14f432886a50bb514f61e880670a7a1ea490292011c3914f6352865c83cb104419e81e48823019c03090631d150cf61ed83dd2039036e1e885a30822036c19e83db07ae1af429f90010a7a3ffa3bbc1cf0eed1af620880db067a1af41ee806723c6474c7f946bd87a20f5c3f8866b0d791fc63d48e128d7b024432e433d8b46104406d866b067a019c04883d1201638741f08ffb0a7e1af219ec41101b61fc4335809100ce018c29e85411fa23c747a88e1d019a0534807865d1cca3f9c19e90d70bbd399603382311eda00d403380651f1201ac34591070bb2404441fc5852349201e147912c8fe3019c80641e580ce47ea06dc4110b46019c03081e51d02018476c80db07a2355474383d31cfa14fc33586bc8f171e2c6dd46bda3ca153229fc021002212bc174c503074507960308e710822) (ReplayFast.packedGroup 6 0x2b32926c5bd1511492e2b18578a03f144c80f52498a36144c67b5247835e48fa922c4670a691ad608f86b4a487141c1cd88faa483146c679523fa0d618ea91ec4fb092e12c48738363247701441d25239820e422291bc56303ea15ea91ac49709f612c2757c63b03c63aba919c6310c1948c62da8c46a45f113c916c45b0bc148ae19b91c5214148a618682c7047547be15591eea44f042c25452258a0a151a8f2c65f23ca14d2911c2bf0769488602983a6a43f16e4528521d859e1dc485d521b8b722b12661c5b7198548662db8ca6a42f11d43d952158216179a909c5bd15c148462dd8b4ca41f16ec660520d8b722b5a89cd1390959482e28a865ea30b0b3c314867e99cf16e46734f41985a336e2dc8a7c996715fc2bd839d1e812abe5578cb30b7a336a557caaf0b6a2aca8bfd17f0bc91ce68c285e489d31d5439c87310c4613a2904d19504e20cd2274c4870a2a13a2903cd490b722b8a902c7331be9480e2dc8c4ea40318bc85951ff94b616e45ac51fd83d242e685c902a8d970b3c36551fb859203028fbd1392351152e23b854aa3cf479c52b91f38b7a2d328f7c1a5067547b631883c3099547a623a85dca3cf16d42dc8a54a3cb11942e085dca3c711948f0c5c10bc5477e15585e0a3b707a48cac2cf05c50dbe1b79194a3b316dc2dc8aa6a3af19942ee51d583c647e28e9c1e905cd46de2dc85b7149932ce2da85b9155d2b4e8db8ad30b7a16ec5524ad395a616fc65951b995be16fc65f51b78b6e16d42dc8aa0a36b295c2df8b20a3470b3c8d15061855609f26c5c5a720c1179e2f38d8aa19b0afc86651b3a1fe34f28d8c5b70b6a32d28d5c7310959468e0f182e2a2eb4594207516f9e2e103a8b2c44f08b6178a8a1c44f081d44b658f85b71699444615f85e4a153145485450ff8b7632fa87ec5b71849437e2dd8b2091a323443ca50cd83fe09f285ec5b51a5142e616782aca16340a4258508f84aa0b941678b60a0c73abc31d50178a0e405a825c2bf0bc140ee089802ea043367c2378438a03f14546764dd98c32376280cc00b11dd405e1cd84b0a01b002c47548b7801622da473c00b11cd402e014802b04be02fc6cf431b82da0c6a802c02b003204aa800d0db03293ff60d283369ff7183c87f4ff9a2f618ea7e0c10b21353efe2f582e29f7b0afc1424fb98c4a19827cbc61f0c713e46083816d03293866285877b0f021b643aa8e189ed711dc794c66b0bb90d262ab861b06913c868478d6c9c13140c3358e088e031c046e84f1f84aa42f46dd4f1786e20d8c2bc4ef38c0e17ec2654eeba122198276ac39122d5362e31d877b0dd21b646c54ed3855a18f2767c6eb21113b1e2af8ec69d9b16d45a84ec98c5e132a763c62d0b353ac611a823705093316289851519893abe8f5877a89d3129c26183d30a690cf619e84e88e4712243918dd089bf122439184de9933348c6a38c991a160ecc287900c9d4b34c42898d1e9d4340bc8504e998a363f2a748c5ef0cb939a618d908f22f1399615e82849c7f02ec0174e25863e3892718d1fd20551cce39986ef2111104616184109b430e7421c48278016209a6cec1ff0afd36660ff857a81b7036c25648d38016234a6cbc5b5185936562da8c729b27334c2da8cd49b2343443304d8ba16212a26adc00b11ce16d446e49958c4a43324b1ceaf1d31025e01d8096925b06f44cd43b58cd60ed23b6c12d0ed905be072816e8ed7017c3b547f1864a258a1d7d057075d025601c80948f67142c8ec41398f0a04e23d4c66d132912ae31784aa8f2f0c74496446d80b611b22d2c0830c92021c6cc90651b2e02146c9917d1b2246ac6ce86010bf216923c2c0bb22dd1d9e1918f6a8e3316fc8b247118d36227a359c2370bc11a6e0418085063516962c685a507551a5e188904e8d0b17f483f4675a3d20e92003c0cf000b0014003458f8a0212ca29fc6270c3a188c6a3433d867a418a274ce8b067b0cf48fd440d80621032081c10309d113ae24b84f0895f186486f865e888f0d846b544118cda178a0edc1db0e311036062878487b71164275852a87631414193903886bf074c1114349a3aa18e20c7c58d2345002e031818f00160d241ee8f288693018c0308e48868b142c0cb42f58912129a12bc3b10f01079685c865e838b066c069840a82731ea412b4057891212ba005c18f0a7e063c02b800b069204e41ee8f570a6200cc13b413980ae063c1a4800b0296150417f81390f7213040f241398016041c02b81c50a820bfc0d2818f06920f7417a81e5098204e470588ba83cb063c1ee901e827313041af405780160d240a5818f05ea015c09c850d09820bfc1af87b88273063c02b81390692002c0a583db05ea041c03180611c9a1f3c0b181a50a721d6438781e50a7e39341e883d70fe20f741ed8091017a02c403284830a1619747c891df0baa264c2c6902083cb06941a28337118904e64b581391c99015e0c780570272163c1a441398a1a130417f892080af0f4405e80b103ca120c20b818f06920f5c3f8800b02960f741ed8091020e019402b863d0f021d549008f91081a095c80c8ed308860d6c09c853a875f018c03384d3017a0eba1d8c7550a750ebe873852a86bf0c4449a4349801603b40c7810707a2018c030834906be393c0b1819b082210fc1d883af08863a1c3e587b90276)))) (q (q (q (ReplayFast.packedGroup 6 0x1449724ed7a16e3b6c76b8e40a62b03b409d50b7a16e39240a78efca16f05240a58e4e9ff72e7c17a8b8c9987330c6a44be39ff62f8a5fac29f04bd2cf659e8ac517ea4b7c68f4cef8cc6091c9248cee8dd71bac1714bb38cc642845d94bed891217b25f2c77b0ef21ba439a8be522f22cdc5968b55216e2c5a5f2cc0d17ca2f5485b8beca62711dc87a5311854e174a1e4c45d079139b65e285ab17792b8e7368ae296572cac55a51198c4a41725e0c4c122312efe5e08513177d480e9018a8a96cf2d942898b66985330a462952fd83b200bc24180bb25f936ae6d591990bc14c3e27f84a302e64c3492fd25f09e94c3627f92e309e2103c0b981d8a6034654452905c986314a461852f58bca4c042ef48618c3221848574b2b97c6339459592df84924b7a62dcc950b6e316a597c1e5215e2cbc7b092f4a4c32c5c85c8b789f1705e40b14c1fa4c23e2c60f50c586c22b7a673cb2d05ea2cfa02bd2710c721dec67385eb218a09ac02b4ce799ce16e46a44ce78c7a1dec36c84a719cd39b66a4824918250f661ec83e51cd94c2e2bd860905d94c262bd86090ac2158c1789307822a00ba97cd2f908c205cc2954adf85b60b7401746e5809a1b922abcadf15b629dc52c8ab50aae1884570c2d10bd916665718ae115ba155c2cc5305816602d42e95303893a4b8a980c45509054bfe2298482a5fb174c2f050d78cd632642ef90d71c0d4bee30c9032965f2cbc58852f988c21a7262ecc970b6e31720f2c61903c94bce28a8cee998b33149794463805e0304231852902e613d296ac66321a20c6208cc11905e20b6c017516196da170c5b54c0b981e170c605495392e2254c2878936a07314248b04c998a0a40e2618cc991a691cfe289873e9853308c614837718614b4e6098e6916b5015e31e92d300ae4b522e6c0a30b991036738840d1d754bde08e82f2a5eb2f3428d8bca976718845d950c58dfa1b6486282f5171a3fdc5f250c5973e3fdc5fb4c5398a631346118c31187e015c86252f3998e146c6664a1f943e289c28d8a20a5e328bc2878a24a5df3f1426d8f38a5db1bd43c84ffb85ea2fd207ec5051ff503ee07d80fd0c194bae08590a8a5d306e406052e78a1610da972d0db03194b8e27f84eea5c32eec5bc85ab17694b7e7909178a5bb0b441678b5ea5b7071c0c6489b9136145444852d99ec236ea96bc4a309e1341630d8d04a5ab3b4c59652d39da62cfa82ac0110042018403383a907ed372622e83f8880b41546e4840520b54b4601192b8a59f40bc7dc52cd8c621672965d14909a14b2600587e48473078c11c52c786c20f2a962c2411e5608ea955c62325554b0e23d83f8a58308d40b150758a3641d295fc3011c594af628690a0a57706942869186a0eb123483a52af86fa4aba95cc013025649b295bc7911f714a060e192808e5b188c396865e972f188c3128b96a56b471433048d191a23ee2959c62d1c294ac605a852ea55f0dec62d4c5786fa0dec62b52ad8a1212ca835c1a520d52c6e2dd8b1a94b716b457f459994b62ada2b3c38f0b31087e2b3821ea55740bc28d8662a553188c09990a10e5b1cb426252a7837648ca952c6d923c94a8e23a90c6a2d319b48b44dd9848e37643c84d4f83d20b3c6a752a183e608040174a5b958e122452d921d14d5484e2da9212a53f0b3c312875ea4670c2c716449f893e1594919529d8b72311294dcad50b7234f2898c5bd0b6a2b7a06bc0d722614a662da8ba4a43b187c90e5297859211fc2f052958e6a1de2949c6250c5633e23a4c0ad0e9214826a7c62b1a9e4652948c2cf02160b92947ca550b722d32906d20d1a7d4a360b681909b4f14246d3528b8622190233dc5130cf54a2685090912329287e2898515143d49862899260a4eb49d427a5287a13e37f66fe82e4a49f055c0ac8190a1470e3c927436f88b60dbc6cf473f8e7e428a39ec50f0a6d1386246850f0e7a1382942c5e504660fd2941c4cf09a2117429540498322064c024812aa06740cc31d5251835e26ea812d25120491fc618287f0a3cb1d443c791e4841b049410682f0a3cb188c28a91e4a5030c34716527f861e1c5293ec04d032941de246850f20ed49ee27f8602a4f3188463851f7821647da93bc50b0c05497e22c840ea4370ddc83347138c62486a10fc21f0b410e0e33887130705486e1e185a082d70c2c0b551b7835e0cea867c61f219e0bd2836d06d0c7546d68da85bf0b6e2aca8dacc9d0b722a62808d1b723692b3692f8acc9b4308142bf40a18a1602846d04d2da436347a67bc2cf0c3e0be20a9c153208d32266448d351a6233dc69683b30b86404293ac4590a5949ce473800b0b721f923d8c00b0f6149c630c861f0c362ed2937c20305e12cbe5978b3f0a1e2cda597c5150a262cba6d4c0af038e36a27f6cf4f1fda14cc7f8526d811602240ca526b838e064a810d021086d49a614a8258a4cf0d8c20752658c324632660ccc10b6e16e45544cc195c216fc66051d9844e190a8dcd1d92371498e28a91cb23b9493e284924ea4c3145461951c7a38e19828cdc5630abe466a92fc5b90b6e2a7a92ec5a10b3a496e22f83c6a4b3471c7dc5257872a45aa92ac2290b3d13960b684e4a4a71c2419d437186e215e239ec73d0e6e41da764c4951d91494639b873ca49f047c25c4caf8b82177a566ccaf0b7e) (ReplayFast.packedGroup 6 0x89c7388fdd1d763f5c7e880c5224d106e64c915b0ede106a08dc32103864c9a074c1d723f2078c065916b071a18cc284827b246e184408d84f301d240e2279c0af265a195497a41d7819618cc284827b246e075c33585df0bca11cc27985790c0e158425b85d3022e02dc71f44f383ae09ec33585e508e6177c0658633246e0e342e980b7017640e20ebc27b246e075c32a931e83af1844065850904f613cc9969273263e192c31990290f0e15fc2bc84b70c1217ec08b81d68f0f1844065850904f613cc99692730c660e3481c4633873e3682279c3210cda427408d85e5038611cc988835084f70b1c15c827b22f647e2231c3431c0d0dfe2ed85d708c509ee13d82b905920b1c065857f0af60e7c303856304460d94189807d047d0d962848e0083eb2f7453a40cb819645ac1bf861106ca492c6d0857f0af2158430084f30bf618240f181f50cd6177c2f2930508e64c4c2e980b701760a940eb8527037a04440c680ff0b2f4b040b2452786264b12279c3210cda326498f437f819615fc13dc2c7215107d607484f3261e4c340e981d90a59074e27f837e83732b8c96940cb819619ac0dc85e50dca11cc2ef827b06ca18440fa9249053210ec19583131c0e090412181d3054a15dc16f85d30a4b165c306443b8642070c6e141f5819619ac0dc85e50dca120423985df0b82141413d83650c224c940de864f0a9214340fa810700a20e8c016856105be15ec30681e30c2e330432f878f0dd20b9c80841f5837a19ac28285490c224c9432781c104f6063404590db018214942e881f4840b14342a441f58c6605140b28163046a01cc2bd86091b5907060088021074506e6164911f0572032c335850504f606e410283a3004e00840fa9249087607042398da4887714142a68549087606320fac66b0a0a06f42a68dd50a9106e6164911f05720b1c065866b04f618448fc857b0c0218242fd8563193236b4111804700a208fc18981bd031a06e47078162837306f4282926b25c9032e62d86110196046c19581b9040a0e8c1b08e0703ea330481985c10b3e089c7e441f58196316c0dc857721e60d94308811b0656381c13d81f505be183410283a306c2009c12e81e309e62fac7e4850d03c6089c11a8527260a17842328cc1237242bc3c087871599149e286832b0a4e4bfc154833d0b8231740f291b88373184408d91f90af6180430485fb0ac636b498f804d008e014432a8243047a065c1898223037202fc1528d0482370c8433692f50bca06fc06e93208197316c13d861105920ae488f811b03c608142bb81f50466089411883a321e60b7c20d802706c20d9c29385810b3e176475d8fdd1fae3f447388fd90196449a293c0e90c6613cc29380c089e733048dc90af1ec61dec5ee86e922f2404208dcc5b0592447c163832b05720aac13d83650c2247e42bd86010c1217ec2b085631b5a088c0238051047e0c4c279913b0bae17648cc932925c6046c0d2833d099630a2279c3130bf60cac1558cc3265e19540ca819702da06940ac8f6909e6108c1e492e289e747d466091b914f242bc279877b04d61bf418c532fa6521774971844f0905330e189832b2002195479193291abe330c08d517b84623fee1968fc898b71934329861118b6177c98f85c123f208148198cc098b73fec62d83a30ac215ec854c2311db540ce13d83a3005a0b7c6d68617206646e276dc32b1f91316e164911f05720aac7fd832b09fe194c00b8019040a011c8fc8223265208fc1898edb0bb2466408d81a502b20cf42698c299fe2316c854917b18513b6e7fd857b0bf613fc8fc832b0ca60d942ee8edb1abe330e0d284cb1fe242a4614917b198542a66888a7922f62d1a7fdc65b0ca60b1c97a80b3037e0cc41a840e9904e403400590b910b901de03b80e899cf18ec3bd86d919ce42e47fd5019a032234c00591bb11b242a446a532d8a1249b408f8da883f3158c0fc857aa65745f42ce92f38ba2097a924c0510255344692492f31a210dfe1bf930f005d4ca697f85dd08c2174a993d15b19314c9633581bd2641341624185e08a7f14fc682532385060a1415b825ea633047c0de8549031a040c2594eeb9dd645e2935c525245e05ec2a4522f8a4a2022916cc0d0b562f527dac26306692f762df85b917b93d8e8578779205e1dec3748a7522f24304529851314a129d653a85b714d93d761318d6c968f16fc2dc8c2695174c8c2b0857a950729dc5458a5905a236dc06d8a830dd52b165ff8b4725be34c22abcab5158a12242ab4a8382da041c5414f179f463ed41328eba94f342bc3c1870f0f020cdc53c4eb392c63e64751826f1eb53aa6057926a9d37023c98c4beb86ca4b8c917916e96bb19542ef44139e2e104c6cf8af388de48b253eca7d1f363acc1348f62950706940c64a7d94fa098c1378ea894fb3a6c1328f5c94f329f453c8a8309d229fa279cbeb236909b613684f308a614b2572c6fd0dd22bcc8ae917915c92bce57990b916b9307e60f8c1aa6470c942bd857f0c1208341d14beba15e1e042dc8bfd17a613a45f552cd8b3e4b34366517b998245ec85752d782e64b5a14ac29504b54c868ad865ca63f4bd498285de8237005408d92e4a63b075412e531b81fe45228add15b03254c661b1802ea62f104c2b083630af93b6e28584ff0af615fc2b0827b0746)) (q (ReplayFast.packedGroup 6 0xf662838566841b0c9410640978192025a1d1c66712590dfe27c922e86df13fc96b434583324262164c0830ced0b062c6877f031d09d60cd931484e709cc13a925285730b0415a80c0855314042a6427b808601f2136c323128509462bc923722490766191865c837303948a941a1853609420b2cdfd066d056639c85dc8237157c21041159dc639c40a58f0a820b144c85040578c22015c1928203261615ec18083050c0e180430485fb0ac2326410682f1020e0454094919b15164b2c28580ff20324c2207fc08b01123aa202bc09b00ae032e19380a303fe3ef202bc09b00ae19ac23b80cb0bca177415585c101fe22dc806800b11de18648e340ff8136142c02b8477083219ac2f282c90cd63692075c089011e10da02bc09b0196015c03bc3131db5015e04d850b00ae0e6c35a4057a4e6026c13d850b246e015c2bc86070c0218242b0807701d600bc0ec809d8116023c34e894080ef015c2bc85610c12181c91b809b019609ec285902101120274017811100ee041409e85790ac245ac1e5857f03c603fc2cc8c310a7e18ec2dc8be51a1234cc2878d2081ff14a419585790ac24084044857f22d648dc12e815924e242bc3bc902f01fe10c423780c105721a847e48227055103fe2bf841304623f2203bc1110af2158428590210afe03fc0bc859680af026c13d9237071601dc303860900ae03ac74d802f01163732075c50b02224b5c0b9810509ea04f4203852c80af01dc04d838b019609ec02b8023016e02e48cd832d0a563bcc05c852b1fe213dc3fa85b91265015e04d80770aee0e2c65981110abe0dcc91b825d0196015c216846f08f24114060852b05723bcc53e859902ca155c53c85c1034a177c32a834480af026c03b8577071632cc088855f0c12181c1b980cb01d60414096813d06560f2c08d8f230b8205942cc8c3100ae4b8491682d31cdd0596294832b0371046e285924f1f9103ae04d80770aee0e2c659855f0bf61824300854f0c0e0dcc065827b0a1648dc308816d01fe068421a818102f21974195811104ba03ac29483cb02ca058c08d86b30b823da40dc859904e209ac7cd41b9a5f60562075c0eb055617846d592f909a903ae0dc80eb1776348c6748d4716b618a41678bec81d7480c2ab80eb066906e6938863b0ef61e0c37e870f03720cd462941b9866a06e43c583d903c906e65b3915d177d068607f811101360e2c1b980cb0a1648dc30884290826419482d837f06de0aac15c84d5032e0cb40d2822303420cec383902f09e630c45cb8cef191106866298c1f1f9208dc19e4077813648dc12e80cb0a1618442bd807701160224047843504da068432a81e306e61e1c0dc81072246418c17386190dda46ac48e41b983c60dcc09f81b90c3242bc3bc902f073a08cc1188166873b1a842ef41b99102187c67341a18116023c13680b7065a381c0448023028e40040c985db02b605740448f17081905666888ff082030ae42e885e081d71c2438386fd0db240bc5f18bb3063209247524077813609ec91b838b005e15ec12e80cb0c22056432a80eb094605cc6e68429084a101c8bf807681d71954075841706fe040429481b9073a3e8c7ed8fd71e7611140d084db02e21afc339840108060d6c2d98fd124b63f7a1cec52903c60dcc118832b0bca177c23784791ad6170406085d11fe20e74618853f19cd0e7697d8d108373044407f817b0b2d04061bf81e306e60404088813d0836128494141018942193c32a850b02da060408084350c1a11bc23c861701820ae42ef81b90b824bec5958a83158a1cfc59e437f884a367c22d8f2282b3026c13d9237071600bc088850b02b2128c0b98dcd085206520acc09b04f648dc1c5802f0af60974065850b0c220dfc1d181110a160cac703865d073a06540c8842d0a4e05647e445278656106c7e4832b0a52078c1188227046a17847f885c124b60cf492e852724c230c2293cb2f1a21106e2fe85ff02090e7608880ff0836059c0b28229046605e41ce441b8462089c11a8f8b07390e8e088842908260654119823101fe059a1bfc09b04f648dc1c5802f0af6032c308837f005e04f425083a308de14ac82343d9a2c2457473643a384ba0e8c285843507b2106a279d2711ff1106e09e811102c90e8e285832b1c0e19740888231044e08d41ce83a307b304f4250811102f204142ff9282874704f40888162873b142c21a819708de175415492e886ff128408881e301360e2c1b980cb0a160ff42148413084a419482d8195032e0aac15c82330462132c196816d034a185c1bf839d16561c8c63f439d8c763fe4572877a8373339c0dc437f9fe60f647e3427b873a368203bc08f01824ba416480768197142c30883210cda0b1c84e903d0cba17942bc842d0736456c70381bb25a205ba04dd2370c22032c19381ff057e43348fc857f0af60a1404686010c1217ec2b0804d013632646d692fd003a40e206cc0d90149075e2b0838d0af1046e16482b906fd03a62bf857b0ac20e8a065d2370c22032c13d85090c66075c8b591f9071a078c074866b0bbe17942e085cf0ba21204989916f263201f408d841b09e606142a4850d0ede40e403285268edf1dbc3c3c84d102622bc96f89a28edf079466044f38c6645ac1c6866b0bca1204989807d0abe47e42c0850920a6163c6b585fd0b42) (ReplayFast.packedGroup 6 0x6bc19d82ab06260034083823920c5104e27f8617042618ec3bd86fd00e214342fe806700c613c40b684130a46134c4484413800601c431a80bb09220c4c1948412892301c410986170922155c167918d020e243a2abc18f0a1a13dc28a887e89ef019c03184d310cd124630b8e0c842701c4109884e8827019c0318f0709823f0a109c50d031e019c031851509a620c2038c18f0c2e18ec3c087550016084c031806100e2209c42e82cf231a041c3a98536839b03b424884c480e3063c30b863b0f021d54038877b0db2084c2fe81cd09ee0d9441741cd831e185c03885fd042618ec3c0875506ca1dec36c806700c2104c0e688628827185c2ab863b0ef61ba48ca81e30f061c3c03280610825155e0388213031e000c30b85fd0aae0d9445c4557916e18ec3c087550ef61b6427bc06700c2073683383f30a6901c6001807121962322038c0bb0006084c19786170c761e0c38787790de2002c0a38061219621fc42782cf05f639dc8c680ed066e073487b8070882746fc19a4213a196084a160c44b03920b02109c003031e185c46492470fa5000e2098597017a000c296821309ee018c030801d002204ac7788f271d12052c2ab87d28b2f02f4001852d04260c2c7ed45678dfa148a2abc617219112a607a80ed095114fe00588d50df223c429f9239096914fe00588d5072a159a291c2d1062d084e10981a30a46063c27b80030c2e17f4241853f126e002c214889b05a2155c224918d020e042c27f8909096e0e3c2bbc39511e2159e2dd89268aaf0b4426b8617028e18ec8c6877b01da4c5437e86af0d7205c48ae88668a7f084c25e818f0a2a13dc00184830a46185c2fd85fd001640b4214877b0dd21b6445882d122f209543b881e3020e13fc2b3891920ce0dcc2b6857d1315084e291818f09ee000c2fe84830a7e145400584290426155c18584488aaf40b43bd86d90dd246a448c84fb0aae041c2b3c4b7071e0e5448285bb1315155e12a88b08a7f000c27b852310ce0b3c7374527890e130a291c4f7031e000c4188dd9109d13de001841312f624d448a818f135206cc243806700c213dc3c787930db21d5427484a70a6a23ac1f9c37308ca0fca27bc6170cc5128e0b6915c8907063c4a985150a26247a224c7d30a2a1ee2214c8d50a2a23ba209c5ef0f0a19b48e841b39352145449a406d8dfa0c52001c00300da18bc05e900d1afe0bfc47f852b246a0e5409dc5bb130901b60018631017a002c03688e11afe0bfc47c852b246a0e542dd897880db17f4001806d036604ec28384b08277000c036800b027602f40588483119e16fc3f283af8cda0b0c2f241b3827618bc2f781b30042004402b83a48367002c3c2839b0a0e23742de8e250fc904ee05e8d7f05fe0ebc2958107246a0e5409d82cf036623dc85f8d8a836713ec2f787850b7616fc71288008277217c2dd887080db02f417f852b246a209c6bf8395105216ec41d40038c5e0bfc28680031092432c4274003831e01b409d82ff0a1a12ec199861700c601840d9923f001639c40018f0a83670bfc286830b21961f4a0b4c1a5247d04ee0c7806d05fe143430b806300c200740088147025618ec8358ed680db18c43178993122a01b409d87cf0216104a09dc06300c206ec0b1406d80c6018400e8011025606ec1858168800703340cd81b30d86451488b806d000604ea209c9a90176019c03288ab066209543738edf1dca40bc2c6910e831f21bc0c7892100ce0194030800b11b210a41fc841308ea08f4224883704060bac1d790548893078c25190b912d510a603280610482104e15f87f900162364033806107f211d42df88f4831f063c4b084a312d6019c032859f0b824bec4b843499f724bb4834418f894625ac4378429031e20dc167800b11b211244ad841306922592224c4a312d61874214886f031e20dc167806500c244fc0f181e9047a0afc3fc418f831e21bc09987c300ca0184182823f040607ec4ad85bd0ff110a60c7886f02661f0c251896b00ca01842d3895b085220dc1018305047d10a643784a312d616ac46c85a712b6104c25d861d059e18ec3bd87790db210a42a7867e8827121c246890d082624f20e6c0cf019a0ce20c7c06700c63c74109818f060a20dc43782cf094639bc4b5418f8426002c27b84a312d6187403180610f86392429390b71dfa3b5c06681cd06020bac460886f1dfe40b40d381c9006a1de4037902f0e6a04a4345890d220e1d14243909b031e13147dc84490a4507360318061094625ac3e18e4909ee084c2938efd019a42dc005861d106e463483181cd006a01bc3458971220e063c97d452780c602c40e383411e2113de03180651e0513ce27d865c89ab38bc03744a380ca018c2518f031c9a143417f89210946019c03284c11f11128e43784a31c9a143403382ff1242130409987c306223f42251c0bb00c6128c3e1927f065e3c42251c4a3106e0c1c03280610482019c0318f0d1e12161c4b0862d0836175c32144a390de128c18681470162071c43782cf0176018c0308971065e189482e8e451df61bcc0a791c289470194030823f03c625c422dc6252601111616982f8886f19b416185de885324842bc8373072a419c4864421a1c61dea20dc06700ca167a209c395246909d60a48274881b028c9734403864a4bda200c31d257d))) (q (q (ReplayFast.packedGroup 6 0x14544ec4043808604aa247c0df038d115e22b8369079d10f622684410a690bf602d805d05f9107e18f82bd04f9105614c85e48783445c33c848f26290ef618591688733055c08dc0f7028103ee08591c280df107c553806f1536187408d8a4d01f62a342d685ab15422a8c8fc81e30d96297a0e9c509097103ee07d89b514be01bc54d813302362934167841f1cde2a9a0b4c2a506bd03ee0378a9b083e2a9c07d807b0aae2a7c8168779205e091c55440fb8236293407d841f154e297c1ca8aa10ade42e209ed2ab0ef240b207dc37301f62a62088c053082a083a07dc06f1536107c5538429155103460dd8321246501be20f8aa700de18c455185a7154217ec2bd81e314be185c08d86cb149901be037811b083e2a9c54685ad01362a82037c41f154e1f9c3f485d71546169c30d8aa1246e159c1e083bd00de01ec07d8a9f01a204f489284a1022104f603d85791b42181c0178111827a133c0b1850d02d103460378567077a107c55385d71546169c55092370fce1fa40688a990c6640ea07dc66b08f60ed48bf91fa81a301bc2b383bd083e2a9c2eb8aa30b4e2a8491b87e70fd203446d08111005d0346037841f154e175c55185a71542041c91b87e70fd20dcc89284a1027a133c2868aa5095a1cac817853f155101be2b383bd0782107c55385d71546186c2d38aa10c2248dc08d8a4d0fce1fa44da85db1532042c3278373073244941f5821900de03ec2a781d3153a29b42448ae080df0fac8228ee31c823bbc0378edd04621794336831280df03441e8803500de45bc34a8eed0e5210f4235464f823629344da85db1532042c20f8aa71d5e15fa2edc11b149a107c5538495072a15fc25a81e3020e418a2b3c41f154e175c55185a7154248dc08d87e70fd2159c4da85db153212541ca863309a212d407b91a08acf01ec1fb91250942159a2edc11b149a042c20f85e7154d175e569841f154e046c52691f903c642e452f441f883e2a6c7138a9f0f12046c5268311061a26d452f8a7b059e4a1c083810b0d7a2a6220fc789023629342eb8a99062226d452f810b0c56107a2ebc789023629342eb8a9f0cce41fc2fe86170b1e297c083841f859e0c444da8133083d175e3c4811b149a2aa452f82cf062226d42ccc1330229046e08d8aa70cca046c5538597860e413a210c3070406108417686551b4615ea210c6090af5046e52f811b1546169c2d58aa1151a412491b837307320e1c1ca8a9908422a6c3f3902b0ef61b6417a81d315391086210902a8afb11ec79445778b3e0fb41204567827a134208dc11b15a515962b283c50b41155e23d83fa8a7f186c2e1865e8a43448433144eb8c9249ea241c12921cd112629081710d721d1a1c9c2c70cda47e42f285df0afe11542e99305054a08ec11e830b008e0fbc03e41d5863e0b0c3368350836f11d40db91570f66028c1938393050a07540174429884242ba209c58d0b0a3f4a003c28b000d0bfe3128fa12141084e8d891b282eb05d422884ca8133110c02f8087033e1a7c8998098836701648ce419981de06640b841778ace1c220a5c4fb09d504ee1908613211904563118fa1048d007605e852d031e007409d806300c2059c08a84491fb504ee0c7813b029642bc3bc902f048e052c09d8619003a20c4865848321ce24240bb87b90216084a0bbd0af0f061c3c031806102c606940dd83371175052e09d801d017a14b40318061029620c449a8e4d0906439c48483110f723b5c05887b9038e042c1a08ee68297063c03180610a2a393476c8f271de2052c3e78163034a379a09dc01d00c60184427813b02c606940bb8311135105de00588ef126e063c0338061205a1dec3c086d90eaa14dc24190e707e6246209dc937031e02c403180610fa63b5c0d281c7061a26a4816877b0f021b643aa91a91232439c2418536803b000c083801d109e04ec85989a8827724dc30e842b11610076083818f0276007428a8e4d0a2a432c3978914803b0074008813b0256063c0838003106224240bb85e7251606ca0bbce4d0bce24d209dc13b090639340bb82fe842710ac44841778276120c86580bd0a5a3934031811f0f9e3c9c099887a827702f4296849709f613c410984131db204ec0318f2706ca05dc29f87a08277125c91a8429027514fe0a68f548277393480686f9072a04ec47f44299db2188c24b84fb09e20d940318f27020e05dc7aa814d0d55104e72682ff820e20c449a889105a24992109c18f0a2a125c91a800b08521be42bb400da1220952001c003001a084c17f8e4d10920194030887b135247248e0928885ff000c00680bb00ce019428682ff0e9a18b4317832f12563f9c7c185871fe50bfe17f800d031e12ec0d942ff831e1454001800d0426019c032862d13320bfc1888fdd1fa2161c7bc42ff831e145443f84bb0162018c0e38449035e04cc77e4213831e2314726862f042508e628a88ba80e30bfc45d400d80060034038850d031e0bfc109c8bb0a2a2322006c0710a1a063c30b85fb0bfa084c31d877b0dd21b64248800d0a1e13dc8ca853f03c6242417a83730ae615f4493400d882601c40c78213001a08e430b863b0f061c3c031806110d60b3c8c681071ffa058a1f9d06707e614ea248c50d05fd08e63df85130fa5003630b818f042618ec3c1870f0c6a000c0328061028e) (ReplayFast.packedGroup 6 0x16602c87bf016e022c1978f3882573cf42c38f3080b31efc011831100b2233405b832d0172190431784ab0a5e22f474c88be80b302dc01187bf06220cb405c80590256190431784ab0a5e20cc74c88348257008c03480b70f7e0c4419680b9011e0094320862d0c5e12ac11185d30a5e090411f82ab03c604ac2ed8d691fd2136c436412b9ad221da02cc02306221efc05b832d116a0164047808900fe023409f8fc51f863c1c7cf8eb707ba110c1ad819f01e6031401884d5049606ca011c7bf016e02240118013011607b40c6810702560ca489483471d9209340b2888110a61f5c49c88b505a60954315813302a905960b2802322921eb442b88950d3a22620b2c023229205943d287c10f4e1eec12a851b1d421b9a0b2c2b9103a21b443481650a36053478942b9857220d434e88328573189412a81650dce0534378905c849b20943d7885b110a23341688255114a44a4312834705f63b2409988bc83db1efc3078091017202dc0578023004a071c71386670a0a0504126907f0bfa18b425582230a5e151c0f682b90b1e0614826416585a2059215cc013004604ac95c832705721e742dc87cc857302dc05c85d3011e02346d982b91321165e2c285871052053478743bb80b2023c044807f011a022c7b78f311d3e3e047808f7f1eb2072c062803101e60f741ad84d48573161c7f341ed8c5a18bc7c280b70172174c0f6899d128a146c49741ed811e023404c85db1f26022c2c185b31e66136c4a540c7913209244a54099813216142c18f7081333ebc2c38f72807700ec04c80c703da08cc8fc41ed83da47e41188e6a818f165c00d803b0132031c05c80b70ba6175c1dd82b88b2f0afc04c40c7846608dc163857b0bf6190405b8329004a088c3508996813300ec0638098849b02dc19740c7816e022419487230035026601d808f011201fc046808b018e165c3cc89a3027e22bc7398e4b1cc238ec73a8e671c8a093412480c90886067c0798099015a0ffc88681708b2f00ec05c80b70b2e174c33285de8baf02dc05c85d3004a088c2eb88308b2f19942cb43bb877626442ebc5870bad165e2af862d0b4247648fc452b847a47e411140c78a5619a434b859704c21acc21086b92246078c0638db68d7302240468eb2818f189404781e3046a08a494493011f863f1435080c68d670224046887904923a8c7cc826f1eb608d47cf45978cd2165c24787de8b2f199434b813f091e1acc25585970c851ace057808f0026022c1a387f70d6601f418892ef1f951ace03d863f0f3a1fd434ec1330a363c4a34bc8810d2e123c40b4697934e022404682491fee3a8c7cc86ff04de0b2c7ad91950406214a334c665016e00942cb86430c5a088c35088a28b2f08d4877452b934619a4247c089011a208201dc48f0075006e05b801a891f123c41b401b80360ca2247c6650d2e19942cb8665209e004c057807d004608dc186848f008642cc28485fd0a5612c2247c013015e01f4044808b031a0ed4247452b85be0fbc35944f58eca1b4a255c08f011617f425584f909e900ee01d852b1d01175e05b80b90ba602dc0128223011e396c04685d71cbe160c4c8452b8a56161c4be85870b6a2642295c0b7004a088c72e43bb816e02e404685d30a560eea2ebce550b66397a295ce610b6639ea1ddc08f1ce900ee01d81ed816e0cc201dce81007604fc0f64347817214ac713852e83db1604047808b1cea392c0f68e45018e39e20f6c62d1c2a023c05c8e0701161a7429686530c7d031e0cf80f309b61dac38b86b902e100ee73589ad0b023a0443e8625011e022403f808d01160d1c4638e3b1cea392c73084430076213418982cf028e07b40f186eb1ad24a2498080c705122f020f6c03b011a02247288d8d0bad00ee0478e7506b6110c0468e61011238ec43e82e1060a04fc3e88e4502660eec38b871b0d8e43c44038e57044e08ac72889630076072c0f64837934616d44c448319d06161472c42df817202dc36d85d285730234731808f1cfe3a0c2d989a31d8e264215ac655222105ce016802b05bd039e19380a302e600bc073918f22ad039e15a82b9080e13bc0738434905f0c8c0fd827c90534ad419b47f98c4604cc19a86730e151fa606f8f2a8f87022c06047bfa0f6006a3d0c6510bc907460e481d105c51e1e30f913d23291dfe2dd8a108edf0afc6a54753838615223a6d1e10cbd1d1e21683a08beb15448c241bb8ca2177a0bac7470bde17d40ba80c082d706ec0b547478bde17d4031806709a106860d085dc8e8b17440dc473f8ba2177a39cca1f25e228d2397c30122d11cae7fb8335048a4182394c613064e4232362c0170d891c8e0ff8df8834311840d046cb847608f403d83128d7f2a1c6258249178913ce02c805b00be391a04ac6130c9213ca049c51323b900e601c80c7012616fc04a40d98a1242c2020c04101b11ad602590f48d5f014425846ab8dc60aca350cfc30b0e3dd234fc631043e159401746958542097a345c451079919de16c8ff68ce71bd439b82fb098f17ac263464f8bb63e34803858d2035176e2ed8f870b063e3a2edc5870b0a40222ebc989102607a442645678a021522158c26505120ac2002c5870009111e1f48446889f113c933453f802a14fa2abc08501063a5229fc02b07490d9e016802b05be0d9a250c9cf139a)) (q (ReplayFast.packedGroup 6 0x6842f246d7810a1b5a0a9c54702a61522071c0e3038d03de26880f725951f363248ddc8f8318bc94547bb8546088a3d7c5b515291eb6286814a82af125482984b100a20e94015836109a2055c8a447a7a12e0be23d2c2d30ee11e7617f878f0f2a1ba437e870f04aa0cdc8c883168f333d848574777857619b426a4773833606d23b5c66501311d961c8857e8e73019c862472380a240141d3436b86d60f1a38dcb130e332c241be8b0a8e2f2f3c0d78bbc8da716ec2db8d3e8d8f0c7c04a46b99a2234d2201c30508051ace33590368d4319ac48846998b7616d4654469783fa3ef2128c251246e387c8928da08c2f46548488fb88b370c748534595864e0642255cd1906b716d4690434f89563ad474e82631d590a3e3378321069d07b6147835a83b318540ec41358bf6409a079c0f30b2a18c430b85ff0bfa04d40f68be68a4b328c2dd8cf283db14240f690af0ef61ba48bc8dd3166107b628481e3027a2cc42598107085504f61928e02826b03cc2fe81351dee2ff409a80f30c5a14942da8bf8826b03cc0f685950c6217f4334813506ca142439c90a10f1e1ba42598107025209544e7413581e617f428485950d2e07b2079c1ed0b2a17f409e84ff01e61a5c5ef40f3827a17f42ca813503da03cc34c85fb0b351a6627f8bf90d2f42bc865877b0a1a1bf425184f0827b04d407985950d2e04f468646978b2a42bc3bc902f026a07b428386970a36430234bcac117de1dec37e8ff70492343a09ac63101e633cc67a85070b722aea079c617217607b42ca86310c2e1bf42de86970d3a0b4c0798487215e218486592fb0ee21de409b81350a36154c2aa86f105f20a4c7fb915d04a61a640b840f383da165434e82d30c6216f434b86fd0bfa2aec3508ceb09fe1acc0a3915d02da13c4079850d05fd03ce3b980f31aa51ace31881ed0b2a0b4c510886121964bec098812f089a11248ae46a18db20bd41b9837b06fa31b490b8ca28d3b16d45fe46978c2e331c34b8ccd198a1a7450b902d252a41d234ec48d0bfe42843c887f1164a4a7c2a98cd48d2f331c37e85fd09fe2f7c3348a170d2e2c94291816d24ea13c234bc5ff0fe119a6169813310c1193e8ae816d2082432a2edd0af0f064bec38785c123be0cd20f6c1ed0bb5166e2bc842986e610a20f6c62d00ae16540f68dbb0ef61b643188b910bf617f476a8b7b0b362e142848dfe83db18b42fe864f0a1207b45d08dff00ad07b60f685d78b762dea0f6c64f0c622e442fe85d7174216b45b98475071e12d43d9902d020e04a43bd8ae903da47aa327c631172216542fd8b85215e1dec36c859b16f6175c2edd2991741175e31685b39daa015a2cdc487094e0dcc1be8579174116562cd8b49064a16543188cf90c2e17fc31d877b0db249bc08381291bea335a2cdcba7059e185c2ca863b0ef61ba48ea82e28b2f0b3c07d877b2059165669585b51a6514961ca805687130e2425a450783fe47e226dc061207113561908350895712ac7ce82691ec912ae13782651ebd109e21390f50032450a247c43f07a63532227c5950a4910ce00c807c884b077412f43e988be0f3a1ddc58704350d6e0428776868f1094227432da086148a194c329137a16fc50643298b7a0bae2dd89b485730afc417424da0562eba125c5bb154d08ae1b183a683db2ba453181e917410556070827a816f2c4412a8bce813b188c93c40598b7a297201dc48700474a94253401b8046006c31a80570046027402c848f00750166011809d016d008e02c802302a9059628290e482ab16d42de880e827f04a409f4023803601642d680230b6a23a2011c059004611d42dd85b511f9016602c88030b72260209fc3250a1249b2095c11d24d9031e81590811fed0236044808d20a1027623a809c816f0afc01dc7db0e3201ba018c66d1059006e0638031007602dc063801b0172009c09583c7092a405c41b412b8a0e0fa407540b78a0e023c0448434813b023c0448391086500ee06389a3016e04ac04e84fd0075027632480b9013904ae4d1896f135a253c01d89170912144c04780890a1610d4075846506e64252063c01b0172009c36d9201079d0316329865501fd02de00d80b9004e02dc71392b3079d02de20c803081330afc2ef403b8b6e240a018c9030b6e268a011c2bf056a44aa00dc01b004602dc01282231d720ca401888af11460c1c350403180463ae400d803b00d200c44638099118500c600d80b7004a088c011813f007601a419983290062026443e8629018a0c143e880c70776165c4d640c780460c1401d8069015e0224045820305d626242d488ed25864b6a062c0b70046006c0128223007601a411f820303f6055204cc0b70652009411180b9011e02340458307047e07ec09586650c8618bc255852f0ba6193c04c8fe909b6031c3fb4031816e008c199832900360094111803b00d2265c183823f006207ec40582491321006e011801b060e1912018c089011a00c200dc581004600ec044808d115e05942cf81b303da204c00d89a3049200c67518031018a023c0468fa91b8a3e9a0f6c089011a07ec136822b04fd06ce2ff86090b3505960118089011a414443e88af102617044d189ad04923fdc8688fb88047008c02cc2bf064e44aa011c03b00460164409415592d2204a02cc03b12ea008e02c83110045) (ReplayFast.packedGroup 6 0x2b4a442cc8d0b722a4a440c2d305a22ba243fc39520fe194c47d487d8cca43ba43cc32704f921de8be827c8e371c6c5938377163d1be633685de8c3b187437c4871810a02040438ea68d2706f428285948bc719942f143bb8646223a0e4c1c9077500de0678693006d104e9208d2a8417184c6c740cda05640c47dc406b9fc2104c7bd4033806603340a7806a83f3082c0fc912490df182c24c849b254204f222cc45921ba00ac6df424b849632d42df8ad4849716f4125486da2624a6a32ac5bd0b7601ba04cc655013105de0b681768f4f1e9c19b4869a26a457a368c6fb22b9025e04b911b0da11b5e2db8b1e8a23034c36b42758a26432a0bbc177066d06d6169902b1dc239bc3bd87830292067407682750dfa1c3c88b8ff722ba0cd436180850512464406981c50a2206d242fcecf211206943738549205e4af242dc65b0caa114486c4857866e42ac6dd420b841615e2429cc050b6a303a423c5b5007d082e70f820b0afd211603383f9116d210e0f881fd005d210624a88a0906f06941024835a186457a40ed0c121a2148a129c5b104a51fe662485b518a11e76169879d21411f460018ef8801b0034860475383c636da38fc6090bfe181430581dd26551be630f861917311b1e2da8c868243344469141138226048401746a9835e026a158c6232415032606482b0899700a4265413f827e4cb2351c66f0ea519c633686c68acb18c42b245a389f6385a2abc0810aad0d0e07287850d46006c1a191511bd91106192930881af110406b45358c5a1672265c015261d13162829318894f188c83a439d8cca47a216bcc6b1902145463c429f8b464c52027c04f2159097e1f6815582be05520dbc04f005e440c107838d01b1039e1c88430807f039c583829f16ae2d6401f809b866e42ac857403f853e2d5c5ac803f073a1e2c5ac829f16ae00fc1ce8dbb0ef61bf441a809b168a06dc5a680e7160e06a40d888410a2e144c59d849d09fe13c42de8afb02da0c5c18c903505ae0a4436b403f96b2097c14f8b5701ce026c5a28b350a2a00fa1cec09b168a039c58381af13aa06dc5a6829f16ae16b458a807b0b4e2d4c41a825f16520f0c8f683f7093a0dcc57790cf1675097e04d8b4501ce2c1c0d789d521262cd40db8b4d04be2c5485190de84bf026c5a28b590a2a039c58381af13aa0a7c1ce41b781ce2c1c04d8b45035e275414f81b71652142408f907900ad06de12f8b3501362d14073829f16ae12940db803e84bf129c5a984c50ef240bc04d8b4501ce2c1c0d789d521262ca429a86d90dfa0a7c5ab8b59106a132c5778105167613fc12f44cb890a181c4c744a781362d140738b07035e27548498b290a6a1b6414f8b5722d618c441a805706e60f0c2538485099514d614f8b570ef62072262c29f16ae186c31d415782ae1c7a14fc665053d123e28a91cc853f18fc59a80e7160e026c5a2829f035e1fe2204c6f90bfa42ca14fc09b168a37cc5ac425f89e2128c57d4115886e1f441d740e781362d1408a80e7166a06de28a8b5881cf045428683210cda026c5a28843108e2d642898b3b0c92127498184ff06de13c47088b4d091e295c16186c722ca2ca42dd8b210146455c20480e71cca06dc00b8053162a097c1bd829f1fc5123e70891f2822b045441b8b34839b18d402b411581362bec1908b45254e2bbc4ea8b59021f04cc08a403f96522cd4243861d01362d144208845160e18ec91f877b0ef21e040d786d90de21cd43aa8df520ce131426181cd0a6a00fc1ac810f0d5244148898671091e11b410a82d505f120d62868b590c3220d2427c47f10770fec6a883f8812b0c843368094906b20d404d883b168a27545ac8aef02662bec08ac2d3022921361938602873b026c5a28b57205a1e043aa8b5907a2015c5a684e91652047c04d8b45248a2c8429b81a50b7a0e7241dc83516b220ec8118b569077026c6ec8b44906b20d44ea8b350f822d5c41a89d51076295c2de9011169a18d404d8b4516b247342328057072238e241dc09b168a2d6415f90af03ca1e042e087551c36178241acb35106a20de3368b5901362d148418b57215e07943c085c10eaa422a41ac09b168a2c1c0d78b5924562bba419c2d322b120c63118335238a198a417c38509612096282907c9043041c9464817872236723a9c5050ea5202e1888646873b37ec52b409b873a026c5ab439d873a1fe681189d4873b0e74583881716ae0c84940439d90422d4c04d8b5716b218844058b150cd6389c59a83b315de04cc3fc867305561e441ce409b81362c84405863500ae4842410c581101620849598b5690432d6458a8841108a18d430c90cb25f6015c31d844d169a1e0c2d6870f1c160cd40d581a7051a462a04dc09b1c1120768578b58902f18d4405809b00ae070c5a6854b21bd202e23d809b0fef19ac91246a18c261a822a5c66b0a06152a04dc7f708f611dc590880b013648423fbc5050cd6210c42387f6901f0e6c8b5480b9c4e1b6c59a866b102e2c543be880b169a43bc3c4880f08e6207411885de903b1b6c5a983b326223f9a407c80f23ad205e335847b0bba203e2308158901719ac42188470b762c8428184770fef06842a647f5863e19b46f044d18c6213423efc5b524991f5e0ff91f904f243320c5c18b03b11f4622a831f22d238b40728c088343))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33404d81b5033a11342e281ab21361d221e2d31b09a613341e284228a8b1354648452b864e1396051850b032513562da8c9689a32dd42da8b76898b04cc16984c522b112968179141094a4282262c6f305fe1bf4252c50d22ba05b40a542c981a60b221b2c66f03861352173c66f0fd907b61698619019a40ac770877b0ef21e0c4ca819d0dfa1bc4387844d1fee0be419a80d303d909de038878a840f142c1734035806a09da030cff51fc63e0c7b480611fcd05367888e77029a3d3a0fbc1dd04b9045618581148247048c2cd401f864612dc00f849b0932081c0fb802e831b041c0c64283835e469c41941d3a47a168a0c6cdfb23de13da081c3270505013628484c506ca047c0de81d30a9a1524026842d02060632027c5b51841000e001804e8923000c43744418006210a089c003022507e600181f88343000c0d04115800604520dbc003036d10ae00187768837000c70f40d980060362207c0030d3d103600187448373000c0dc425180060942203c00308810fce00190388777000c56f4119800604621d2c00322490e6e0018dc086b3000c6b842bb80060aea19dc00320b1030600180c0805f000c017432f800640a211cc5bb04710c2619a82450556455a174c5bb17910b9e19380a3081a06541fe84e485ab16d463e42c5910a0b062de87ae856f2f442da8bd283830c0418e82bd03f60702141c0a30505095e0d78465017908e62da8c58838f16d464a41c18776090c0ad8354831f2de48fe8a9682bb319c9578c8e817b429429d406580060494983400b8006028c27b82b7058a142c0ca87c308de173420393230052436a001c00312f6002a030c3590581002e00182c700160184184869080c3000c032806106020902005c0bd201a0194030823d0006002c42e8301104e04f60f190b8817b01940308240817719bc190912e8163042c21540718a1a1a8a033c2d50ee1007e00f82f080c738542fe858e803f182c25b401d859e18947dc878f0f22234437486f50be20bea008c1fb0279001e0d785388007004400f82390016019c0308003003a23bc4cc87d307ee0fe4184841b0bb20d1c003401d8022002c00e8309201a2384032806700c50076008800b00ce019400e900d11c2018e2cf80218b824bea00ec18f0022007c05e806700ca018c030802107f2119423a801d0b3e103c2e085d9000e1f3c1f984d124c61ee2003c01f0162071c0c78011001601c40d7806700c2404c7278f511ea63d2c2218006803b01c400f87cb132606bc12b90ae8007002c36d88e10612000a008c0bb0022199483f832f0c5e007c11c800b00ce0194031800306121ec442e88d502663c0478785871e290046008800b11d60c2400e4139859e47da00ec01f0162071c0c7807100ce01943e781af02b9000e85983070005004630d90bb0022007c00586e90db2007419d87b111ba15e42bf81c12092181c0f1882711420b9c08588d2803b00441b9861b003e019c030801d0f621f1c1fc8309072a11940c787b520ce41b424887b8803b186c00f80710162019c00e82e90612063c0e381af0272404a174c00b0f0a2374469839b119e070435083270b7e4b220e0c01f001602c403380652376071c0aecf4702733d442c38f56803b0dcc038800b094a18ec00e866b0612070417484771c12153428681a502ba23ba00ec01f0162018c03081c7216e12b2008c011027200720b1cfb51fed007619d8544802316ec6c587810eaa1dec3ad85510b4e15a400e83730aea16f40f1801100ce01840b183f88023002c0108011074a1f9415f84f6803b002c19d88cf0b7a1f943d9801f0016119423b818f2376007424885388677019c03083f68273169c2a88d8b0ef61d6c1b985750b7616f42da81e30016019c030813907f2239a09cc1630fca04e41918fbc82c7058c23a87e6831b064488e818c82bb1de43c1902f0e1e0cec155874c803f057405d8061003e356c33b81ff057e14aa33bc15d24e515162da88e682bb08e4182815d04620ed434843f38c0e17f403380650b4105760b2815d06ca182c09e869082bb05740b1c2bf124505760b183f302ba1514038888b0cee092448945458fd6047c851850920f21f9c2dd880089ef0c9c6ba43f38556248a0b1c15d07e6187c31a8165031e18ec3c0875502c6069429d846520290fce0ae83f302c601c411c81a507e613dc155815d00ca0c1442486cb059e078c37544f780e2019c03084f7034a06f41fc818f08ca151227bc3f302ba058e033806300c2058c1fc83f7020e11d41b984f711fe16dc4cf46918006019c031801d1c86134a27bc76909590fce188823882bb0574184c06700c24b0a0aec15d00c601840b181070612047c4314309861208e46fa87310f0240b4188887a86130574031806110ce13dc28681631c9a041c43d830910c6179c08e88188613048c3e8415d831e019c03181a502ba219c27b91f50a1a393443d923f0c361a4443a415d847205740d2818f09760fcc43d830900390fce0338061205a1dec3c086d90eaa1cf443590e707e6218a11cc0bb1ff501c64648845031e08e44628071101908e60c7920104723932038c4650c3241b4286851500e1211645b847b101b0184422479780a249f22cdc30b0f2e166c75c83bb05ba223c950880d100216e44bf480d8b6a16f4406488f86160eec3cb860b0712) (ReplayFast.packedGroup 6 0xc0402782c70f1b0cc43bbc0b304424b123b4c6cf0eee1e32010c0210b021da43c5c32b0662174484e4769809e00342d687690f161e3654281ed14e11e2e00685ad0eef16e43bb4785801a16b45f081ed09591dde62281ed18051da6006818f8b5a1b3a010c021059248342d6818e8eb7295429e8410858316b4160474d8b9e4272010c75b0b020b0458980210e991d6e2c085ad0042479c3a6c6190d9e0b3c8c681b50e9a3b840a48e6e8043008484e474da15e1de4378902f0ef61ba425d82cf21720b947dc90a1223241a40d1931521f24692367ca650b722eaa1dec5ad028e1604857877b0ef21ba437883bd25f6432c34886cf0e9a1042367d0b919ee0b3c84791a51cde1b3c0d1905f26291a465b08b6915d61a4453243bd86160ef23a6c1ed16050ef600d83bd058e35645ae840d881a0d2a351c63303ae48dc1f9446f88de1792037cb4700de16dc54440bb857a02ea224d06507e10566335815908c248921cfc015073e1124351473f8e7e1d1665c85bf15b111260eb8611003615e430386010bf6112239fc5b70b7201ba39ec11709691cbe8be823c8da7078c3694717874a106c2bc46d38da640448da879902162f744d746d38c32418c80843e987d21772363d0af0ef6434c8da46af8b6e00fa19fc66d067e32bc97d46a3803615fc2bd839f08350e2e1c585788d3f1ea400d8479886e0ebc0b787f488df11e423780c08d270afc19390d68d2342bc3c1870f0ef61bf43cc8f5d06691a262df8a548cef41c40d085468cbf18643358f6b1bca11dc2e082ab0cbe4aec7fc46758b6e32c2327c5b91a6d19362dd85b5197118362de85b515b106ae4de85b91471069e85787830e1e1dec37e879901360cd46b692fb036216c43c641538c32257c1d5809b21964bec31d81a7035611343c1870f02a60cd2305c5bb197917662da8d028b4716f456e459b89f21972209c4131a190aee336801b05761cfc06045758c26183432684b28aa711c423f80c08a8b1b4c65b40379cee3f8c01b8fba889f46f43d0844e89ab125433a84b489a71abc25944d18cd6006c266c477096f38240d0804c895b30542d68c2a894b1864289906c8947194c2ef44818556177a224c003096d108e52d8b0288232bd42d68af8878b120406042e993f616b451142e78b5a135216bcb110b5a2d0216acb0d0b5a2cca164cb170b5a2d4215bcecd007d0a3e61a85b5186d08e663485ad19bd08ae51e85ad140908163ef81b483b328c40588bf8838f2d4466f8a3d0162301a0dad29d1509014e23b84f70b9a1ecc029822a835b0c2c1734153851a16f436f411f83f613da08ed14f0e5102de0068059838e323a027c31d0e5d013633584770a061532018c0bb23120a3a006c00d009e00c42a28059056e013436390af0ef240bc08284a505a901665ba80b70ce2016205bcb73215e1de4817861916e2144c04985bd20da17041028a5c8063003402780b70a8a06d40688030809b42bc3bc902f0ef61bf46418247020a31bc63d84ff093a193a018d2fb0b820b4c430812d132a143485787810eaa1de4817877b0db2013401884ff0a1604740a98105047231844fe8c57029212b2018c99525f6113485787790de2187c16982f9052621840d1850d05fa40bc336833300620b2408f82d7020a31844fe88d70b7a02c40d68a91161e43a41618deb03b10b5e63189ff18f2052484d42c9a5f617041698861025a265428690af0f021d543bc902f0ef600c408f8153047304142de853b15220816232841082a7187c64385530b861e94642848501e6133a018c61f023a19240188153048e27ec58680b118bd054e4ff866918d90136641804d020a054c63d41b5801a013c05b854501a22f3c8578779205e432c6ec81050a1a2f340a98bca816f013c05b800c82a713fc08fc809093a0f1498140b796f22dcc8658dd90a1a144c5b78b7109fe202424e930301a20f12027c00d0f7e19b428281c30d46153424082c706ca0d6484e404d940219a4637400d89a20034027811f009a02dc60d90af132a1de428984a51831047616b85130a3631b205bc2d30a1240ac04d811d1cde1dec0d281490d521ba437e80b7062e0c94094928c809b134408f82d3001a013c284861f0cd6013410289ef0cd2305c24a8ef520ae210457f8107036a054a102c5090cd6265441b809a823f1344006804f17a22ef408f8bcf1bb22f2c84989e30e2e3b8208fc11f177906d6172850d0d121b9a08fd0cb0a1a3b840d2854b05d1013e5ea8c911846013c645850920563b843bd81a5035e1bf4502915d023e05b40c88595064a2a5c8fe8b16809f2f54335804d140a0b4c30f8e6f1dc204cc0a48c77231a3bd458b400d89a2187c2a282b7001a013c60d89950c76376428685130ef6305c60c86fd09fe128c404404f836a013c63141bd89fe20220dac2d30c3e40ac4ca80cd013639bc08e877b089a06740a486a90cd204bc37e909b08920c5a027c6a90239003615b84d10a8a013c006411d85a640ac4ca80cd013639bc3bd8783089a1bf43878ff7062e0cd414482c8809f013c4ca809b0a1a06942a58238801b1414335861f18ca307408e8b13016228040de85490a1a003440e92892392041c0b682710d262a4a08ec8df11b614143358531064a32340da8a01037a04740c8816d22ba1c0c3ca8205218106d630f8669132a)) (q (ReplayFast.packedGroup 6 0x80c0798cc0844306d45694125864a36c4179812507750196192806507760bba102c01b0b3e1784110855283db1d3415d41d9858e45a419885d1044215dc08041c18d3a2fe2059c0b3016a06fc198842a836b070400584751daa048c0e381b50ff1071e2ed820483834a8c00541b9801a2b4a0dad02b15a61de423a902f036a0aac2f085c11f72484c16a41b58d0640aa091c12314ca16d453441238b7216f45d5402189460d4c2f2816f06a9003623a838f07b2238c224400b801a002c00d8021040601de203857b0c120832010c021001601dc06ec323057207ec15f86c1050a08f411d8305233d002e006800b0042006c2d685ab01ba1a8c5a540dd8b5616b401086350246015c69b85ab0b5a18d402b8ba90c3e18ec3bd86e90cea16ac2d68ba9057e468c27b40c781ba1d142db8aa3018e2f6a091c00b00ee00842d58633246e006c197873f202e002a03bc5ab0b5a0084036400b801a01dc2d585ad00420c9c0da800b02462d2a0dac3270b5616b466c8123857e07fc27b8285013e03a2005c63500ae0c9c2d585ad00422ea469b861f0c761dec37485e7232a16dc08381e3001632c203bc077001b18d402b800c80ef00840e68076823b312c2dc8a8681bb2ec42dc8a6680ef16ac2d6806d8c9e2b42010c02100da141c006402180ee01b4010880f01ba2a342db8a9481bb16e42df8c5880ef01b416240738406100a036c06d00e619ac00d82bf0bbe17942e785d1078901ce036850700da01cc0fd806d00e60c8c15f82b905ae1cba039c06d023a0afc2d6802100360cac039861d0c761dec374807703c607c40fe832f1dee03742e092fb175e465416440dd8bc2111c2cf822704523f0c1ee8e6a80ef187431d87830e1e1dec37e802100ee170497d8c49175e301c04cc3270e5501de15f86130132177c2f0827d050a192c06e871f22fa167c11d823d08a20dac1e38d5f04be17f41c440738b5a01b408e82bf0c6a0084193807303fa07c424a86310656184c091831300ee37bc3bb861f084a18ec1408779233e1bc4120821119ee0be416984108247006c7e482270aca044c26a407384fa45f411d8565047a0c4c039815f09a904760368021019b19b4394811d1c0d01b631a8057024616b403686cf0c3e18ec3c1870f036a483433580cd066a063e2e0848080db048c2d6858100da01dc30f82d50c761dec37e81b30372063a0d9ca85188a14f45e1407796d22e845d786a913b501b601080770b5a006c849806d05aa03342e0849108061fc477b82010e7206ca036ca6517562e845d78b9316c21fc41238249059a01b43c74077865616b431a858103b2187c16a863b0ef240bc0c78247077a01da0dccee103da06bc4f4418f988207b45fc41238042063c09187a4831f063c16391e70c3e19b42d690b90c761dec37e85df0b8206e42dc826b1fee300a0dcd2fb15ad047e37386f120d1045659690b9171903ce07985eb0d8d03ce85782ad202102c62dc803e80430734006833f01e600840588b870472332415f80cd1bb217047828cd281630084079833f016234045d782bf20561dec36c921b196e045408f822a822b0b9c0e382c881630084079833f022a0704130861d057e18ec3bd87790f021b6481782c109d2486c0dc80cd214217042ef866b1a4e25744ac80b0837331040dc8c24858330d44928929095a33f20e0cb93057e070481641c786460b5a0e0c77b0f021b64274921b17422df40dcc66b1bc904560dc866d022a070411540f385822214160858101e61b3c3b482d481e703cc3c5804e81e718d40e380770582071c0ec80f305ab34fc56b8c07018f092406340f3804218740e3832b0c761de4378877b0db21bf416081d90b020ef497d90cb1bb21e14243921b0b82143428d80f30eb600fa079ccf7243a08442a7859d259a17f407992e31ed6329a0ecc691175d071e160802101a208ac857877b0dd20b542cb82c70cda18740e391e715a642742f2810b09a2170423282e924c607622cbca19199219a45f042d595d6276c5c3810b211d08ae6808239059208ac2cb8bae838f18740e3863b0ef61ba484782d515d6104433489d0895b033485080b18b8a108a010c4ad0162008419381fb057e0ae4397c285233e1cba256c021064e0b5c0584423a0561e0c38780cd089a3b8419a819d226d0b5e30a81fb060a0ae438f82ec8163108c0588239059208ac16b82b3175d0b5e2d68b790567187c16791928163108c010833f01620acc857877b0dd21de43788a19164e06e432f84ac856702c485782bf0f021d540dc82b313a22c0c06685c10bbe178433584651c460b5a159d0af0f061c3c3bc86f1205e1dec374826109761ebc8509291056502c630c8aeb13b62e1c0588b608cbf422488c81491dc1108e010842305920b9e1738baf057e42e40f184f70a89045600d811488470cfc01081b90cbe42bc3c1870f0ef21bc4817877b0dd2051c13084bb08464284159c0cd089a3b8419a819d01a60a3415986e3222e1ec441e88390dbd1ec684493152231108e01082bf067e06e432f84230f5f311485c81e309ee43f232fc32716d22bac5c38bab215e1dec3bc86e9205e16dc2f38b7d020e002c32f80a303c62e847df8e1883730c9c0dc469f8b6a172a19fc5ad001906e600d8437075e1a7c161866d0ba20cfc0dc835080430084160920c8f4b) (ReplayFast.packedGroup 6 0x19042ff826d15a5090e121826d03f60b6c15f82b925e61b0411d4243809e04048dc423f85aa0b5c66e41f1848607c411f42dd8fb643ea16bc37706f632d216ac37906f6327a166c10110d90b26324859a854b16e452141bf8efe28ea079d1731a31013e027816f00f60c0407981b481b314a406c404f82de4a8c027812183f6080c56940d982423f6a027c301063a1ff416d82c7009e08ec06c87ba8243344435c81210a1e342a0b7c301080206fc18e815b054a05bc17942c1a17a34c2010c66d00410aee1e49181099d0ad601583a6854b1fa4152429d9e4a3c647244219853a08641ef83e11d15086674383e3203906fe33681bf043220b20dfc5050a1619b420082c7037e4bd214bc2970f510ab615685850b0e3f52156cf770b063df2152c15b05e50a768018fff07ca39f2028c051074d05be181866d063a08cc1aa834d1d7205bc8a685e082df05bc84e4297a0f611e2148c4530a91097e113925c84a733fc68b851b1a8108f62da8bac841311dc2028e0880df01bc02b4061a2be0bd4083806083f307e402b41598b6e2f62074c15901d101be193806e826f04dc17d4077841201da11cc0b5109d08ae192861503e63262110c49724be052a103c5b513a1081640b80568403049c08b841a83e70cac70340778ece01da0f8c297044507b6106840683cb192484341d98522094a0e3c5f70e3d06b601584ca834f15841c5417581ea0f020abc62f02ad04ee19387d6823718ac339400587ba0012072c0e502e904668ea90b8822b002c7ee411386f60de450341018656002c7f940f3860a0c743c5916881cf11dc20c84b681b345a416381d90f19028614a823a80db04cc263915880c30dcc10340378282046c24d858e803f0c7c15e81ac80230e546ce400b8016006c036803700220c8c2848129003e0e5c1c281fb02310046005806d0022006c31a8037057e02841d782b500c10286005806d002200dc23880f3086e19b409d93111c0d01860ac80e7034d004603680370c26018415c871f00210186036800b01420ad415f85e10bca194c1d780370c6a006c08a81fd03e20cbc03083130202113c12080d9070a136a080c17307e5031e06383f280c3018425940a180da002c23f80a103da03ca050c323014103ce005806d0c6a0afc01b801b064e056408a80e783e20cbc95681170882031e1c280d880c320bc089403780da002c01b806108ea173415f91570bc22bcc13c4061806e002c036847501460c9c15f80e70bc100de0368061075e031c01b8327057e07ec0ac85e100e61704938863b0ef61e0c37e870f25f608e407985a704bd03ce603872b189101860058471018e00dc03682bf03f60ae4360823b047a0c041f683ef0d82002c1e8827906560182063c06d0016031c23885cf2095031e03680c7006e0c9c005801b057e07ec08080f300f203020c5c3c3081d054e80f8412818f00dc03683270016028615f81fb050a0ae430a80f322fa1c7c1f6859f05e20a742ea818a806f01b4193800b0c6a0564037803708fe01e494b8153260901be15f850703fe367486681a70d820ebc1f7823c806f01b400582bf064e18d401b83af0bc2170403781a703c64bec0e38b550b4e2d42037c06d057e00dc2f0801b0202173c060403780da002c911846508e200dc21b80c724e209e4988863b083e07543bd878103c6069437487550a7601bc8bc80a0818f07b401bc06d0c6a002c19382bf006e069c0f181c7007e031c36b41c7818e06cc37787830c76187c30d8ba8836745e48ca8b60834f1b2c360827c806f002c238806d057e00dc1e1801b0182174410240378c6a002c03682bf064e0454195847104c2006c06082870ba208140d38447006d069e1f6925482b30c9c04f869682a70fe41fd83bf0751045643b86ca81e721dc11e40e7857e0a1414081f125e5031e2d3864c81432d042d38b4280df2fe42d38bfa80db002c03680a100de031c6604073803601ca063c00b00da028403780f308ea1d941c881e31c72080c938811523fe418c85c810b13c1028600d8509204e0e541cf86070e7a106a037c0f3001601bc23d81590af901be036800b003601bc073820d00e7080c203406f80e60284036806f0da60e4a039c06d00e6031a073c60905b60b741d28578818f039c037c0a101e649c431d877900de2b34063902f0de24044330822b034e2d8a073c0f30402002a050c06d0016006c23a84e70142106c23a87650722142c07383fb07e208cc83285e106de170428681e480db03cc110800b003601b423d866b0a0a19da08ec66b104901b60e380f324e207cc1958123054a42bc97d87790f021bc43aa81b308ca047403685850b861114601411d81e6169c0a9853b035e04720d9d0af0f061c3c3bd86fd25f617042f082ab055a0cd40d942ada5f617042f082ab215e1e0c38790cb01e6169c0a982ad034a0ce408e42ad852a0ab415d415382a6310a156c53305590aee14a82ab1e920ce435f42ad9f563d340d786be854b0a942d381aa854b26fc2dc8a3e838f2b4c00580d108ea071a12fc5b51a8908e65d785a7176908ae7dc85c30b0a33dc01f42218442169c90642218c1a34ea100c07b061606d20f9c00b25462b4a0dac2c7048609041af82a50df103ce00580f324ae06e2092c61120e50196092820103e60192079c1b5044245ac8fc837303c6))) (q (q (ReplayFast.packedGroup 6 0xae425741a193ae211c4e889cd085245aa0c3c9cb139a12844e789c709d21e040c390af13ad061e27487930562170436d89d3235a05ee23291d682d316ec4e840f98202275a026c16909f203e4335854d0c2205a40ae832106560134335847b08e6015c8b78e2721de1b6c323808f046a08c4002c2271fe63fac7dd8e771fce3e0c221800482d305a433580f9133505a6335817b0afa0ed4230829b0ba647e42af82250e2605a20bdc17b0cd605a60b480b90a5d05ee713805682d34ac46b0833a82a700fc2e18b5a809b013407cc3250cd603e42a081a10bca006c1188fdc81f31fdc07c86110cd64134156834308c6177a07cc66b0cb6151c23d805705be11dc07c83250a8619ac83f823f030e1b6c239906f0c8e389c2a0842f0bbe09e44388169262208d42bc84472046050c0bd8dc702a50b7e33591d705be0d4e0d087f6864b19ac8778324866318848e34325866215fc15f82b502ce46e2156c6110cd6150c192406b855a01aa164c2c904b1010e8cf804285a705b418c42338bca08cc2bc928506da0b4a030c48900c106562858327014606540814345805a0064107433f855617048e3433986722ab466a8d930b6e032c64d43398b72335218dc74b0b95047e167811f211100e6346913300710c266c28d830cb906560ca824506350636168863d11123b4c0c68782840b142c1938603040906360f1870f031905de0bb810704aa1b9c37491410e120c246b641778a16028c1938dfb032a06940bb4331876a015a197c0a3065e1c2437486fd04aa3e44291432f866e0cd40d282ab09ca13dc0b68752864b381c32e41c7838e015a191c66d03f50c766a185b70b7216d465d8adb040a34e2183c51523960ac214ec04f007d02d61e880b5258e0f2c345802b02820a72182c9d1060716ec4e44301960a274c0d78b4285eb135c29442f39e420952178c13322b20bfc37a850d0e163ff42a442ef8c5a190a176c62505f24bb485042e7859e4a1a16ac1af25d50aee24a862f1b4e4ab41c682bb01ed097e2af862d04bd064e37486d905cd027616a809d182e3654637805705b6064c54742e983fe059a04ec09d18ed0b9e17285eb244d064e2dc8c72813b064c63882e7013a185c5b7409d832602740f191c705560ba463985b709ee3152174c271151d0b9e2e18c7281331c3c04c42db861a0a5a16ac04f1619064e0c98d9518dd064e2af8d9916de064c63b862518e617045478bcb1b2214f20c9c04f161a064c63a800b05aa1e1c5b742d598e6078c8fc82d4832731cc0c982d58b6a31ba0c9cc770c5a013c586855f0a0e16745478b6f04220b3c83486f30dd246540f181e923f231ba0a9cf831cee3f9c7f88ff30eea3eea07cd143068e0dc2021c197032603e402140f381e6054c68042d387d20fd2164d2690d1d0ad61c880568157145424382b10e5a1e3c3c986d90eaa02ac6fa40cf878618c407b4005819e0a2c00240f382a603ca071c0e3032d005600a82b4816b0f341e580b50865028698e80a08043196c01041c7872a071c2bc427f888209fa160c66d1a350ae62e1803e853f1ecc2e6837307fa137a148c32709d509b628481270f2e12d20fec37b1631027e24386270bd901d60f48aca804f1eb433140138026009c1d380ea80ab027c0fe8075072e049c02a424984560402121c6e90dfa08f2115c00b045508fe2fc8e90845708ac336850b064238dc71a865c847b09544108522845708ac21b82010b6a483a115c56915a5088e37986e90ade4652110c5690485083627d8220826b04d443f406d8c5601b20bac05b02e9080e311848e8127024c8f184a48403170481a41fb86421f320f6c2910a99071e3038201096906fe27f8649024906f615e910a82cf0e4c0804145828a059a0aec66b059104be0d1829e824318ac4a3907681bb372441d408d847e0572044c08d1a7901ce1ff8f1a80cb005c111404f809e01dc090404f809e01941838121040604042bd8609246e0cac12e820303da0834039808901ba204a090c121009e08aa090c04f00ca0c1c0808305038e048469a8249048a0ae45714121809e019418381010582071c0278065060e0404182826d047a07ec19182bf050a028c0df8121035e0cdc383902f048e1c2c37a87090dfa189416986d124563fdc22281051f720bec0b683450a1a04bc0b886bb228e201c2e18ea5037a341a136c04f00ca0c1c0808852838f013c0328307038d09266098a45177606bc37d8ff6848746c487f423d809e0404032830710d902f60d780bc838f04049188c4e824308f45db40ffa2121a2c2ee4065864a019206ecec31f59023e42d83cc811b30141248ad480cb013c03286150656023c090808c811f381c359408d80ca1854176860519310196027808f00ca03fc285808c811f023c0fd82bf057245f411d408f81ba09b404781c7048509b61c390488487013c16641c7873a2b4a06ec24304da0ae40e380dc8487013c3c48057059904ae6058c12811f013c19582d5011e381c121850b01fe01941b091f10baa10c2046c08d05b903fe09580fe811f023c1b4806485ab013c19582430a160b54703860323e2175421a85cd011201940d382cc85ab090c16a92770bf2190216ac04f0486023c032836305aa11d41f842d78b6a347a16ac32b00ae02dc7f18e071fce47c41e983d50baa3fba121c2430842) (ReplayFast.packedGroup 6 0x223434d86ff0dea20cc432406b821616f4022889e804b25ec0124067a0164372012c9a1004a16d44c34025809a0092020c5b913410096012804112f625340418087009e212c4d584e30e861c0c34d88ac808b410c34d404192f6192427f89a10b6a04944c3402592f625b2010c7bf058e19b42ef8041058e008403382970e2a19b40a385cf0bca0a64070916b004a08ec9628045068a4a8c23d83ed041e45d4014821f031617f429684ef01b1009603381470049019e02082c70cda09043df909d0bca1b542064041836a0b1c0a380a106660b1c38a829700ce02d495180410116051c11482c70cda1794060807907da11c423d806b26223e548b440c1858e38b41a58d5916ba11c498840b5858e19b40a380b5022a3caa05ac147058e0286012823a81170c740058fb71d7a3e943f18289019229cc56c86e30dc2093c8a3913304363de411484c91ecd019e0ed80a0806f00dc05a8f1c805f073c03940038d7a424c01780030256044c76d402fa126033c24a91770bf2381c870918104f6133c35283590d59000e001864b0c7d000e6d390930a12414c24a862f01ee0d8408b897b0e420c9c017826d019e184c0a98667018a030400181dd0206019c8fc8162805f0afc35e817d064e0a1408b81690502055c0de90930cca044c32581e31c52049c08b808b005e04a40b68613020209140b98695093e03ac7e741bda1ba1ca20abc67121b5054e193820b019e38440ab40cf82a6033c0954169a3060a120a9c327019e1a8490081531b4e0e540279093092a4ab40838101169e311c51d8bad05ce34a20a9d2011afe040411040cfa126381c19580a90bf2125430286010aea033c98881bc825719b4394411581c21792075c31d025639a40a940c19b5200ba012c97b045e0094190822d0cda0d5406f834d054603ac11491f9052e01040ed80c1003605a2075c22d0cda10541178321045a19b4285834d054603ac2374025864208bc8b48115043a0094190822f1c5a037c060c0a901810456190822f044d036608a80d8844f1eec8b44169869e05a2112c377239d086601182f301fd081e19e92c70431075e7248e8909823a020e7c25500d9061e0278072824313840c384dd02410706332911082d3200c115881281ff03fc0b489e913d6036c2dc89ae833f0ed423d8647256608dc06e87f68227013c18940ff82d227a407f80cb135e16e44f540ff93da27940b385bf03fe26ba00ac19f002a044c3338e2713721b6c4df80ff0b520ecc7108fd30c060c344e289b11372189c0e0847705d5044e28182ea802b199c00a8501064e08fc70a40158cce183c2b482e1064e0ec43e68505022611dc05187b3002a1c8c8004113864e15a40cf8113074237c4358919f1d61067e501819f036716d4018419f8b7216dc4d980cb13f1058e09a82ba827706bc6f9413790d24222029c0cb00a502de3158136816701e411c40af815e02ca04ec5990bd64aa2018cbd102762dd40b18c1d00621b9c8bc81e3013a1bcc37e8d6d048a107c442409d80621b9c8bc81e302c630746488625016e0b44103403182c6307464880b7205e1bc40cf809d048e20cc6418a01061e00c20cfc163183a420c05b41639922189416888db02c61984850844d03661b9c37486f122821c2417d82f91fee0c5c19a8337033e073c14582670b6214420d9c0b702c608945008c9121424224948810718ca1424829809d0a36131463d41638f1e1e5437486fd0e1e06cc7fb833503c6058c0eb42259922428428683a31906091c900809c840f0be4108922883af0914155887915250706791833f0bc904ee0278b128233170c77540e9875e10dc22a813a80c31b6439d806081b707fc43e407380e600fc2da85b71682032c58e40738162294a036c1c1009e2bdc96e806d01b62ffc039820681b7059c0ff822480db046403686db17f501b6036833901b6013c57b8b5f2046279c0eb8c0081b716043328bcf01b61f045f380ff07660c447e940db838203a4036833913ce013c57b810b01b60dcc6ce822481d3078c074822594de16e45fe40e9838201b406580e880db01b408ccbff03822f3c0278af716be187c08c8bfb0b5618dc3bd86e92346059a08cc04f02322bda036c1c10cca18fc0368207a046279a0ebc10b2522047c3738585259d01ce09a9201067247dc5f3406d97ce04d45e78147113a19940eb8b5f0266081c5fd80ff0766013c319923715ee00bc03686e72486468c5eb8bfd035a2fbc98b814300e501b65f38b5f0de21cd4036420785de097c8fc41a1938629640858ab4830f409483b41698b6a27aa07cc5b513810356027802280cf0d9c91d402393b2019c42389d1009a008c06a884713a2013407c406793b206844e4818700ce05a44eb884713a2013492b84a1044905a64e4813502d1068601f9243040d061e20b8187139e01341824187882e271c4ec84670606274402b86650c7e080c4e640f993b2480401140d5908e274402b8067a40203e442389d105821abc4e440239396273c4e684a1090e061c0d08665044e2744011866507a2121c31187a30f3e0dd41c0837d13920e748f285c10db20ac4183872d1bea1e443c984a90e6e1d542938537087e03542358727222e19e4236855500cd089e4e691e50db2419c1b9916b0afe274c119803f08ca170c18341a193ae0684112c9d30016)) (q (ReplayFast.packedGroup 6 0x516289816880b31bcc384878f20d2456405b833521423ee414980d30a3a044a018c0310db60162018c1450062055c2da8c9282af058c0ab82db00b1055e02c80050062055c2da829c82af05cc0b18059000a1dac01885c10b6a2ddc4728157184105ce64b8145036505a6244852082c7016400282c482af0b3c3108551221e185c3c787910f2a07ac0f3856f0dd21dc437a87570e1e164484480f122320cdc1ae8149097e066c0124153897a03aa0a2c00500b3016402b803080b3092402c412b90ae069411e405980ae0162094d0fd1889049e5b08af917e22f844f4861f1f810016002866521de08c482740058cca179436d907f0bf615e4822904f21de08d42ef834708aa4c4400240b9817214b208cc621023104963248205035a07e208bc1250bb233ec0658117157d049665285b71a05045e2dc8d0281b73d0406d8d9703fe30aa06dc0db185e365c0b38c2a81b7365c6158c2d01b6336a012c0250cf904560128422822700946ab4103804a1d2207ec02502e903de012910081af009406b40eb804a0712070c025232d0366012840a8193009435340ad804a02b2062c025178d003e012800e8183009433c40bf804a1b7a05ac54b06b2458a050c4870a2a1482047c71906f207f2045ca8124a22b02043cca70b6e3452042c04f163502062dc8d1480f3021c6918085190201e409a8d190812020203cc0871a4602146408cd1009e2cfc5cf808b145e1f046789205020e0424086808f232a078c03c408f804a121c5cf862b010a0d6c0278b3f059e254437386ed0e62419c690867f0ab615742db83828117021c6918cd1009e2cfc5cf82cf23ee48046784087810e2b1c2dc8d20810f0d6c1748d18810b021404390231a45021e31a83d100ae12aa042c087187e0214691808b03c6059c68c85bd158e0af427b808081170214691804f167e42e45cf4087810a021c4ab808b038e3462045c0851a4616b4040804f167e16f456385b5031a3042043c0851a46013c5178b3f242a3342042ca2f240233c40428cd1009e2cfc09c8b9e810b021c0428c3e810f013c5178021861a0082042c085240233c45178b9f1a260a0c5fb4085a4024acc6788d1d076628bc5cf8133006d020e0858192810316ec656407f80fe09a41378dce80ff36d41328db88073002c2d74033807200ca03cc31100f61f043228145005207c2033c04d042501160338a430b6a16dc0228a3a80cf0a944e14061814610ea022c0cb14210106030829f0ea2386a012c02500820ccc0804041804a0114033800b00823e5c4394041804a08ac0204067804a002c02090c7004a0ba403c909d0102021403386b51bc63ab2033c041213a431c22a9237004a19b41748067010e02140d38d9f05923ec203cc1670049019e0228041004a08ac0df88730c3e002c31c8024808b0104033877b009e1bf403c85b5008901e6388883c80cf1dec308873b0dfa020c0438067116619b4026806d09c607ec44b4067809e1a6c041915d1035011601f869b114d0106022877b0dfa013c0204045804a002c31e404190461a6c4414025804a26840128041008a2042020c025008101162da8987019616dc4804025804a0114033407782160b9a035c10b0671019e033832b03e6020c04380811e7e02847604067810601dc286807f00ce220c42c915d21a24282033c04f00fe01dc2868083010a019c40f806b1035019e03380770a1a01fc03c832b07b6020c045806d10aa48ac79c81af06221eaa045c083010a4b5473486210c4a078c0f483ab23f221ca03cc083010a01e43f0407f80ee0f6c4b988cb0b4a183c041808106563a5c33281891e5e06bc3ea808306223ce203bc08500fe01dc04580811d56060c6ef808e80ef019c05a80770ff6145490087f280ef01dc03380b50a2a19942dc863f126102d640a85b9134902860c1808e80ff022c033860f0102459c0ed83ad1c5201fc27681f70c5e18b422b83ab01423b1474f858d1d7d0286033807f09fe459c047c1810c05022e033808b075a019c04581db0106020412d825d017e00b40ef91150a6a0eac22b80b5011e02842c684271d2502d687680831e85028614a85e2811f43b40418f3c8117020c0428f370cca019c30785570b4a020c04284271e6a022c29981891e59022e3fd80778b72259a033c0670102021c768807700ce0c9c045916d0501022e0408067010a3a8a03bc2911c5201fc033808301023a5a033c32709d6019c2d286650e52028c0418087011622cc4aa8907123637443a185bb0e06263434d807710a1022e19384eb00ce169433287290146022c04788f30b6e2522047c083010e138c3a087930e861c0c28980850632428442a408b8106021c042893f00da0ce4380831880cf19940c183270c1e019c32e4045808a0c9c03380fc80ff402c86d4067810e020404286490b4a01fc6b280671add01fe2d2917102f201fc5fa8e0680ff16948758087010a361c6eb876d08b2377a022c667010e020404280450b4a459c6b28dd702f21a0422c9186808b013c022850500fe199c838847b06a5011633380450fb216fc415807f0999011607e880b008901e63ee806b8c4a4b52022c08b00d6389c03c80452566221c449808301020eac04783b31d9606047a24045808a041c031406b821601143f0804d00d5022e3cd85bd009a1f2203cc7b71216) (ReplayFast.packedGroup 6 0x21604a80810ef61ba43c1870f010a276c4de920913e9021604087830e1e1de4378877b0dd201fc06d8b8722320cdc0a4908880ff0204041877a80f305bc03c807f01a202141158093012b2ebc51e82b319bd024e11581ab0c3208ac0408779205e021c0128fc1170e38c40838093020a0ce2049c22b170e0c84040877b0dfa14140e1819102da4574093408780260c8a042c22b00fe021456b822b010d02160428095004a08ac03f8079215e1dec37486fd024638c48ca810720ae024c28d899481272af40b08be8810b01fc091822b00f201fc04a802501021de4817877b010a041490640878b7234fa042c6e9232a1bf4564816100d90206857824c80ff01e403f82bd010213dc0f180850f3201b48578779205e00da042c22b21722eba040c03100f201fc1158081175e34ac65b861f08ce18ec836877b0db203442868cb7006228f41128cdf0006074c0794081802601e403f822b0c3219b406881fb004a18ec3bc902f0e6a00dc5d08a311f82129c19c800319e501fe005827700fd018600981c30cde018481f914b0a5501fe005822b002634fc0e188a90cde0c7c161815d0762075401280af015202d41dc8cb707fe38aa03cc16f04564a3c0b7822b16a2002c01f8dbb0ef240bc03c807300260b1c18f866d16a2024c2db802503ca2c7a03cc16f001619b41158b51058644b41009162806f004c190866d0586024c3e680258102408c012808516ca013c58082cf00f227cc0648c33006e036c07d86f302ad00de012808516ca27cc619813300fe00c40278b01059e020404392b3006e0ecc61e4087804a02145b28599187502164bd808080ff02049008081033e02044bd80790a5200946198c3b16ca145403f89f30266050c7934025810a0094040804f000a2ce2042c0130102021c0518665207e009404240a3866607ca043c0250b7a013c5284025804a01fe8118080804b021c2de80eb014614c403c808101c60b3c01282e70b321424083905300fd028e05180e301c21424051807901d6020416780ed0cce056c1789089020e415c03f40ed82e60202070c0a30102054400280e101da333a0a8c079004a2e6a076c0810cce1414075807902b64a42071c0e10101028e2de80878192021a045c2cf0dd5021e043808b127633ac03c80eb17360b3c012813322b2142417f86f30d0e1bd40a1851f0dd21e5438590891f720cd419b810701ae069425c8ed705323c92045c079010e14a4199808b064e057c07581af01da14240a88b8f19da0b3c17386eb020e078c2dd8ca10146038c27b41518a120c9c04085151c66180a076c07901d600945c182d5171d022e043807906662b0404580c90cf648ac53040c9a4020202043c081010e03247138ab8819301e40438a61059e0204333850505e203aa043c15f0a0a0b8404380ed0b6a0322076c699010f05a404340eb81d626ec51680ed03d24b7c07f40ed82a20202075c1831416032c51485b514590096167817902f6285401286f30e121e3c88c9069066a0cdc85082470516145c07584a901da1cca012c6e9232a42240128107021206940c0833504e226ec6fd8a0b030716dc5164181836206a4167870b0e0e1c3437a902f0eaa44648348fb9048e10f414980d8804b42240849195007a078c3de8625059e48ac3d38df3066e14640e8870b0dea4464012848b253e15ac2ac8a2923f228aa0bdc081213e1c1c8178fb90b8205ec05e417992760ce451381392522042c37386e9023e40bc3848fb921420cd419b8293033a11340bac0d3020505ce0028d0c82d30c9c282832f17e1057e0028081810204040af40c9864e2fcc197803e810301e402780c902d22ce45f8808102be002c68a8dbb1e3e4b643bd810703c61bf40ca9218810303240b48ac3019202040b4c22b02bd05861358ff68193057c03c800b05d203241c9805703c60b0496c81f48193057c174804f0191057e0af8cab0b6e347a0afc2d71a2e032c696415b8dce1ba48178709214220dc19b4151800a28a2072c37b006103860028b9c81bf034c05f40c9a43e00fa04bc0830ea10086027802080ff0014676407d809e2d42028c7050e960324070805d05ed011e0698033833a02fa009c0130311005e0198150802705cc6fb8013002e08bc0234017802e004c1f68180808f372c71a85f30bde183c70e85a102f100ce04186b6802f011c6fb803302d2196400b830b04fa38a47024033846a004a00bc03102e605a4308860f0c26005c0288ad5156a0dec70980330f4101466fb8047061636f40b48de91c0a098c7148dda802f004c6fb804702be005c32b8659032d011e028801782e637dc00981690cb2183c309861501be058411a815b00fa467c00b8047050a025c0d0807f0542096204bc1690cb20a1432b86110ca2183c1848d771af235f4747857104de2b52028c0130cae19643098615008500ce30886130e8d004e6aa81830062004c70e83dd1c69004e0c180311aaa05d40c581831aaa060432b86110c260e842168361088e105c0098051244236f46b98d81012e00cc14380e51b5d062e0b48de8831305a40dd41838302381471a81690ca2177c153801b0aa506060b487a080ff05a403f8d671aba098c6b141798b0e0c720bace1307c638d20b9c00b1c6905a616386110c1e0afc16641638146192410441578c464212020c5130081)))) (q (q (q (ReplayFast.packedGroup 6 0x145d0804308ea175a003c03517462ed4332863f022e1454232902313ba00845b580070e9e1d64817870f0562063c8db407d820e01360088079096500d623d808710164114043864700c605547138e15073213cc08385f90cce25ec02785010a62006c02684770a7e1b1442681b70dca00d4011807d0132010c00a8117013629040ad91d28133008c1678a3d144627d484486e900a901f64ed804313b900d60268531013202a403e803515da2ea453381e906563da201ac04300f62bac5b48a651d963a047b6803504e502a608b80431725026604c80ed022e010c599885f1a01026e4fb8b6b013304cc03ecf1d00fa3922043c04d0017024c021800a81030f441db403987a200e2018c3e7006101fe1eb803080fb0f74018407b876600c2012c4ff004901e627d802480e31924012406f82c60322033c00500dd007e00f80e080a7004c2dc85b70b6a014c04380cb001501662dc801280ab1c2402c83368097081c0184049815201ca020c0410025009e0098027008316d4005402781d20c9c02a40138026010403c81c68027012c0408049004e01fc0098070809716ec0054049808201e40e380368083012403c8041004a019c01b804509fa01c402b85b3056a139c3b28475012610e42b181e30096188438b836f0a1a198c3c786e922f20a72033c041004a009c03f807909fe0c9c092808900e20cbc14e40418092019c03d807d013200dc020808881330a7404c82e100dd0266024806700f601f4022804f007e015c2d9807109ce024c168854f0c420512033c067009a00da033c071004e01fc033801382ee0a72005c00b00250256005920680cf002c033409380160c72046c00b049502260058212810f002c5914081801632fa03fc00b189d01f60058ce480f7002c69840798016268a038c00b181d01860058a7680a7002c52c404980163522013c00b009219b40748027016a084a024c00b10da002c33680571a3646e2022c00b2371010e2d48030806f002c4364011892e0092005c0930092013c124803700a60044193800d0a12002c31e877b008644b437486fd0089014e02981b9006d014e01b800d05ba03ac01b4049806e01243df80ea8093014c01b804915a5014e0668037806e0ba40294037820209240308053006e10dc04085c10ef240bc04a86190cc10186068810080a7018401b8053027a059a030c00b00c229ac2dc8bb880c300dc029816703c618d496c805702024a8c0fa4053955e014c03c803702160924030807f25460ca2030c10700f2040403d816a80a7179c01bc04f049200dc0268061057e488c029912c80c300dc026804f23cd00de02780610cda0b1c0498d4b006e0ba480840378cda0b1c02780931a9601cc124807d01022c7c3bc902f006e1a22030c04f0492018457c804f05d200fc2dc8a4880c3013c124806100fa0ba48ff4061809e09240308b0305d202c452540618c32013c03982491bb218ec865827501364bec3bd87830a1a146428b802503621bf4387894109fe0dbc19a828d00c220e459980bf1012099c16940618c6a094402b4055827e071a024c00d012501162a2812b0251010e0ac8c02805b13bc012402982960092013c027052e0d04703402786420af4325914f06a1007e07488a9038619bc2828061057a0d9400f8003004e159c02a811d03da031c23e8d61073600a401690e7041a05f413f402781760c34030807900cd007e05d8321003e14140e1830d009e018491180790742010c04686b1015d004e01385050026311c0e18c051a822eb4079832104861e3c8508027002601c462340278026311c43680f3004e01146948c0505a23504043802522aa33740018cff021e2eb2013c01301a2311a009c0f30026350460282d1004e33fc12986231062198c155878f0dd21bf48bc831503c60914131887915a9009e02480271a810126602812710d900f66cd9158802721b40098087188e19246a080c9004d004e6a08cff013230143118087188e013c5a782d10026198c3c787950dfa1c3c18b8337034a03ea009c04f169e0b4431184ff09ae260c286851f00261ba437e82e505c60c5418b80ef007a072c0b6817109e21aec24280c10ee2156c69e40138a3e14740438c470a62188c0278b4f13061c243c78337066a1984069828d022602b40a3910d00920cb4085801319b901260d2850d06de013c5a784ff09ae05b40cc814b05e601241938088813333fc0438c47009e2d3c69482470a2a2eb43c782cf24561bf40d28c0501f60c5a013cbad180a013c6948b4f004e144c08291c925121e3c3ca81e304e21bf404c8ad4804f2d3c25d8333004a1e7427f849d0a1a13c41098b4f02da3014623811502ee36dc1388ad4802735048738483020e2d3c00986e704aa3012009c483169e45040098cff06fe30140b68522802740bc8738623002605fc013412782ee019a08ac2d90a4503ee60286e904aa13fc083816d0b2a21b2079c04f169d03b61478005051e30e41748a7f0b7230da075c635038d038e95981168027004c0ae40e180261a4a064c013076102d6009903e815f004c2f440a9865a01b2051c107005d024e0e68078810b3294507813316fd01e603c810080ff02043bc86f10ef61ba404a808504c2024c03f8b870cbe036a049c0810f061c3c3bc86f1205e276c3e289f5214233dc19a828b0229) (ReplayFast.packedGroup 6 0x428428d85ed009a02fa007c0010012188416785510ee21ba4844810700ea000c060848d00990026004805d007a00042a882cf0b8e17243108047223204b4064805f0a1a1c243b88485097a003c06784ce801300f400082cf0b8e172400490690446006a004c001059e026c01680bf0012010e0728551013d00b6000809b0086154416786210b02000c060807b0b261d743b88485091a01e4016900e813700042e185c101c616ec05d4075817e121c004403d8b7a00062e180010026032a004c0570181000600982cf0b82000483486f50e160cd4043848080030b3c2e385c90c42162400086ff0dfa0b2c37a870922320cdc2f88008800318842e485c7000201742c4807500ce00f40b080fe807b18842e485c7000201742c48075059e17040b0809b010e120401e409b80ae2fa203ac2cf05c6022c22d92891ad21b9c0ce82af228219fc07a84bd01b206bc08184d9091245745f0800317d1002616786ff0e061bf4165875f0f2a1c2484480f121420cdc0a9833480031704000801301d6026a000c2cf0b92188403a805b0002002405382fd08b61bd40f7870b0d921aac19a40758b8202f403a80cf059e171c2e48621008e41a488c8589025a0324286805f0e121dc424284ce80bf0cdc02f8334817b0b3c2e385c90c42170405e40c9a456017c8e440bd8026019c07589bd0ffe011c8ac4075802603ac55e400f859e03042e385c90c4217042de800f0b0a0be402380eb0fdd003e06086210b7a154416785c1001e0cd438486e90ee20b942428075020e042c07592ad1555003e2e380c10c4216f42e4801b00ba011c88c805f2456068c16783370e121ba417285510ee2022c06b85c100ea02f4007405f8336037a023c6870dea1e543858663066e011c19a401b8aa20b3c310801b05f20bb40ce86f70dea1d843858593066a017c06f40758026021c0608067009e03ac0118a23137207a42ef82ab1ad100de7c18ff31ed23eec01b8fe6807f00fc28484b30bfa037201fc03f0a12061403a407f82aa01fa05ac22f00fd023611b807e80df08d403f403f8c9617e406d4005800a15a4091400580fe023402785b50b7603ac01085c108ca277c01f8b81019201bc5d283071c462e543a8800301060012044c0870169003e22684bd01e207ac0f481e70112124c00786dd03b23fcc8d78fb28113041c097810b009a022207ec217051a0d22019c55101e6079c0f580d301fa07a416786250066017402f82fd0dee1d842b785928067034c01980f281fb06741678625089a145c7dc878f0f221ba43b886f5211244640a480fd0d861dca079c551059e189494490a105da0bfc290922b03ce07a40f5878f042e066c06986e9211217c407e86aa8077021c01d4025804a03ca07dc08713721dbc504402d8d9a1df4016401588ba142400183cf1aa21264258400b802a002a079c84d0015018e031800a81df04d400540ed8c7e002a075c76b001503a6713800a81c70e7400540e18e4a002a06ed0b30015036e83f800a81a3199c00540cf8c5e002a066c62d001500d601a8c42819700d462240c9806a2db2060c03501d902fe01a80da817700d461340b1806a0caa057c03513e102b601a89f4815300d458140a3806a27da04ec03516d5026e01a8a84813300d45e24095801618fc06e40938016389c071408f8db6002a01bc28b0b0e00dc0e4408d8622002a044c00b0b7a16d42dd86651566327403880b4800b002c0028b870b6a2e2a043c665001501fe3c4800a80eb180c005406180160014695806100861b6c697406180c201ae0338ba7001600d451a800319f2001469586650b7a04cc56787290656050c6c44067a046002a030c03500160014695833901ca013c1958fcd1fca0c443918a3500823ba202cc19f0015015e900800a80a7039489c4045811e1c6a020c06b00e500de27a8038806b25ec00540178216005a018cfe31fce01fc73b402787f2117c41d40218382002a009c0050017002c022800b0112013c033400b8082002c010801301960252010c0cb00b20182009c2b50b66004c2bf809303c6046200dc2cf0c4a1e9a001d2010036000c01b401b8036480402b401ba402003406780448017013c029400780161b6c003400b80361a8c0204007800e00d40058395004e0034046400b800e015c0054007800e00843328086800f00844bd86650d0a18fc00380350061015628a809c806342cc2fc8475000a1994232804f204600c402a8b5100e6080c599405580aa03b467990d505cd015605482cf013231044ac80550dd2028c95640318e520ca2010c6650c7e0014003803508ca0dcc02790230532008403a809b0062288c51e802313ea28c4167851505da4a248e48211238100c60188b5100e62ccc123807b0266046c3c840318c520b3c01880ed19e634040d787a70b0a2342018c07b006202a66248d2b0506301a018c133059e026462089592232015408d86f70dd21c2c38e802f066e053c018409b822e34ec6928b4b146e026628a82cf02660bfa03ac043022e07cc03a8c4d148234bc1418c0c80eb02640398a330266116c39480748133145439482470f1e1e4c37487550a720c04167859923b626fa003c97b000d008618681b4800f00d400390230042199431f800501322da45d78b930276276a04cc0070cca010c043c475216617e439486548043)) (q (ReplayFast.packedGroup 5 0x405f8551001200540174029800200942a8802300ce001c014802d00622874004802f8c2e00bc0f4848d002226da018c02d090e1544314802f090e0b3c04380671a9e17b44e2837d0ede284a017c009253e4ada016c08701da019c51280090c2e07a42dd80fa8053021c0768023000e00a408581390182005404380ed01820b3c943805919f100a6000808701da00940038023059e02fc00a8ccb22b21bcc37a86e90e16476c84f8ab724460ce2012c0010046021c0098067000e03b4014802d02720092016cd01002a0302014c0010c520b3c50c8a3d015a1f14511800924b23ee41a480fd090e1e3c3c88795042a4a7c37486f50e6e1c3c2ac858b211202dc19b84c3021a0424069851d01ed009605f801519bd008e000801300462ebc0038b8700ce276c00480830f1e443a011c5b5000a2ee200ac0090039001e0038013056d001e003801300ae0092003c08701ce00040098015000e0e840588fe2802b004c00a80670046015c00d8073004a2bc459b828315f9009600a8067004601cc0128b330b7a293c12b8020804b0004033802300e601545758ae7015616f42e080eb148d006e06880ed00b100560098847015100460388024801b422437386e9205e1bc43848fb92142446419a83370012113414681a301a6014434f400780020112001d0890dd21c2437386f1205e446408f90a11f7204c42268293066a05d419b4001807e000c00380010a62005417a804d1af6003407780b100ce006c00880ad0b7602ba008c509002200b4258401b800202c400d81af1e9d006e0008007002a000c058853105ea01340148067020e142400884d30172021c070804f0432036c04a82450bfe17ec03780b503c2031a00ac001016200a47f64007810e000c06d80cd0062012c04685e4800300fc009808f005e000c01b80150162045c345800100c6001c00d4001809e03040368b9119f201cc4408cf32526000419888291dd603f4019402f80060054017801319e616f40108aba806f000c00a80ef001a00c401f802f0a49005600a8031816200a6043850901b617f42588007800e3fca00dc07f0061005601f802f030e00bc05882e1002a006c035851b1fe1006e0178029009a05b4083801a805f021c154401580060bd428682e10162005431186630f1e1ba403e802e802b021c03080e1012a0054037808d016a00da016c14d00de023405a83eb006d006e7f68048802f06bc00b400f835e025c29b40098b8203ac00981230003000402782b8800300241678621001e1bcc3c782fb00ae030400084bd0cc500060048001001e1e3c31082cf00ae03042a885f50dce422417181070ae6) (ReplayFast.packedGroup 4 0x9c001804f000e019c02b811708ca11ec00f8011176a04e4520401f809e001c0338307007a28cc5d180012409007602780088007013c009808f0012000c00e8067004900760018009002200540058007004200742e080eb0b7a007a001c067000e002c004802f008225dc51b8ba9021601dc09b8002808300bc002802f000e002c0048041251235a430b808b0b6a116c0ce844d051a034c02d831b0189010602080090c99010600381e903c6002c01780670162010404480c309ed01060048007100a26fc539810b00ee20d4001402f80ce001c0048d3b176a00bc52040018002010201fc087012900f60008338806f00040884033800211a2018c001075100b604385dc8053000405f40258002286a011c00119c100860008b88803f0004558401580023362008c00119c5000e90280028017023c0008087017e0024003809900ce028c04e92910dce1bc441980ed018100260038023059e00940148009008600042a882cf00ce00b42de8a1d156e004400f81210671002600080250052008c0338007006202fc2de8015143a002c4db800924b2004419c851301e5005600080bf0b7a00546658ab701d2008412b8338806300940148023000e00bc0128029004603942de85510c52019c07c8007059e17b42448010805f042c1678052805b))) (q (q (ReplayFast.packedGroup 3 0x1c007800a805300a409d803c804b004c00e801900ae009c0338a37004a001406a4019803a00ac00c80910b460224305402b802634ea013c06714650086001808f08f600fc3fb4005800a000c16786250b7a16ec07d8515007602842b69288801b0034002401f809e002a00cc0030026015c047801d022e3a2c01c8763220a441c033804f003e17042be80e301d6006474083f7089600dc01980811ca605041ab883f03ae00c472e90b500c90066001802108e2007c2e080eb01c6023c02b80b300ce007422b83cf1aa23a1401580191cfa05040528e491c7a10740424021803e1704016401f8006007402b808f1d1a) (ReplayFast.packedGroup 2 0x340058007002e003a004c0150026013c004808f175100560078019003e01dc00a4019811e00740098067146d003e0078015809e001a007c01305c20024007808f0029003e17080090b6a023c011400d80d2023c010801d0032009402b81170052003c0278001802600d4692800700020032007c515009e)) (q (ReplayFast.packedGroup 1 0xc0088d2f009e001c0498bb5059e47dc0b28a40800b00740028067009e002c0478a40800b0014027800a800b013c00380570012003c03380048017) (ReplayFast.packedGroup 0 0x47801d009e000c00d8005000e00040134007800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26881 : (runProg 6 (evenMask 217) (s26881,get4 s26881 0) p26881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h64 h78 h79 h84 h91 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s26881 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4230,(R (R Z7812 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u84 Z904 84),Z4843,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1893,(R (R Z5571 u93 93) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z6580 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4368 u91 91) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u118 118),Z5239,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2076 120),(R Z5686 u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3326,(R (R Z6865 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),Z4547,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1431 84),Z5344,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2386 126),(R Z5806 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,(R Z7218 u31 31),Z3595,Z3595⟩⟩,⟨⟨(R u78 Z686 78),(R Z4680 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1732,(R (R Z5460 u91 91) u117 117),Z1732,Z1732⟩,⟨Z2613,(R (R Z6154 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3863,(R Z7599 u31 31),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4260 u93 93),(R (R (R Z7851 u44 44) u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z4869,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1937,(R Z5594 u117 117),Z1937,Z1937⟩,⟨(R u57 Z3029 57),(R Z6648 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4403 u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1171 71),Z5262,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5717,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z6964,Z3385,Z3385⟩⟩,⟨⟨Z481,Z4594,Z481,Z481⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5369 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2423,(R (R Z5834 u117 117) u127 127),Z2423,Z2423⟩,⟨Z3670,(R Z7276 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z720 7),(R Z4715 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,(R Z5488 u91 91),Z1759,Z1759⟩,⟨(R Z2663 u116 116),Z6304,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3986,(R Z7646 u28 28),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4297 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4897 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1987 7),Z5632,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u116 116),(R (R Z6744 u44 44) u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4442,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨Z2207,(R (R Z5749 u117 117) u127 127),Z2207,Z2207⟩,⟨Z3469,(R Z7003 u31 31),Z3469,Z3469⟩⟩,⟨⟨(R Z541 u79 79),Z4624,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1638,Z5397,Z1638,Z1638⟩,⟨Z2489,(R Z5862 u127 127),Z2489,Z2489⟩,⟨Z3739,(R Z7367 u31 31),Z3739,Z3739⟩⟩,⟨⟨(R u78 Z799 78),(R Z4780 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1796,(R Z5514 u93 93),Z1796,Z1796⟩,⟨Z2825,Z6408,Z2825,Z2825⟩,⟨Z4020,(R (R (R Z7728 u44 44) u108 108) u116 116),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4328 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5214 u91 91),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6820 u31 31),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4494,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R (R Z5309 u117 117) u127 127),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5779 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3546,(R (R Z7114 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z589,Z4654,Z589,Z589⟩,⟨(R u65 Z1689 65),(R (R Z5425 u91 91) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),Z6052,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,(R Z7513 u31 31),Z3789,Z3789⟩⟩,⟨⟨Z859,(R (R Z4812 u91 91) u127 127),Z859,Z859⟩,⟨Z1831,(R Z5545 u93 93),Z1831,Z1831⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6492,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨(R Z4199 u93 93),(R (R Z7768 u28 28) u116 116),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4235,Z7822,(R u1 Z10 1)⟩,⟨Z908,Z4850,Z908,Z908⟩,⟨Z1902,(R (R Z5577 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2962 121),(R Z6592 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5691,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R (R Z6878 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z450,Z4554,Z450,Z450⟩,⟨Z1436,Z5352,Z1436,Z1436⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5813 u117 117) u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3615,(R Z7250 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u78 Z693 78),Z4688,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1743,(R Z5468 u91 91),Z1743,Z1743⟩,⟨Z2626,(R Z6200 u31 31),Z2626,Z2626⟩,⟨Z3875,(R (R Z7614 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4270,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z4877,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R Z5607 u127 127),Z1957,Z1957⟩,⟨(R u57 Z3033 57),Z6664,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4408 u93 93) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R Z5267 u127 127),Z1177,Z1177⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5728 u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3412,(R (R Z6978 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z485 78),Z4599,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u93 93),(R Z5378 u117 117),(R (R (R Z1600 u79 79) u91 91) u93 93),(R (R (R Z1600 u79 79) u91 91) u93 93)⟩,⟨(R (R Z2450 u79 79) u127 127),Z5841,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3696,(R (R (R Z7288 u44 44) u108 108) u116 116),Z3696,Z3696⟩⟩,⟨⟨Z768,(R Z4730 u127 127),Z768,Z768⟩,⟨Z1763,(R Z5494 u91 91),Z1763,Z1763⟩,⟨Z2669,Z6324,Z2669,Z2669⟩,⟨(R Z3994 u93 93),(R Z7654 u31 31),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4306,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5194 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z5642 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6760 u44 44) u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4466 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5292,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2233,Z5755,Z2233,Z2233⟩,⟨Z3491,Z7016,Z3491,Z3491⟩⟩,⟨⟨Z547,(R Z4635 u117 117),Z547,Z547⟩,⟨Z1651,(R Z5402 u127 127),Z1651,Z1651⟩,⟨(R Z2503 u108 108),(R (R Z5871 u117 117) u127 127),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3754,(R Z7425 u31 31),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),Z4788,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5521 u93 93),Z1814,Z1814⟩,⟨Z2843,Z6432,Z2843,Z2843⟩,⟨Z4027,(R (R (R (R Z7737 u28 28) u31 31) u44 44) u108 108),Z4027,Z4027⟩⟩⟩,⟨⟨⟨Z141,(R Z4336 u91 91),Z141,Z141⟩,⟨Z1082,(R (R Z5218 u91 91) u117 117),Z1082,Z1082⟩,⟨Z2052,(R Z5671 u127 127),Z2052,Z2052⟩,⟨(R u126 Z3303 126),(R (R Z6835 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z386,(R Z4500 u117 117),Z386,Z386⟩,⟨Z1326,(R Z5320 u91 91),Z1326,Z1326⟩,⟨Z2334,(R Z5788 u127 127),Z2334,Z2334⟩,⟨Z3564,(R (R Z7143 u31 31) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z597 u108 108),(R Z4660 u117 117),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1698 65),(R Z5437 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6060,Z2560,Z2560⟩,⟨Z3824,(R (R (R Z7535 u31 31) u44 44) u108 108),Z3824,Z3824⟩⟩,⟨⟨Z882,(R Z4820 u93 93),Z882,Z882⟩,⟨Z1845,(R Z5553 u93 93),Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R (R Z6518 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4212,(R Z7779 u31 31),Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R (R Z7829 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z917,Z4857,Z917,Z917⟩,⟨(R Z1921 u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6608,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z247,(R Z4386 u93 93),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5250,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5697 u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z6910,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z467 78),Z4571,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1440 84),Z5356,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2403,Z5821,Z2403,Z2403⟩,⟨Z3620,(R (R (R Z7261 u31 31) u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u78 Z701 78),(R Z4696 u117 117),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1750,(R Z5474 u91 91),Z1750,Z1750⟩,⟨Z2634,Z6244,Z2634,Z2634⟩,⟨Z3883,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4278,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z4883,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1971 u118 118),(R Z5616 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3058 121),Z6688,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4418 u93 93) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5272,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2183 u108 108),Z5738,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3425,Z6985,Z3425,Z3425⟩⟩,⟨⟨Z499,(R Z4607 u117 117),Z499,Z499⟩,⟨(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),Z5383,(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u91 91) u93 93) u127 127)⟩,⟨Z2454,(R Z5848 u117 117),Z2454,Z2454⟩,⟨Z3713,(R Z7323 u31 31),Z3713,Z3713⟩⟩,⟨⟨Z778,Z4771,Z778,Z778⟩,⟨Z1771,(R (R Z5499 u91 91) u117 117),Z1771,Z1771⟩,⟨(R u54 Z2723 54),(R (R Z6336 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4002,(R Z7676 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5200,Z1044,Z1044⟩,⟨(R u71 Z2010 71),(R (R Z5649 u117 117) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3200 126),(R Z6797 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4472,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u108 108),(R Z5767 u127 127),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3505,(R (R Z7023 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4645 u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1656,(R Z5407 u127 127),Z1656,Z1656⟩,⟨(R u57 Z2509 57),Z6000,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,(R (R Z7470 u44 44) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z825 1),Z4793,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R Z5526 u93 93),Z1818,Z1818⟩,⟨(R u120 Z2858 120),(R Z6460 u31 31),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4044,(R (R (R Z7750 u28 28) u44 44) u108 108),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4346 u91 91),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u54 Z1089 54),(R Z5229 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 Z2062 120),Z5675,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3317,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z396 1),Z4518,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1339,(R (R Z5326 u91 91) u127 127),Z1339,Z1339⟩,⟨Z2344,(R Z5795 u127 127),Z2344,Z2344⟩,⟨Z3572,(R (R Z7167 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z621 u14 14),(R Z4670 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5446 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6084,Z2576,Z2576⟩,⟨Z3835,Z7571,Z3835,Z3835⟩⟩,⟨⟨(R u84 Z891 84),Z4827,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5560 u93 93),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z2950 121),(R Z6540 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4218,(R (R (R Z7791 u31 31) u44 44) u108 108),Z4218,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4254 u91 91),(R (R (R Z7838 u44 44) u108 108) u116 116),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z4862,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1925,Z5590,Z1925,Z1925⟩,⟨(R u57 Z3019 57),Z6632,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4392 u93 93),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),(R Z5707 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z6950 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z476,(R Z4586 u127 127),Z476,Z476⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5363,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2411,(R Z5827 u127 127),Z2411,Z2411⟩,⟨Z3645,(R (R Z7268 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z707 7),(R Z4706 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1754,(R (R Z5480 u91 91) u127 127),Z1754,Z1754⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3966,(R Z7634 u31 31),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4289,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R Z4890 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1976 u118 118),Z5623,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6700 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4430,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5277,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2188 u108 108),(R Z5743 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3443,(R Z6995 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z514,(R Z4620 u127 127),Z514,Z514⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5391,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5855,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3722,(R (R Z7353 u28 28) u31 31),Z3722,Z3722⟩⟩,⟨⟨(R u78 Z795 78),Z4775,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1790,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1790,Z1790⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6358,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4014,(R Z7698 u31 31),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z5206,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),(R Z5659 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3206 126),Z6811,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4486,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R Z5303 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2308,Z5774,Z2308,Z2308⟩,⟨Z3521,(R Z7072 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z578,Z4649,Z578,Z578⟩,⟨(R u1 Z1663 1),(R (R Z5414 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z6020,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3764,(R Z7492 u31 31),Z3764,Z3764⟩⟩,⟨⟨(R u65 Z847 65),(R Z4798 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5536 u93 93),Z1824,Z1824⟩,⟨(R u120 Z2914 120),Z6476,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4191,(R (R (R Z7759 u28 28) u44 44) u108 108),Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4356 u91 91) u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1105,Z5235,Z1105,Z1105⟩,⟨(R u120 Z2072 120),Z5680,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3321,(R Z6853 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4534,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5334 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2377 126),(R Z5801 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3579,(R Z7192 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z680 78),Z4674,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1724,(R (R Z5453 u91 91) u127 127),Z1724,Z1724⟩,⟨(R (R Z2607 u116 116) u118 118),Z6126,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3858,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3858,Z3858⟩⟩,⟨⟨Z897,Z4838,Z897,Z897⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5566 u93 93),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z2954 121),(R Z6560 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4226,Z7797,Z4226,Z4226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4232,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z4845 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1895,(R (R Z5573 u93 93) u117 117),Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R Z6584 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1127 u118 118),Z5240,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2078,Z5687,Z2078,Z2078⟩,⟨Z3333,Z6868,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),Z4548,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1432,Z5346,Z1432,Z1432⟩,⟨(R u126 Z2388 126),(R Z5807 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,(R (R Z7223 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u78 Z687 78),Z4685,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1735,(R Z5465 u91 91),Z1735,Z1735⟩,⟨Z2619,(R Z6162 u116 116),Z2619,Z2619⟩,⟨Z3864,(R (R (R Z7601 u31 31) u44 44) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4263,(R Z7852 u116 116),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z4870,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1946 u46 46),(R Z5597 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3030 57),Z6652,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4404 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1172 71),Z5263,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,(R Z6973 u31 31),Z3386,Z3386⟩⟩,⟨⟨Z482,Z4595,Z482,Z482⟩,⟨(R u126 Z1544 126),Z5371,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2425,(R Z5837 u127 127),Z2425,Z2425⟩,⟨Z3675,(R (R Z7279 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z723 7),(R Z4716 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R Z5489 u91 91),Z1760,Z1760⟩,⟨(R Z2664 u116 116),Z6308,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3987,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3987,Z3987⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4298 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4899 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z5633,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3120 u108 108),(R Z6754 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z334,Z4452,Z334,Z334⟩,⟨(R u120 Z1223 120),Z5286,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2210 u44 44),(R Z5752 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3471,(R (R Z7007 u31 31) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4631,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1640,Z5398,Z1640,Z1640⟩,⟨Z2495,(R Z5864 u117 117),Z2495,Z2495⟩,⟨Z3741,(R Z7369 u31 31),Z3741,Z3741⟩⟩,⟨⟨(R u78 Z800 78),Z4782,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1799,(R Z5515 u93 93),Z1799,Z1799⟩,⟨Z2836,(R Z6412 u28 28),Z2836,Z2836⟩,⟨Z4022,(R (R Z7734 u28 28) u31 31),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4330 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5215 u91 91),Z1077,Z1077⟩,⟨Z2024,Z5665,Z2024,Z2024⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6822,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4495,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5312 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5782 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3547,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z594 u108 108),Z4655,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1692 65),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6054,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3793,(R (R Z7518 u44 44) u108 108),Z3793,Z3793⟩⟩,⟨⟨Z864,(R Z4814 u93 93),Z864,Z864⟩,⟨Z1834,(R Z5549 u93 93),Z1834,Z1834⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6500 u31 31),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨(R Z4200 u93 93),(R (R (R Z7772 u31 31) u44 44) u108 108),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4236,(R (R Z7823 u44 44) u108 108),(R u1 Z13 1)⟩,⟨Z909,Z4851,Z909,Z909⟩,⟨(R Z1918 u117 117),(R Z5579 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z6596 u31 31) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4382 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R Z5692 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,(R (R (R Z6879 u44 44) u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z456,Z4555,Z456,Z456⟩,⟨(R u84 Z1437 84),Z5353,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5816 u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3616,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u78 Z696 78),(R Z4690 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1744,(R (R Z5469 u91 91) u117 117),Z1744,Z1744⟩,⟨Z2629,Z6206,Z2629,Z2629⟩,⟨Z3880,Z7615,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4271,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),Z4878,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1961,Z5611,Z1961,Z1961⟩,⟨(R u57 Z3034 57),(R Z6668 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4414 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5268,Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z5730,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩,⟨⟨Z490,Z4602,Z490,Z490⟩,⟨(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),Z5380,(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127),(R (R (R (R Z1602 u79 79) u91 91) u93 93) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5842 u127 127),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3707,(R (R Z7289 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z775,(R Z4731 u127 127),Z775,Z775⟩,⟨Z1764,(R (R Z5495 u91 91) u117 117),Z1764,Z1764⟩,⟨Z2674,Z6328,Z2674,Z2674⟩,⟨(R Z3995 u93 93),(R Z7655 u31 31),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4307,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,Z5195,Z1034,Z1034⟩,⟨(R u7 Z1996 7),(R Z5643 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3195 126),(R Z6770 u31 31),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4467 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1228 120),Z5293,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2236 u108 108),(R Z5760 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3498,(R (R Z7018 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z548,(R Z4636 u117 117),Z548,Z548⟩,⟨Z1653,Z5403,Z1653,Z1653⟩,⟨Z2504,Z5988,Z2504,Z2504⟩,⟨Z3756,(R (R Z7440 u44 44) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z817 1),Z4789,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,(R Z5523 u93 93),Z1815,Z1815⟩,⟨(R Z2848 u56 56),(R (R Z6434 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4030,(R (R Z7738 u28 28) u31 31),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4338 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u54 Z1083 54),(R (R Z5221 u91 91) u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2053 u56 56),Z5672,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6839 u28 28) u31 31),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z387,Z4506,Z387,Z387⟩,⟨Z1328,(R Z5321 u91 91),Z1328,Z1328⟩,⟨Z2336,Z5789,Z2336,Z2336⟩,⟨Z3566,(R (R Z7154 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z598 u108 108),Z4666,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5438 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2567 54),(R Z6068 u31 31),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3825,(R (R Z7537 u31 31) u116 116),Z3825,Z3825⟩⟩,⟨⟨Z884,(R (R Z4822 u93 93) u117 117),Z884,Z884⟩,⟨Z1848,(R (R Z5555 u93 93) u117 117),Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R (R Z6520 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4214,(R (R (R Z7783 u31 31) u44 44) u108 108),Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R Z7830 u116 116),(R u65 Z20 65)⟩,⟨Z928,(R Z4858 u127 127),Z928,Z928⟩,⟨(R Z1922 u117 117),(R (R Z5586 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6614 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4387 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),Z5252,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2100 57),(R Z5698 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z6919,Z3357,Z3357⟩⟩,⟨⟨Z470,(R Z4574 u117 117),Z470,Z470⟩,⟨(R Z1443 u91 91),Z5357,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2404,(R Z5822 u127 127),Z2404,Z2404⟩,⟨Z3632,(R Z7262 u31 31),Z3632,Z3632⟩⟩,⟨⟨(R u78 Z702 78),Z4702,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1751,(R Z5475 u91 91),Z1751,Z1751⟩,⟨Z2637,Z6248,Z2637,Z2637⟩,⟨Z3885,(R (R Z7629 u44 44) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4280,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z4884,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u118 118),Z5617,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3069 u91 91) u127 127),(R (R Z6692 u44 44) u108 108),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4419 u93 93) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5273 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2185 u108 108),(R Z5739 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3427,(R (R Z6988 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z503,(R Z4608 u117 117),Z503,Z503⟩,⟨Z1606,Z5384,Z1606,Z1606⟩,⟨Z2463,(R (R Z5849 u117 117) u127 127),Z2463,Z2463⟩,⟨Z3715,Z7325,Z3715,Z3715⟩⟩,⟨⟨(R Z779 u14 14),Z4772,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1773,(R Z5501 u91 91),Z1773,Z1773⟩,⟨Z2735,Z6348,Z2735,Z2735⟩,⟨Z4006,(R (R (R Z7683 u44 44) u108 108) u116 116),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4312 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5201,Z1046,Z1046⟩,⟨(R u71 Z2012 71),(R Z5652 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3202 126),(R (R Z6802 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4474,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5299 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u108 108),Z5768,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3506,(R (R (R Z7032 u44 44) u108 108) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z573,(R Z4646 u127 127),Z573,Z573⟩,⟨Z1657,(R Z5408 u117 117),Z1657,Z1657⟩,⟨(R u57 Z2512 57),Z6004,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3760,(R (R Z7475 u44 44) u108 108),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),Z4794,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R (R Z5528 u93 93) u117 117),Z1819,Z1819⟩,⟨(R (R Z2877 u117 117) u127 127),Z6464,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4046 u127 127),(R (R Z7752 u28 28) u116 116),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4347 u91 91),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u54 Z1092 54),(R Z5230 u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u120 Z2064 120),(R Z5676 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3318,(R Z6849 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4523,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,(R Z5327 u93 93),Z1340,Z1340⟩,⟨Z2345,Z5796,Z2345,Z2345⟩,⟨Z3574,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u78 Z632 78),(R Z4671 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1712,(R Z5447 u91 91),Z1712,Z1712⟩,⟨(R u54 Z2579 54),(R (R Z6086 u44 44) u108 108),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3837,Z7577,Z3837,Z3837⟩⟩,⟨⟨(R u84 Z892 84),Z4830,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1866 u108 108),(R (R Z5562 u93 93) u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2951 121),(R Z6544 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4219,(R (R (R (R Z7792 u31 31) u44 44) u108 108) u116 116),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4255 u91 91),(R Z7842 u116 116),(R u65 Z24 65)⟩,⟨(R Z940 u20 20),Z4863,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1928,Z5591,Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z6636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4394 u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1165 71),Z5259,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z5710,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R (R Z6955 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z477 78),(R Z4587 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5365,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,(R Z5828 u117 117),Z2413,Z2413⟩,⟨Z3649,Z7272,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z710 7),(R Z4707 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R Z5481 u91 91),Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6276,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3983,(R (R Z7639 u44 44) u108 108),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4290,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4892,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,Z5625,Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6722 u31 31),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4434,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1217 120),Z5278,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨Z3445,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z515,Z4621,Z515,Z515⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5393 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5856 u127 127),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3735,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u78 Z796 78),Z4776,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1791,(R (R Z5508 u91 91) u127 127),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6368 u31 31),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4016,(R (R (R Z7701 u31 31) u44 44) u108 108),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4320 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5207 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),Z5661,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3209 126),Z6812,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4489,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),Z5305,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,(R Z5775 u117 117),Z2310,Z2310⟩,⟨Z3522,(R (R Z7078 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z583,Z4650,Z583,Z583⟩,⟨(R u1 Z1672 1),(R Z5417 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z6044,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3776,(R Z7503 u31 31),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z849 65),(R Z4807 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5537 u93 93),Z1825,Z1825⟩,⟨(R u120 Z2924 120),(R (R Z6478 u44 44) u108 108),(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z4192,(R (R (R Z7763 u28 28) u44 44) u108 108),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4362 u91 91),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1107,Z5236,Z1107,Z1107⟩,⟨(R u120 Z2073 120),Z5681,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3322,(R Z6855 u31 31),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),Z4535,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5336 u93 93) u117 117),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),Z5802,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3589,(R Z7193 u31 31),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z681 78),Z4675,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1726,(R Z5457 u91 91),Z1726,Z1726⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6136 u31 31),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3859,(R (R Z7595 u28 28) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u84 Z901 84),Z4840,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5567 u93 93),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z2955 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4227,(R (R Z7799 u44 44) u108 108),Z4227,Z4227⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4233,(R (R Z7819 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z4848 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,(R Z5575 u93 93),Z1898,Z1898⟩,⟨(R u121 Z2960 121),(R (R (R Z6586 u31 31) u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1128 u118 118),Z5241,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨Z3337,(R (R Z6870 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z436,(R Z4550 u127 127),Z436,Z436⟩,⟨(R u84 Z1434 84),Z5347,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5810 u127 127),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3613,(R (R Z7234 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z690 78),Z4686,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1740,(R Z5466 u91 91),Z1740,Z1740⟩,⟨Z2620,(R Z6164 u116 116),Z2620,Z2620⟩,⟨Z3866,(R Z7602 u31 31),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4264,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),(R Z4875 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1951,Z5602,Z1951,Z1951⟩,⟨(R u57 Z3031 57),Z6656,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z296,(R (R Z4405 u93 93) u117 117),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5264 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z3388,Z6975,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z483 78),Z4597,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5375,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2428,Z5838,Z2428,Z2428⟩,⟨Z3689,(R (R Z7283 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z758,(R (R Z4719 u117 117) u127 127),Z758,Z758⟩,⟨Z1761,(R (R Z5490 u91 91) u117 117),Z1761,Z1761⟩,⟨Z2665,(R Z6312 u28 28),Z2665,Z2665⟩,⟨Z3988,(R (R Z7650 u28 28) u116 116),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4299 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R Z4903 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5639 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6755 u31 31),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4462,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1224 120),Z5290,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2212 u44 44),Z5753,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3472,(R Z7008 u31 31),Z3472,Z3472⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4632,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1644,(R Z5399 u117 117),Z1644,Z1644⟩,⟨Z2500,(R (R Z5865 u117 117) u127 127),Z2500,Z2500⟩,⟨Z3750,(R (R Z7379 u44 44) u108 108),Z3750,Z3750⟩⟩,⟨⟨Z803,(R Z4783 u127 127),Z803,Z803⟩,⟨Z1805,(R Z5516 u93 93),Z1805,Z1805⟩,⟨Z2840,(R Z6416 u31 31),Z2840,Z2840⟩,⟨Z4025,(R (R Z7735 u28 28) u31 31),Z4025,Z4025⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4331 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5216 u91 91),Z1079,Z1079⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6825 u44 44) u108 108),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4497 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5314 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5784 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3550,(R Z7138 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R Z595 u108 108),(R Z4658 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1694 65),(R Z5435 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6056,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3800,(R Z7520 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z869,(R Z4815 u93 93),Z869,Z869⟩,⟨Z1837,(R (R Z5550 u93 93) u127 127),Z1837,Z1837⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6512,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨Z4206,(R (R Z7774 u31 31) u116 116),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4238 u117 117),(R (R Z7827 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z910,Z4853,Z910,Z910⟩,⟨Z1919,(R (R Z5580 u93 93) u127 127),Z1919,Z1919⟩,⟨(R u121 Z2964 121),(R Z6600 u31 31),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5247,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5694 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,(R (R Z6880 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z460,Z4562,Z460,Z460⟩,⟨(R u84 Z1438 84),Z5354,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3618,(R (R Z7255 u28 28) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u78 Z699 78),(R Z4691 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1746,(R (R Z5472 u91 91) u127 127),Z1746,Z1746⟩,⟨Z2632,Z6216,Z2632,Z2632⟩,⟨Z3881,(R Z7621 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4272,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),(R Z4879 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1963,(R Z5613 u117 117),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6672,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4415 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5270,Z1184,Z1184⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5731 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3422,(R Z6980 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z493,Z4603,Z493,Z493⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5381 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5845,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3708,Z7295,Z3708,Z3708⟩⟩,⟨⟨Z776,(R Z4732 u127 127),Z776,Z776⟩,⟨Z1765,(R Z5497 u91 91),Z1765,Z1765⟩,⟨Z2680,Z6332,Z2680,Z2680⟩,⟨(R Z3996 u93 93),(R (R Z7658 u31 31) u116 116),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5197,Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z5646 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),(R Z6783 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4468 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5294 u117 117),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z5761,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3501,(R Z7020 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z551,Z4643,Z551,Z551⟩,⟨Z1654,(R Z5404 u117 117),Z1654,Z1654⟩,⟨(R Z2506 u108 108),(R Z5992 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3757,(R Z7456 u31 31),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z819 1),Z4790,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1816,(R Z5524 u93 93),Z1816,Z1816⟩,⟨(R Z2850 u56 56),(R (R Z6436 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4036 u117 117),(R (R (R Z7739 u28 28) u31 31) u116 116),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨Z163,(R Z4340 u91 91),Z163,Z163⟩,⟨(R u54 Z1086 54),(R Z5224 u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2055 u56 56),Z5673,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4508,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,(R Z5322 u91 91),Z1336,Z1336⟩,⟨Z2339,Z5790,Z2339,Z2339⟩,⟨Z3569,(R (R Z7159 u44 44) u108 108),Z3569,Z3569⟩⟩,⟨⟨Z599,Z4667,Z599,Z599⟩,⟨(R u65 Z1701 65),(R (R Z5439 u91 91) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,Z6076,Z2570,Z2570⟩,⟨Z3830,(R (R Z7548 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨(R Z885 u20 20),(R Z4824 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1851,(R (R Z5558 u93 93) u127 127),Z1851,Z1851⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6528 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4216,(R (R (R Z7787 u31 31) u44 44) u108 108),Z4216,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4251 u127 127),Z7831,(R u65 Z21 65)⟩,⟨Z932,Z4860,Z932,Z932⟩,⟨(R Z1923 u117 117),Z5588,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6616 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4388 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5254 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2112 121),(R Z5703 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z472 78),Z4582,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5359 u117 117),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2407,(R Z5824 u117 117),Z2407,Z2407⟩,⟨Z3642,(R (R Z7263 u31 31) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u78 Z703 78),Z4703,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1752,(R (R Z5477 u91 91) u117 117),Z1752,Z1752⟩,⟨Z2652,(R Z6260 u31 31),Z2652,Z2652⟩,⟨Z3886,(R Z7630 u116 116),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4284,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),(R Z4888 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u118 118),Z5619,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3071,(R (R (R Z6694 u44 44) u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4420 u93 93) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,Z5275,Z1210,Z1210⟩,⟨(R Z2186 u108 108),Z5741,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3430,(R Z6990 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z509,Z4614,Z509,Z509⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5386 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5852 u127 127),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3716,Z7338,Z3716,Z3716⟩⟩,⟨⟨(R Z780 u14 14),Z4773,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1787,(R (R Z5502 u91 91) u127 127),Z1787,Z1787⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6354,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4010,(R (R (R Z7693 u28 28) u44 44) u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4315 u91 91) u93 93),Z87,Z87⟩,⟨Z1049,Z5202,Z1049,Z1049⟩,⟨(R u71 Z2013 71),Z5654,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3203 126),Z6806,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4478,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),Z5301,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2241,(R Z5770 u117 117),Z2241,Z2241⟩,⟨Z3517,(R Z7043 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z574,(R Z4647 u127 127),Z574,Z574⟩,⟨Z1658,(R Z5411 u127 127),Z1658,Z1658⟩,⟨(R u57 Z2516 57),(R (R Z6014 u44 44) u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3762,(R (R Z7483 u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z843 65),(R Z4795 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5531 u93 93) u127 127),Z1821,Z1821⟩,⟨(R u120 Z2912 120),Z6468,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨(R Z4047 u127 127),(R Z7753 u28 28),(R Z4047 u127 127),(R Z4047 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4350 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u54 Z1095 54),(R (R Z5231 u93 93) u117 117),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u120 Z2068 120),Z5678,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3319,(R Z6850 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),Z4526,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1355,(R Z5328 u93 93),Z1355,Z1355⟩,⟨Z2346,(R Z5798 u117 117),Z2346,Z2346⟩,⟨Z3575,(R (R Z7169 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4672 u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1720,(R Z5448 u91 91),Z1720,Z1720⟩,⟨(R Z2584 u58 58),(R (R Z6088 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3840,(R (R Z7588 u28 28) u31 31),Z3840,Z3840⟩⟩,⟨⟨(R u84 Z894 84),Z4832,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1867 u116 116),(R Z5564 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2952 121),(R Z6552 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4220,(R (R (R Z7793 u31 31) u44 44) u108 108),Z4220,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4256 u91 91),(R (R (R Z7844 u44 44) u108 108) u116 116),(R u65 Z25 65)⟩,⟨(R u84 Z944 84),(R Z4867 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,Z5592,Z1931,Z1931⟩,⟨(R u57 Z3021 57),(R (R Z6638 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4396 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1167 71),Z5260,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2121 121),(R Z5713 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3382,(R Z6957 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z478 78),(R Z4588 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u126 Z1539 126),Z5366,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2418,(R Z5831 u127 127),Z2418,Z2418⟩,⟨Z3656,(R (R Z7274 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z714 7),(R Z4708 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R Z5482 u91 91),Z1757,Z1757⟩,⟨(R Z2661 u116 116),Z6292,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3984,(R Z7641 u116 116),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4893 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z5627,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z6727 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4436,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),Z5279,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2202,(R Z5746 u127 127),Z2202,Z2202⟩,⟨Z3446,(R (R Z6999 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z523,Z4622,Z523,Z523⟩,⟨Z1633,Z5395,Z1633,Z1633⟩,⟨Z2482,(R Z5858 u117 117),Z2482,Z2482⟩,⟨Z3737,(R Z7363 u31 31),Z3737,Z3737⟩⟩,⟨⟨(R u78 Z797 78),Z4778,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1793,(R Z5509 u93 93),Z1793,Z1793⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6386 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4017,(R (R Z7714 u44 44) u108 108),Z4017,Z4017⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4322 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5210 u91 91),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5662 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6814 u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4490,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z5306 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2313,Z5777,Z2313,Z2313⟩,⟨Z3524,(R (R Z7091 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z584,Z4651,Z584,Z584⟩,⟨(R u1 Z1674 1),(R (R Z5418 u91 91) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2525 57),Z6046,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3786,(R (R Z7508 u44 44) u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z854 65),(R Z4808 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R (R Z5538 u93 93) u117 117),Z1828,Z1828⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z6480 u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨(R Z4195 u91 91),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨Z189,(R Z4364 u91 91),Z189,Z189⟩,⟨(R Z1124 u118 118),Z5237,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2074,(R Z5683 u117 117),Z2074,Z2074⟩,⟨Z3323,(R (R Z6859 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),(R Z4540 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5339 u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2382 126),(R Z5803 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,(R (R Z7198 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1729,(R Z5458 u91 91),Z1729,Z1729⟩,⟨(R Z2611 u118 118),Z6138,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3860,(R Z7596 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u84 Z902 84),Z4841,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R (R Z5568 u93 93) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2956 121),(R Z6572 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4228,Z7802,Z4228,Z4228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4234,(R Z7821 u116 116),(R u1 Z7 1)⟩,⟨Z907,Z4849,Z907,Z907⟩,⟨Z1899,(R (R Z5576 u93 93) u127 127),Z1899,Z1899⟩,⟨(R u121 Z2961 121),(R (R (R Z6588 u31 31) u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4375 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z5689 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3339,(R (R Z6874 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z440,(R Z4551 u127 127),Z440,Z440⟩,⟨(R u84 Z1435 84),(R Z5348 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),(R Z5812 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3614,(R (R Z7248 u28 28) u31 31),Z3614,Z3614⟩⟩,⟨⟨(R u78 Z692 78),Z4687,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1741,(R Z5467 u91 91),Z1741,Z1741⟩,⟨Z2623,Z6188,Z2623,Z2623⟩,⟨Z3868,Z7612,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),Z4876,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1954,(R Z5604 u117 117),Z1954,Z1954⟩,⟨(R u57 Z3032 57),(R (R Z6660 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4407 u93 93) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5726,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z484 78),Z4598,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5376,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2438,(R Z5839 u117 117),Z2438,Z2438⟩,⟨Z3691,(R (R Z7287 u44 44) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z764,(R (R Z4720 u117 117) u127 127),Z764,Z764⟩,⟨Z1762,(R (R Z5493 u91 91) u127 127),Z1762,Z1762⟩,⟨Z2668,(R Z6316 u31 31),Z2668,Z2668⟩,⟨(R Z3992 u91 91),(R Z7653 u31 31),(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4300 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z5193 u91 91),Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z5641,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6757,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4464,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5291 u127 127),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2213 u44 44),Z5754,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3489,Z7009,Z3489,Z3489⟩⟩,⟨⟨Z546,(R Z4634 u117 117),Z546,Z546⟩,⟨Z1649,Z5401,Z1649,Z1649⟩,⟨(R Z2501 u108 108),(R Z5868 u127 127),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3752,(R (R Z7419 u44 44) u108 108),Z3752,Z3752⟩⟩,⟨⟨(R Z809 u79 79),Z4787,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1813,(R (R Z5517 u93 93) u117 117),Z1813,Z1813⟩,⟨Z2842,Z6428,Z2842,Z2842⟩,⟨Z4026,(R (R Z7736 u28 28) u31 31),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4334 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5217 u91 91),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨(R u126 Z3302 126),(R Z6830 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4498 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5317 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),(R (R Z5785 u117 117) u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3563,(R (R (R Z7141 u31 31) u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z596 u108 108),(R Z4659 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1695 65),(R Z5436 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6058,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R (R Z7529 u28 28) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z873,(R Z4819 u93 93),Z873,Z873⟩,⟨(R Z1840 u44 44),(R Z5552 u93 93),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2940 57),Z6516,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4210,(R (R (R Z7778 u31 31) u44 44) u108 108),Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4240 u117 117),(R (R (R Z7828 u44 44) u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z915,Z4854,Z915,Z915⟩,⟨(R Z1920 u117 117),(R (R Z5582 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6604,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5249,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),Z5696,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R (R Z6897 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z461 u14 14),Z4570,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1439,Z5355,Z1439,Z1439⟩,⟨Z2402,(R Z5819 u117 117),Z2402,Z2402⟩,⟨Z3619,(R Z7258 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z700 78),(R Z4695 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1749,(R Z5473 u91 91),Z1749,Z1749⟩,⟨Z2633,(R (R Z6220 u44 44) u108 108),Z2633,Z2633⟩,⟨Z3882,Z7622,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4274,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R Z4882 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1965,Z5615,Z1965,Z1965⟩,⟨(R u121 Z3047 121),Z6680,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z5271,Z1196,Z1196⟩,⟨Z2180,(R Z5734 u117 117),Z2180,Z2180⟩,⟨Z3424,(R Z6983 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z496,Z4604,Z496,Z496⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),Z5382,(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5846 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3710,(R Z7298 u31 31),Z3710,Z3710⟩⟩,⟨⟨Z777,(R Z4770 u93 93),Z777,Z777⟩,⟨Z1770,(R (R Z5498 u91 91) u127 127),Z1770,Z1770⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z6334 u44 44) u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z4000,Z7672,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z5199,Z1041,Z1041⟩,⟨(R u71 Z2007 71),(R Z5648 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3199 126),(R (R Z6789 u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4470,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5297 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),Z5762,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3503,Z7021,Z3503,Z3503⟩⟩,⟨⟨Z557,Z4644,Z557,Z557⟩,⟨Z1655,Z5406,Z1655,Z1655⟩,⟨Z2507,(R Z5996 u31 31),Z2507,Z2507⟩,⟨Z3758,(R (R (R Z7457 u31 31) u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z823 1),Z4792,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z5525 u93 93),Z1817,Z1817⟩,⟨(R u120 Z2857 120),Z6450,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4042,(R (R Z7740 u28 28) u31 31),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4342 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1088,(R Z5228 u93 93),Z1088,Z1088⟩,⟨(R u120 Z2059 120),Z5674,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 Z3306 126),(R Z6842 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4510 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R (R Z5323 u91 91) u117 117),Z1337,Z1337⟩,⟨Z2342,Z5794,Z2342,Z2342⟩,⟨Z3570,(R (R Z7163 u44 44) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z615,Z4668,Z615,Z615⟩,⟨(R u65 Z1703 65),(R Z5445 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2573 54),Z6080,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3833,(R Z7569 u31 31),Z3833,Z3833⟩⟩,⟨⟨(R Z887 u20 20),Z4826,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1857,(R Z5559 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2949 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4217,(R (R Z7789 u31 31) u116 116),Z4217,Z4217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4252 u127 127),(R Z7832 u116 116),(R u65 Z22 65)⟩,⟨Z935,Z4861,Z935,Z935⟩,⟨Z1924,Z5589,Z1924,Z1924⟩,⟨Z3018,(R Z6624 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z270,(R Z4391 u93 93),Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5257 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R (R Z5704 u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R Z6923 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z473 78),Z4584,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5362 u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2409,Z5826,Z2409,Z2409⟩,⟨Z3644,Z7265,Z3644,Z3644⟩⟩,⟨⟨(R u78 Z704 78),Z4704,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1753,(R Z5479 u91 91),Z1753,Z1753⟩,⟨Z2657,Z6268,Z2657,Z2657⟩,⟨Z3939,Z7631,Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4286,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z4889,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1975 u118 118),(R Z5621 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z6696 u44 44) u108 108) u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4422,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1212 120),(R Z5276 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,(R Z5742 u127 127),Z2187,Z2187⟩,⟨Z3433,(R (R Z6992 u28 28) u31 31),Z3433,Z3433⟩⟩,⟨⟨Z512,(R Z4618 u127 127),Z512,Z512⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5389 u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5853 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3719,Z7340,Z3719,Z3719⟩⟩,⟨⟨(R Z782 u14 14),Z4774,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1788,(R (R Z5504 u91 91) u117 117),Z1788,Z1788⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6356,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4011,(R (R Z7695 u28 28) u116 116),Z4011,Z4011⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4316 u91 91) u93 93),Z88,Z88⟩,⟨(R Z1070 u93 93),(R Z5204 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z5655,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3205 126),(R Z6809 u31 31),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4483,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1253 57),(R Z5302 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2295,(R Z5773 u127 127),Z2295,Z2295⟩,⟨Z3519,(R (R Z7049 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z575,(R Z4648 u127 127),Z575,Z575⟩,⟨Z1659,(R Z5413 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R (R Z6016 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z845 65),Z4797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5535 u93 93),Z1822,Z1822⟩,⟨(R u120 Z2913 120),Z6472,(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨(R Z4048 u127 127),(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4352 u91 91),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1104,(R Z5233 u93 93),Z1104,Z1104⟩,⟨(R u120 Z2070 120),(R Z5679 u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3320,(R (R (R Z6852 u31 31) u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z415 65),Z4530,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5333 u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2347,Z5800,Z2347,Z2347⟩,⟨Z3577,(R Z7179 u31 31),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z679 78),Z4673,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1723,(R (R Z5450 u91 91) u117 117),Z1723,Z1723⟩,⟨Z2596,Z6114,Z2596,Z2596⟩,⟨Z3854,(R Z7590 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z895,Z4833,Z895,Z895⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5565 u93 93) u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2953 121),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4224,(R Z7795 u31 31),Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4259 u93 93),(R (R (R Z7849 u44 44) u108 108) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z4868,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u54 Z1934 54),Z5593,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3022 57),Z6644,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4399 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1169 71),Z5261,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z5715,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,(R Z6962 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z479 78),Z4590,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u126 Z1541 126),Z5367,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2420,(R Z5833 u117 117),Z2420,Z2420⟩,⟨Z3663,Z7275,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z4714 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z5487 u91 91) u127 127),Z1758,Z1758⟩,⟨(R Z2662 u116 116),Z6300,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3985,(R (R Z7643 u28 28) u31 31),Z3985,Z3985⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4294,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4894 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z5631 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6738 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4440,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5280,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2204,(R Z5748 u117 117),Z2204,Z2204⟩,⟨Z3449,(R Z7002 u31 31),Z3449,Z3449⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4623,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1637,(R Z5396 u127 127),Z1637,Z1637⟩,⟨Z2488,(R (R Z5859 u117 117) u127 127),Z2488,Z2488⟩,⟨Z3738,(R Z7364 u31 31),Z3738,Z3738⟩⟩,⟨⟨(R u78 Z798 78),Z4779,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1794,(R Z5513 u93 93),Z1794,Z1794⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6404,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4018,(R Z7716 u116 116),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4326 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5211 u91 91),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5663,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6817,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4491,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5308 u117 117),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5778 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3545,(R Z7098 u31 31),Z3545,Z3545⟩⟩,⟨⟨Z586,Z4653,Z586,Z586⟩,⟨(R u1 Z1678 1),(R (R Z5424 u91 91) u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2535 121),Z6048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3787,(R Z7510 u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4809 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z5544 u93 93),Z1830,Z1830⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6484,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨(R Z4196 u91 91),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4366 u91 91) u127 127),Z194,Z194⟩,⟨(R Z1125 u118 118),Z5238,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2075 120),Z5685,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3325,Z6863,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z424 65),Z4546,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5340,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5805,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3593,(R (R Z7211 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z684 78),(R Z4678 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1730,(R Z5459 u91 91),Z1730,Z1730⟩,⟨(R (R Z2612 u116 116) u118 118),Z6152,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3861,(R Z7598 u31 31),Z3861,Z3861⟩⟩,⟨⟨(R u84 Z903 84),Z4842,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R Z5570 u93 93),Z1879,Z1879⟩,⟨(R u121 Z2957 121),(R Z6576 u31 31),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4229,(R (R Z7808 u44 44) u108 108),Z4229,Z4229⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26881 ok26881)
