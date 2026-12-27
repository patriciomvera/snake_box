import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066028216348) (lf 693631314334793740) (lf 90117)) (node (lf 35736342700049) (lf 83568924131352) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 12214845516) (lf 1597507) (lf 1597507)) (node (lf 13503584177088541343790) (lf 1130485979237498892) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 13490135177) (lf 12214681611) (lf 6494019610548032061466) (lf 13490135177)) (node (lf 11745419427) (lf 900805692481929244) (lf 11745419427) (lf 11745419427)) (node (lf 99740291233317385855918090) (lf 7114276922) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056429) (lf 1130514567882424352) (lf 2056429) (lf 2056429))) (node (node (lf 11879587985) (lf 15436144716) (lf 114356189265990) (lf 11879587985)) (node (lf 4228243495) (lf 900814490588217388) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 9150548940839411433544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211553) (lf 138002266128458) (lf 3211553) (lf 3211553))) (node (node (lf 84122774184073) (lf 136348770959466) (lf 84122774184073) (lf 84122774184073)) (node (lf 16577454263) (lf 900818889976905780) (lf 16577454263) (lf 16577454263)) (node (lf 53332690018337) (lf 8412724221582542372950) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293535) (lf 6272640657369000624136) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1138823) (lf 94567060308012) (lf 1071933684510818316) (lf 1138823)) (node (lf 1008894837687255184) (lf 126454038478872) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15369543875) (lf 1080987068085960800) (lf 15369543875) (lf 15369543875)) (node (lf 1657386792259289136) (lf 1130485979774369812) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 81000834017446539126980612) (lf 8456192011) (lf 87967910264864) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 963856088204754972) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 1035937878343483456) (lf 5302214727) (lf 5302214727)) (node (lf 3162371) (lf 1130496976098770982) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1008923970718318603) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 94565114265644) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106505241) (lf 1080990367828803656) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178801) (lf 6493884492663606050824) (lf 3178801) (lf 3178801))) (node (node (lf 50031738707987) (lf 774702703892070424) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482905) (lf 1026919677798596660) (lf 1482905) (lf 1482905)) (node (lf 15369789635) (lf 126459138834522) (lf 15369789635) (lf 15369789635)) (node (lf 3285391) (lf 7231979435594699227144) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 864790093830291508) (lf 81370840498196) (lf 1409392645)) (node (lf 15235080355) (lf 774704902915325980) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 105559156588602) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 1130494776001740822) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 1080969471201902603) (lf 792726998811541546) (lf 385055)) (node (lf 94569476931722) (lf 126454307045404) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192781) (lf 1035945574924992576) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227913) (lf 138000118513706) (lf 3227913) (lf 3227913))) (node (node (lf 10537312389) (lf 125353654517850) (lf 10537312389) (lf 10537312389)) (node (lf 16174686381) (lf 1116987274044571692) (lf 16174686381) (lf 16174686381)) (node (lf 794715) (lf 125351037190220) (lf 794715) (lf 794715)) (node (lf 3244351) (lf 5903633718300100444168) (lf 3244351) (lf 3244351))) (node (node (lf 2214830093) (lf 810731504266543128) (lf 2214830093) (lf 2214830093)) (node (lf 12685058205) (lf 117659958689850) (lf 12685058205) (lf 12685058205)) (node (lf 1062975421309026468) (lf 126458870612064) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3219847) (lf 8191264170624869285896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 12214951994) (lf 855766397270605846) (lf 73735)) (node (lf 12148121765) (lf 100066027978780) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745161) (lf 6040420410) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712130791) (lf 1130507970409906202) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731789) (lf 126457260073032) (lf 104460584534078) (lf 2214731789)) (node (lf 103915460010125) (lf 1116992774689718316) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609906933904) (lf 1080990367291932736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3178773) (lf 1130517868430622782) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 1117015861950873696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282388643) (lf 126455917264948) (lf 12282388643) (lf 12282388643)) (node (lf 69825364418639) (lf 125352782102604) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162443) (lf 7674539163777948139528) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 1080947480969297944) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 1080969475899916352) (lf 105565935550638) (lf 105565935550638)) (node (lf 61030076801067) (lf 1130485978969063432) (lf 61030076801067) (lf 61030076801067)) (node (lf 900803497686532120) (lf 7010429357724455305228) (lf 900803497686532120) (lf 900803497686532120))))) (node (node (node (node (lf 155659) (lf 85771235721244) (lf 738667310608580620) (lf 155659)) (node (lf 87046201075363972919820304) (lf 83569997873176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 117659958853718) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235950) (lf 1130494775330652172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 221195) (lf 12214952062) (lf 999883785980543002) (lf 221195)) (node (lf 15503581351) (lf 1035937875927564316) (lf 15503581351) (lf 15503581351)) (node (lf 13624688778) (lf 1026943867054456890) (lf 13624688778) (lf 13624688778)) (node (lf 1941693) (lf 137999447556128) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 7114162187) (lf 122052770775110) (lf 1204243)) (node (lf 11879702695) (lf 1008900880974053420) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151126) (lf 126457259704392) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195173) (lf 138002668781648) (lf 3195173) (lf 3195173))) (node (node (lf 10268893321) (lf 136348771008632) (lf 10268893321) (lf 10268893321)) (node (lf 105015642742935) (lf 1026919677798481972) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 1035953272982896726) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391845) (lf 747672310840082440) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 94567328858156) (lf 675621313871790100) (lf 1204363)) (node (lf 2617548835) (lf 83571340165144) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 1080989267109216356) (lf 15369543813) (lf 15369543813)) (node (lf 132507057660081) (lf 1130494775867523092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6346382602072256233604) (lf 105562445021248) (lf 7453277329477995986980) (lf 6346382602072256233604)) (node (lf 1400875) (lf 1026906483659063324) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 963875879145537600) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 1130514568285077542) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 126458199195659) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8855446056262632734764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769369) (lf 109959619362888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3309873) (lf 8190984947447971807240) (lf 3309873) (lf 3309873))) (node (node (lf 85232590957989897410068490) (lf 774702707247513624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039961) (lf 98964502954036) (lf 2039961) (lf 2039961)) (node (lf 1035953273856082082) (lf 125352782102618) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359091) (lf 8191210127429340741640) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 98965106819124) (lf 720658409657204758) (lf 4630814725)) (node (lf 1351717) (lf 7379508363183486566428) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1080969471201902650) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023603) (lf 137998776188950) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 105561572507659) (lf 909820590197129258) (lf 1187979)) (node (lf 26941055131661) (lf 7379508371979579588652) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 126456722833472) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 1130507971886301232) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 7114276875) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 100067638345780) (lf 12953460881) (lf 12953460881)) (node (lf 794653) (lf 136347495645260) (lf 794653) (lf 794653)) (node (lf 3375425) (lf 7010438362724686807048) (lf 3375425) (lf 3375425))) (node (node (lf 86322065875085) (lf 100065759297560) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 15436529722) (lf 35738356244527) (lf 35738356244527)) (node (lf 135255904018658) (lf 125352782151780) (lf 135255904018658) (lf 135255904018658)) (node (lf 3408255) (lf 999873890375893000) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 12214919244) (lf 82469278236694) (lf 1122439)) (node (lf 15369412773) (lf 85767007715356) (lf 15369412773) (lf 15369412773)) (node (lf 13960290440) (lf 7114162234) (lf 13960290440) (lf 13960290440)) (node (lf 16577781943) (lf 1130517866014703642) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 1117002667811340360) (lf 999903577189843006) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 94563100737580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 109957203198024) (lf 5839151171) (lf 5839151171)) (node (lf 3211543) (lf 1130534361105285182) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 126459139154020) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856932) (lf 7896071253637961613364) (lf 169328347856932) (lf 169328347856932)) (node (lf 105785658228184424395685918) (lf 15436070988) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293515) (lf 720650711867850760) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 1035933477612552216) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 1008916279908368456) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545428901930) (lf 1130494775062216712) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 83568923705351) (lf 7674512144379207122956) (lf 83568923705351) (lf 83568923705351))))) (node (node (node (node (lf 548883) (lf 126454307282972) (lf 792710506137124876) (lf 548883)) (node (lf 106113677893785) (lf 963853889181499416) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235375299) (lf 125356540199002) (lf 15235375299) (lf 15235375299)) (node (lf 131407076245678) (lf 1130511268005314572) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 9328869434) (lf 7674701306558673305632) (lf 1269899)) (node (lf 8486322024707295297670) (lf 85767947386908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 15435907130) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640382) (lf 1130500274499485732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659219) (lf 136348770959436) (lf 999913472794493008) (lf 10134659219)) (node (lf 12819226795) (lf 1116987273641558060) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568553951382) (lf 1035951073020084296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711))) (node (node (lf 10805780617) (lf 7379400274593406222360) (lf 10805780617) (lf 10805780617)) (node (lf 1499317) (lf 1116991671688069172) (lf 1499317) (lf 1499317)) (node (lf 123709957996704) (lf 126458199523414) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309929) (lf 765686708141637640) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597587) (lf 126455381057580) (lf 720657310145576980) (lf 1597587)) (node (lf 3422871587) (lf 1008889887871205400) (lf 3422871587) (lf 3422871587)) (node (lf 12027628456416746422278) (lf 15436529790) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1085498367919390896) (lf 137998641971220) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 774704907278172292) (lf 1008911878707740736) (lf 90166933372964) (lf 774704907278172292)) (node (lf 58827831861283) (lf 1116978477548650524) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 126456722718784) (lf 16040730831) (lf 16040730831)) (node (lf 3318163) (lf 137999850209318) (lf 3318163) (lf 3318163))) (node (node (lf 10268876947) (lf 1117010364661170262) (lf 10268876947) (lf 10268876947)) (node (lf 11216124835161333661712) (lf 1026915281496997932) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12691900407449987498008) (lf 117653784674380) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3424565) (lf 5903624711100845686792) (lf 3424565) (lf 3424565))) (node (node (lf 10403070090) (lf 810731500911099928) (lf 10403070090) (lf 10403070090)) (node (lf 1414164371814629418) (lf 1080990366486626356) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603338648727339076) (lf 15436071002) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375481) (lf 8191237149027105013768) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 1008905281637974068) (lf 6493992586751244533782) (lf 13221568645)) (node (lf 55528894275589) (lf 8264952078723155656732) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874309) (lf 1008916274136809530) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 1130525562327777302) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 963880280480464968) (lf 96762929397808) (lf 1433739)) (node (lf 97318390292645) (lf 900819992575541292) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 105561572720704) (lf 132506252353737) (lf 132506252353737)) (node (lf 3293453) (lf 1130517867491098672) (lf 3293453) (lf 3293453))) (node (node (lf 10256777031044682629126) (lf 136347495645195) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827497320592) (lf 126456052482100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332690034775) (lf 123152416637004) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 675614716802023432) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 1080963976328511512) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705583) (lf 900825490804768832) (lf 69823216705583) (lf 69823216705583)) (node (lf 135255904018598) (lf 15436071018) (lf 135255904018598) (lf 135255904018598)) (node (lf 117656804573195) (lf 1071931485487693832) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 9739988966106397196292) (lf 12214919258) (lf 999881586957287446) (lf 9739988966106397196292)) (node (lf 125906229436549) (lf 1080949679992553500) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829174317131) (lf 117653784674362) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528440295513) (lf 1130534358689366042) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5436219409) (lf 117657073008716) (lf 107758045675588) (lf 5436219409)) (node (lf 1433647) (lf 1080958476085575724) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 1080973869248512072) (lf 14430134419) (lf 14430134419)) (node (lf 3326231) (lf 138002265882694) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 15435907083) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685058213) (lf 1035933479491600436) (lf 12685058213) (lf 12685058213)) (node (lf 15034212566) (lf 136347898544204) (lf 15034212566) (lf 15034212566)) (node (lf 3244369) (lf 6272631650169745866760) (lf 3244369) (lf 3244369))) (node (node (lf 1318945) (lf 900803494398197784) (lf 1318945) (lf 1318945)) (node (lf 12953575601) (lf 1117002670965456968) (lf 12953575601) (lf 12953575601)) (node (lf 15906676909) (lf 137997836664840) (lf 15906676909) (lf 15906676909)) (node (lf 1026904287253135384) (lf 8781316788803793485836) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1138821) (lf 100067101990956) (lf 999876089399001100) (lf 1138821)) (node (lf 123708011454621) (lf 9150548914451132366872) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 12214845530) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856716849) (lf 137998105247756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 24740957921293) (lf 7114014731) (lf 87966836375584) (lf 24740957921293)) (node (lf 1450151) (lf 85769021128732) (lf 1450151) (lf 1450151)) (node (lf 5436465227) (lf 8456585274) (lf 5436465227) (lf 5436465227)) (node (lf 17249018049) (lf 1130517866685792292) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 117653784674311) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1035945573582815276) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1035953272043372616) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195179) (lf 5682227753418909384712) (lf 3195179) (lf 3195179))) (node (node (lf 50029859676187) (lf 702645111867277336) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499289) (lf 8412679166894570913844) (lf 1499289) (lf 1499289)) (node (lf 1859683) (lf 123152416637018) (lf 1859683) (lf 1859683)) (node (lf 3441003) (lf 792708305905909768) (lf 3441003) (lf 3441003)))) (node (node (node (lf 872488965) (lf 94566456066055) (lf 81369766608916) (lf 872488965)) (node (lf 12013838499) (lf 1080990364607578136) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1117024661198012528) (lf 1646665) (lf 1646665)) (node (lf 974947) (lf 1130534358286712852) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 126456723234880) (lf 91265371258918) (lf 385041)) (node (lf 90068884532267569981440010) (lf 9150593952646429409308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978771065200842) (lf 105561572606016) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3514795) (lf 1130511270018580522) (lf 3514795) (lf 3514795))) (node (node (lf 86321931657349) (lf 123151745499143) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686383) (lf 1080958476085968940) (lf 16174686383) (lf 16174686383)) (node (lf 6376087579) (lf 117654858416204) (lf 6376087579) (lf 6376087579)) (node (lf 3391803) (lf 666607517547266056) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 8412526029114077249560) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 1080962875072053300) (lf 12953559221) (lf 12953559221)) (node (lf 130307497435301) (lf 1117024657037197402) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473785) (lf 74772696842248) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 126455917928500) (lf 765694405930991638) (lf 11074183301)) (node (lf 15369281699) (lf 100066027585564) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1080973869248479290) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023543) (lf 1130493676758532122) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 1008916274136809479) (lf 882809985267433534) (lf 1695919)) (node (lf 130303739125925) (lf 1026920782142144556) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670280) (lf 1026926275271098432) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 3244303) (lf 1130534360165761072) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 8456454155) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 100067638755380) (lf 3959840787) (lf 3959840787)) (node (lf 52232909938767) (lf 126459138834508) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227975) (lf 5903651732698609958920) (lf 3227975) (lf 3227975))) (node (node (lf 846763051944411276) (lf 1008889885857628184) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372719) (lf 1008911881861857344) (lf 106115691372719) (lf 106115691372719)) (node (lf 66527500738633) (lf 131949851967594) (lf 66527500738633) (lf 66527500738633)) (node (lf 100065759780888) (lf 6051198665889813790732) (lf 100065759780888) (lf 100065759780888)))) (node (node (node (lf 9740205143287027277830) (lf 125356540518500) (lf 720660608680460314) (lf 9740205143287027277830)) (node (lf 1324083581831888902) (lf 864776896402423836) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979639883) (lf 1080981565829988410) (lf 58829979639883) (lf 58829979639883)) (node (lf 206716307046488) (lf 1130500274231050272) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14026940557) (lf 123151745384459) (lf 107759119564868) (lf 14026940557)) (node (lf 7449485359) (lf 864785693569187884) (lf 7449485359) (lf 7449485359)) (node (lf 14094467220) (lf 8412679177889687191624) (lf 14094467220) (lf 14094467220)) (node (lf 3244315) (lf 138004682096710) (lf 3244315) (lf 3244315))) (node (node (lf 10330320810210796666888) (lf 136354878021752) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12282388647) (lf 8265042163909842763828) (lf 12282388647) (lf 12282388647)) (node (lf 1843297) (lf 117654858448982) (lf 1843297) (lf 1843297)) (node (lf 3227993) (lf 738665111585325064) (lf 3227993) (lf 3227993))) (node (node (lf 53328528777241) (lf 8855337958876459368472) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559201) (lf 125356540198988) (lf 12953559201) (lf 12953559201)) (node (lf 62129856929871) (lf 1130525561388253192) (lf 62129856929871) (lf 62129856929871)) (node (lf 1116976279532273688) (lf 675616914617319436) (lf 1116976279532273688) (lf 1116976279532273688)))))) (node (node (node (node (node (lf 155653) (lf 100066028249116) (lf 720652910891106316) (lf 155653)) (node (lf 53330676293657) (lf 1008889885857775640) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 117659958722646) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058063) (lf 1130488178260787212) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7379382255801213173892) (lf 12214952042) (lf 855768597501820954) (lf 7379382255801213173892)) (node (lf 12282290339) (lf 7896107269240841109532) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 131948912263226) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 1130517866417356832) (lf 2056381) (lf 2056381))) (node (node (lf 14027071633) (lf 15435661323) (lf 122052099637318) (lf 14027071633)) (node (lf 7449468967) (lf 900814491930394668) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 963880279876485192) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244321) (lf 1130534361910591562) (lf 3244321) (lf 3244321))) (node (node (lf 10268893333) (lf 8456585227) (lf 10268893333) (lf 10268893333)) (node (lf 12282290327) (lf 963869282075770932) (lf 12282290327) (lf 12282290327)) (node (lf 53332689952801) (lf 1008923971389489238) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 6494001586253917896712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 94567328743468) (lf 5682272796012252938260) (lf 1204359)) (node (lf 1008911880453062808) (lf 83569997987864) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15369576645) (lf 123157517156448) (lf 15369576645) (lf 15369576645)) (node (lf 132507192107217) (lf 1130488178797658132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 81000834017453136196747268) (lf 900825487650652224) (lf 7010528450110397169700) (lf 81000834017453136196747268)) (node (lf 1351817) (lf 8265105201110486532124) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 900825485704495168) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 1130500274633703462) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 1008923973604081750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 1080958476085837868) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882073) (lf 1117019164847833160) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211569) (lf 630578719320277000) (lf 3211569) (lf 3211569))) (node (node (lf 85231410240267290920763402) (lf 7895981166252251250712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2039989) (lf 98963160776756) (lf 2039989) (lf 2039989)) (node (lf 15369789603) (lf 125351439925338) (lf 15369789603) (lf 15369789603)) (node (lf 3408241) (lf 855758700689211400) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483134469) (lf 900818886352863239) (lf 7010456384819777716246) (lf 2483134469)) (node (lf 12013887651) (lf 774704903854850076) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 1008911876090232890) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056439) (lf 1130496975025029142) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 1116998269764829248) (lf 855777394668585002) (lf 647199)) (node (lf 95668988559498) (lf 1080990364876013596) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750363153) (lf 8855401031261475225664) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260681) (lf 1130525563669954602) (lf 3260681) (lf 3260681))) (node (node (lf 12147990677) (lf 15436144730) (lf 12147990677) (lf 12147990677)) (node (lf 106114751766673) (lf 100067638198324) (lf 106114751766673) (lf 106114751766673)) (node (lf 745549) (lf 15435776076) (lf 745549) (lf 745549)) (node (lf 3277119) (lf 6051207670890045292552) (lf 3277119) (lf 3277119))) (node (node (lf 88521223397525) (lf 100065759150104) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 12214550586) (lf 12684992669) (lf 12684992669)) (node (lf 129757741613220) (lf 1080990369707851876) (lf 129757741613220) (lf 129757741613220)) (node (lf 3416479) (lf 909801898499457032) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 105565330604043) (lf 855766398478565398) (lf 188423)) (node (lf 11611185285) (lf 1080963976596946972) (lf 11611185285) (lf 11611185285)) (node (lf 114912455598217) (lf 123151745384506) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130775) (lf 1130511268944838682) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 126457260105800) (lf 909831584239665214) (lf 3288473613)) (node (lf 130303739076749) (lf 100067101884460) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 1080969471202246720) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195157) (lf 138001460691006) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 123154363039840) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 98963160514612) (lf 12282388627) (lf 12282388627)) (node (lf 69825364418591) (lf 15435907148) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195211) (lf 693629115311538184) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 7896071238244798824472) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 109963377213512) (lf 12819284142) (lf 12819284142)) (node (lf 61030076604459) (lf 1130488177992351752) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571944030232) (lf 7231790286609372577804) (lf 83571944030232) (lf 83571944030232))))) (node (node (node (node (lf 286731) (lf 963856091224653852) (lf 7453250294686092181516) (lf 286731)) (node (lf 87046201075363972919787536) (lf 1080947480969445400) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 1080981570527821910) (lf 14161584323) (lf 14161584323)) (node (lf 1080995317645164718) (lf 1130496974353940492) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 352267) (lf 105557411708939) (lf 84669375381530) (lf 352267)) (node (lf 15503646887) (lf 9150485866255372320796) (lf 15503646887) (lf 15503646887)) (node (lf 113263322349706) (lf 126459138834490) (lf 113263322349706) (lf 113263322349706)) (node (lf 140754267504828) (lf 1130534359092019232) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1543675923) (lf 131950724382796) (lf 130849266532422) (lf 1543675923)) (node (lf 12819243183) (lf 1026915279751970860) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 1080973869248626760) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162407) (lf 1130534362313244752) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 6346382606463792283672) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322663) (lf 126455917412404) (lf 135802505322663) (lf 135802505322663)) (node (lf 141302345490593) (lf 8855464093750886432854) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424613) (lf 747672311913824264) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 1008900880973791239) (lf 8191029990041315360788) (lf 1335435)) (node (lf 2885984291) (lf 8412724187497681911832) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 125356540412004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141303419117745) (lf 1130496974890811412) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 702640716170477700) (lf 963875882433953856) (lf 792723700276658212) (lf 702640716170477700)) (node (lf 32438747504683) (lf 126454306914332) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 105559156686912) (lf 7449862223) (lf 7449862223)) (node (lf 3252619) (lf 1130517866820010022) (lf 3252619) (lf 3252619))) (node (node (lf 29138736029701) (lf 126458199629910) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 1008900882987483180) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426767385) (lf 9150666034429723279432) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326257) (lf 630578721601978376) (lf 3326257) (lf 3326257))) (node (node (lf 85772310036618) (lf 810731499703140376) (lf 85772310036618) (lf 85772310036618)) (node (lf 1116998272919437464) (lf 1008905281033994292) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1876069) (lf 15435907162) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 855758702970912776) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 98961147199499) (lf 8191075027137100775446) (lf 9463472261)) (node (lf 29140078338083) (lf 810733699934355484) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964745) (lf 105561572507706) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056419) (lf 1130514567211335702) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 109960223096904) (lf 93465468403754) (lf 1187975)) (node (lf 24741897609229) (lf 810742496027377708) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 105560230543424) (lf 123709085573321) (lf 123709085573321)) (node (lf 3195149) (lf 1130511270421233712) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 9329000538) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174817457) (lf 963870387895713844) (lf 16174817457) (lf 16174817457)) (node (lf 630813) (lf 8456454220) (lf 630813) (lf 630813)) (node (lf 3408193) (lf 675614715594063880) (lf 3408193) (lf 3408193))) (node (node (lf 103914386186389) (lf 1026920780799967256) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244511) (lf 12214681658) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108016365720846502) (lf 1080989263351119972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441023) (lf 74773770731528) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 12214952012) (lf 999881586957139990) (lf 1237127)) (node (lf 15369281669) (lf 963856087936090140) (lf 15369281669) (lf 15369281669)) (node (lf 114362699776136) (lf 131948912148538) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577650871) (lf 137999044771866) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 109960223506504) (lf 104460584681534) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 94564040261676) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761491) (lf 1008916274136842312) (lf 1761491) (lf 1761491)) (node (lf 3227927) (lf 138001863196740) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 125351439925259) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856916) (lf 864790090541957172) (lf 169328347856916) (lf 169328347856916)) (node (lf 105785658223678075989245982) (lf 136347495776332) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342667) (lf 720650713075810312) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 864774699795087384) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 1026930678417883208) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630361895557480490) (lf 1130496974085505032) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83572212580376) (lf 666609716570521612) (lf 83572212580376) (lf 83572212580376))))) (node (node (node (node (lf 548899) (lf 1116978478555529244) (lf 855760901994168332) (lf 548899)) (node (lf 123705863938201) (lf 8265105198911463276568) (lf 123705863938201) (lf 123705863938201)) (node (lf 1017928978064244931) (lf 15436529754) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1974385) (lf 137998105100300) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 125351036928011) (lf 855771896036704288) (lf 1400971)) (node (lf 11879637157) (lf 1008892084881031196) (lf 11879637157) (lf 11879637157)) (node (lf 5167996997) (lf 131956831289402) (lf 5167996997) (lf 5167996997)) (node (lf 1720444884563509310) (lf 1130507971080994852) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094675) (lf 9060728908) (lf 114356189331536) (lf 10403094675)) (node (lf 16040452267) (lf 94566456328236) (lf 16040452267) (lf 16040452267)) (node (lf 135254360342678) (lf 1008916274808094792) (lf 135254360342678) (lf 135254360342678)) (node (lf 3309863) (lf 138004682096744) (lf 3309863) (lf 3309863))) (node (node (lf 720660063086346376) (lf 7895909108658213191704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581239) (lf 98964502839348) (lf 1581239) (lf 1581239)) (node (lf 140752589668512) (lf 1080981566769725526) (lf 140752589668512) (lf 140752589668512)) (node (lf 3342697) (lf 765686709349597192) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597603) (lf 94567328989228) (lf 855765297758978068) (lf 1597603)) (node (lf 6644097059) (lf 1035953268822147096) (lf 6644097059) (lf 6644097059)) (node (lf 12027664485213765386246) (lf 131953610063978) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9445818464107209818288) (lf 1130514567077117972) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 139275) (lf 1026926277217255488) (lf 909817290588504100) (lf 139275)) (node (lf 90067113590792198824411146) (lf 85770363420700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 105560230428736) (lf 14966972619) (lf 14966972619)) (node (lf 3350935) (lf 1130534359494672422) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626131) (lf 117656804900950) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 126455380787244) (lf 11879702701) (lf 11879702701)) (node (lf 12691900403601495359512) (lf 1008923970718318668) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3473717) (lf 7010429355525432049672) (lf 3473717) (lf 3473717))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629402) (lf 126455917822004) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603338648727339044) (lf 131948912394330) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408249) (lf 882780300735184904) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 1026919677798285323) (lf 738672808166719510) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 1035926880811122716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 1026930672914726970) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 137998776467478) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 963880277192015883) (lf 96764003139632) (lf 1695883)) (node (lf 103915728511147) (lf 100067101474860) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085524113) (lf 8412724209487914467392) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326221) (lf 138000521166896) (lf 3326221) (lf 3326221))) (node (node (lf 100615582834835) (lf 136348770959450) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466419) (lf 100067638591540) (lf 1466419) (lf 1466419)) (node (lf 69825498701915) (lf 1080987063388209228) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227973) (lf 8191029983444245594120) (lf 3227973) (lf 3227973))) (node (node (lf 720662262378037388) (lf 100065759707160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823216705567) (lf 105565330702400) (lf 69823216705567) (lf 69823216705567)) (node (lf 1108016365720846502) (lf 1117024664419238000) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 123154362793995) (lf 5534689831825006821388) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 79791760533807327459983364) (lf 12214952026) (lf 82470352125974) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 85770363158556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 1008923970718318650) (lf 50032947060803) (lf 50032947060803)) (node (lf 1693419988264484952) (lf 1130493677161185312) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9731940489) (lf 6040420359) (lf 107759119417412) (lf 9731940489)) (node (lf 3288719403) (lf 94566456180780) (lf 3288719403) (lf 3288719403)) (node (lf 14161584277) (lf 1117002666804346952) (lf 14161584277) (lf 14161584277)) (node (lf 3424537) (lf 138002668585030) (lf 3424537) (lf 3424537))) (node (node (lf 48930482233365) (lf 131956831477872) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685058197) (lf 864790091615698996) (lf 12685058197) (lf 12685058197)) (node (lf 15034212558) (lf 1008923970718351446) (lf 15034212558) (lf 15034212558)) (node (lf 3342673) (lf 6493992579054663139336) (lf 3342673) (lf 3342673))) (node (node (lf 35736342749209) (lf 8265042148516679974936) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 109963377623112) (lf 12953575585) (lf 12953575585)) (node (lf 131957302001836) (lf 1130514566271811592) (lf 131957302001836) (lf 131957302001836)) (node (lf 126454038847512) (lf 6051207673089068548108) (lf 126454038847512) (lf 126454038847512))))) (node (node (node (node (lf 1204357) (lf 94561892663303) (lf 76972793839628) (lf 1204357)) (node (lf 123708011454617) (lf 963853891597418520) (lf 123708011454617) (lf 123708011454617)) (node (lf 11953832472922519257092) (lf 1026943872557416544) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129454063665) (lf 1130525561656688652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 9329000506) (lf 87967910117408) (lf 42334217805837)) (node (lf 11879637129) (lf 1080949679992700956) (lf 11879637129) (lf 11879637129)) (node (lf 5436465223) (lf 131949851967546) (lf 5436465223) (lf 5436465223)) (node (lf 17248952545) (lf 1130525563267301412) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013723795) (lf 117656804606038) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1008900880974168108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 9150611991234194735176) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244331) (lf 5903588682303826657288) (lf 3244331) (lf 3244331))) (node (node (lf 50029725442067) (lf 8855139800492854706200) (lf 50029725442067) (lf 50029725442067)) (node (lf 2039991) (lf 1035945574119686196) (lf 2039991) (lf 2039991)) (node (lf 7181475939) (lf 1080987063388209242) (lf 7181475939) (lf 7181475939)) (node (lf 3457387) (lf 7453277314084833198088) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409359877) (lf 94567329153068) (lf 999880487445512212) (lf 1409359877)) (node (lf 15235063971) (lf 126454038773784) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 131953610178672) (lf 44535120453701) (lf 44535120453701)) (node (lf 974899) (lf 1130488178931875862) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 105560230330379) (lf 91266445000742) (lf 647185)) (node (lf 783720904639398026) (lf 1008892086894460956) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712209) (lf 963875879414054976) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 138000118366250) (lf 3383707) (lf 3383707))) (node (node (lf 10537345173) (lf 123151745499147) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607919) (lf 1116987273641803820) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107521051) (lf 1117010363385823308) (lf 6107521051) (lf 6107521051)) (node (lf 3440955) (lf 8191020976244990836744) (lf 3440955) (lf 3440955))) (node (node (lf 1946378253) (lf 1035926880542687256) (lf 1946378253) (lf 1946378253)) (node (lf 12953559213) (lf 105565330604090) (lf 12953559213) (lf 12953559213)) (node (lf 129757741859012) (lf 131949851967578) (lf 129757741859012) (lf 129757741859012)) (node (lf 3506553) (lf 999873890375745544) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 98965375500340) (lf 765694407004733462) (lf 13221666949)) (node (lf 99517413499043) (lf 900819991501799452) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333810761) (lf 1117002666804314170) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523817079) (lf 1130494776270176282) (lf 8523817079) (lf 8523817079))) (node (node (lf 927837190414745734) (lf 1008916276754251848) (lf 882809986475393086) (lf 927837190414745734)) (node (lf 97318390243469) (lf 126456052416556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 8855464081656258527296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260687) (lf 1130511271360757822) (lf 3260687) (lf 3260687))) (node (node (lf 819738705199775878) (lf 9329164378) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282405043) (lf 900818886352912436) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451415) (lf 125351439925324) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 6493947543058389352456) (lf 3260743) (lf 3260743))) (node (node (lf 846764701413179532) (lf 1026904284635545624) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105565935550638) (lf 1026926280371372096) (lf 105565935550638) (lf 105565935550638)) (node (lf 66528037642313) (lf 136347898544234) (lf 66528037642313) (lf 66528037642313)) (node (lf 100065759813656) (lf 6124985642184786214924) (lf 100065759813656) (lf 100065759813656)))) (node (node (node (lf 110511187370117) (lf 15436529799) (lf 720660609754202138) (lf 110511187370117)) (node (lf 161630826807302) (lf 8265006121918684200988) (lf 161630826807302) (lf 161630826807302)) (node (lf 58829979607107) (lf 123151745499194) (lf 58829979607107) (lf 58829979607107)) (node (lf 17249018103) (lf 1130507970812559392) (lf 17249018103) (lf 17249018103))) (node (node (lf 10805715081) (lf 123154631229516) (lf 111056580591686) (lf 10805715081)) (node (lf 3154468903) (lf 900814488574951468) (lf 3154468903) (lf 3154468903)) (node (lf 1605780) (lf 1035945575461863496) (lf 1605780) (lf 1605780)) (node (lf 3277083) (lf 1130517869235929162) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421454868) (lf 15436144766) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12282388631) (lf 1035937877538177076) (lf 12282388631) (lf 12282388631)) (node (lf 6510338137) (lf 1080981565830021206) (lf 6510338137) (lf 6510338137)) (node (lf 3342681) (lf 8191093033839028895752) (lf 3342681) (lf 3342681))) (node (node (lf 35736342732817) (lf 9150485864056349065240) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953460897) (lf 15436529740) (lf 12953460897) (lf 12953460897)) (node (lf 69826572574799) (lf 137997836943368) (lf 69826572574799) (lf 69826572574799)) (node (lf 83571944439832) (lf 6051225687487578062860) (lf 83571944439832) (lf 83571944439832)))))) (node (node (node (node (node (lf 286725) (lf 864776894657298439) (lf 720652912099065868) (lf 286725)) (node (lf 87045020344130017658339344) (lf 1026904284635693080) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 1008923976489762902) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058031) (lf 1130491476795719692) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1138699) (lf 131953610285168) (lf 8191210137324945391642) (lf 1138699)) (node (lf 15503515811) (lf 900805693421453340) (lf 15503515811) (lf 15503515811)) (node (lf 113263322349706) (lf 136347495645242) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105581) (lf 137999447425056) (lf 2105581) (lf 2105581))) (node (node (lf 14027202705) (lf 15436177484) (lf 6980042822) (lf 14027202705)) (node (lf 7449600047) (lf 963864884029259820) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1008916274136957000) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277089) (lf 138002668650576) (lf 3277089) (lf 3277089))) (node (node (lf 88520954929289) (lf 9329164394) (lf 88520954929289) (lf 88520954929289)) (node (lf 16577388711) (lf 98962086920244) (lf 16577388711) (lf 16577388711)) (node (lf 53332287299617) (lf 9150593984532266614870) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342687) (lf 7010510420318724866056) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1335431) (lf 963864887317676076) (lf 5903633724897170210836) (lf 1335431)) (node (lf 1008911880453030032) (lf 1080947480969560088) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13490495621) (lf 126459139506276) (lf 13490495621) (lf 13490495621)) (node (lf 141303419363537) (lf 1130491477332590612) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 95118293082253) (lf 900825487919087680) (lf 7453250307880231714852) (lf 95118293082253)) (node (lf 1450121) (lf 8855401011470265925660) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 8855337980866691924032) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 1130507971215212582) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 1026938372113596502) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 1116987273641672748) (lf 62125695672337) (lf 62125695672337)) (node (lf 66526963769417) (lf 126457259999304) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 7674476113383164837896) (lf 3244337) (lf 3244337))) (node (node (lf 85232590831888008332066826) (lf 8412490000317058220056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581209) (lf 1080962874132348980) (lf 1581209) (lf 1581209)) (node (lf 15504007363) (lf 1080989262411497562) (lf 15504007363) (lf 15504007363)) (node (lf 3457393) (lf 7453340364479616499720) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 900818890849321012) (lf 693636811892932630) (lf 2483200005)) (node (lf 15235113123) (lf 1035922482764546076) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 126456722620474) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023651) (lf 1130500273559961622) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 1116998270033264704) (lf 93464394514474) (lf 647215)) (node (lf 1417261) (lf 9150666010240467468316) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1008911876090445888) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 138000118644778) (lf 3293449) (lf 3293449))) (node (node (lf 12147925125) (lf 15435776011) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 864791196093382708) (lf 132504104607917) (lf 132504104607917)) (node (lf 745501) (lf 7114276940) (lf 745501) (lf 745501)) (node (lf 3309887) (lf 6272568599774962565128) (lf 3309887) (lf 3309887))) (node (node (lf 88521223397517) (lf 864791194214334488) (lf 88521223397517) (lf 88521223397517)) (node (lf 864795044384964764) (lf 123157516910650) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 131407143526567) (lf 1117019166726881380) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359103) (lf 936823495189987336) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 105565331218496) (lf 8191210135125922136086) (lf 319495)) (node (lf 15369347237) (lf 1116992773615976476) (lf 15369347237) (lf 15369347237)) (node (lf 13960290500) (lf 125351037075514) (lf 13960290500) (lf 13960290500)) (node (lf 16712130743) (lf 137999044624410) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 1080973869248479239) (lf 936853182003937342) (lf 5435957261)) (node (lf 6936768500368374268044) (lf 864785690750566444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 105561572851776) (lf 1728595) (lf 1728595)) (node (lf 3227925) (lf 1130525565012131902) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 123153758814219) (lf 18143619768341) (lf 18143619768341)) (node (lf 819754100241744018) (lf 7379562419573154644020) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 105784551419033653416149022) (lf 131956831289420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 8191047997842755108872) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 864774697379168280) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 963880283634581576) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098570) (lf 1130491476527284232) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 83572212465688) (lf 666609715362562060) (lf 83572212465688) (lf 83572212465688))))) (node (node (node (node (lf 548875) (lf 85771235835932) (lf 765688908372852748) (lf 548875)) (node (lf 87046201075363972785569808) (lf 1116976278525280280) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235326147) (lf 117659959017558) (lf 15235326147) (lf 15235326147)) (node (lf 131957436039342) (lf 1130500272888872972) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 614411) (lf 9328754746) (lf 747685504979615776) (lf 614411)) (node (lf 127005875298467) (lf 900805695837372444) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 125351439925306) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438225983) (lf 1130494776941264932) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 136348502523980) (lf 111057654448202) (lf 1812111379)) (node (lf 16040468655) (lf 126455380541484) (lf 16040468655) (lf 16040468655)) (node (lf 135254830145746) (lf 1117002666804461640) (lf 135254830145746) (lf 135254830145746)) (node (lf 3211559) (lf 138004682096728) (lf 3211559) (lf 3211559))) (node (node (lf 10805780629) (lf 6641530511643681980440) (lf 10805780629) (lf 10805780629)) (node (lf 9076653868811560468630) (lf 98963160662068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345375905) (lf 126458199359574) (lf 141302345375905) (lf 141302345375905)) (node (lf 3457381) (lf 6494019600652427411464) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 1026915282369413164) (lf 693635711173345300) (lf 1597579)) (node (lf 3422855203) (lf 1008889886529028120) (lf 3422855203) (lf 3422855203)) (node (lf 47834058006599) (lf 15436529770) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153054011731837136) (lf 1130500273425743892) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 774698310208405636) (lf 105559156588551) (lf 855774095059959844) (lf 774698310208405636)) (node (lf 58827831877675) (lf 85769021243420) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 1008911876090331200) (lf 14027448523) (lf 14027448523)) (node (lf 3285391) (lf 137999850078246) (lf 3285391) (lf 3285391))) (node (node (lf 83417800140907063963435012) (lf 1080981567373705302) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191824) (lf 1035953270164324396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12691900407449987498056) (lf 1080973870188331080) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375413) (lf 5534689829625983565832) (lf 3375413) (lf 3375413))) (node (node (lf 10470252682) (lf 7084360455804573614104) (lf 10470252682) (lf 10470252682)) (node (lf 34638576115755) (lf 1035953270701195316) (lf 34638576115755) (lf 34638576115755)) (node (lf 57731139264549) (lf 131956831289434) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424627) (lf 882780298453483528) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 98965375254580) (lf 720658410730946582) (lf 10000343173)) (node (lf 55528894275619) (lf 7896017197248293535772) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259986953) (lf 109956263641146) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056403) (lf 1130517865746268182) (lf 2056403) (lf 2056403))) (node (node (lf 1433745) (lf 109960491532360) (lf 855780692129726512) (lf 1433745)) (node (lf 26941055082509) (lf 810742496966901804) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595529) (lf 1080969471202115648) (lf 132505178595529) (lf 132505178595529)) (node (lf 3244301) (lf 138000521019440) (lf 3244301) (lf 3244301))) (node (node (lf 84023517438318590189256710) (lf 131948912263175) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 100067638460468) (lf 16174686353) (lf 16174686353)) (node (lf 1567305452923486236) (lf 1026943867054456908) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3440961) (lf 7453160220494521352200) (lf 3440961) (lf 3440961))) (node (node (lf 88521223348365) (lf 126456052252696) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 131953610063930) (lf 69823350956091) (lf 69823350956091)) (node (lf 130857387704486) (lf 131956831289450) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539327) (lf 1071931485487562760) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1368199) (lf 117659959091286) (lf 82470351978518) (lf 1368199)) (node (lf 99517413499013) (lf 85767947239452) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 136347495530554) (lf 1663051) (lf 1663051)) (node (lf 1117028512710705334) (lf 1130525562596212762) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 3288604689) (lf 109960491941960) (lf 999903577860980798) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 126455380394028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 1026930672914759752) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 138001863344196) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 1117018061242564708) (lf 48930482233367) (lf 48930482233367)) (node (lf 1387137825643986964) (lf 8265006135112823734324) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025162959) (lf 8456585292) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178833) (lf 8191075019440519381000) (lf 3178833) (lf 3178833))) (node (node (lf 6375596055) (lf 900803493458673688) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 109963377459272) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177957) (lf 1130500272620437512) (lf 16175177957) (lf 16175177957)) (node (lf 1008889888475185176) (lf 8191020978444014092300) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978478823964700) (lf 882782497476739084) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 8412679151501408124952) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 12214681690) (lf 1613893) (lf 1613893)) (node (lf 62129856913489) (lf 1130514566540247052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 15436177466) (lf 8191210140623480274976) (lf 1663115)) (node (lf 1368229) (lf 1026906483658948636) (lf 1368229) (lf 1368229)) (node (lf 5167996941) (lf 15436070970) (lf 5167996941) (lf 5167996941)) (node (lf 17249018097) (lf 137999715713060) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013707411) (lf 8456339467) (lf 122052770775128) (lf 12013707411)) (node (lf 12819226791) (lf 8265105209906579554348) (lf 12819226791) (lf 12819226791)) (node (lf 135254830145686) (lf 9150593976835685220424) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326247) (lf 5460866824533992112136) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 8264843990133075312664) (lf 1269787) (lf 1269787)) (node (lf 12953510041) (lf 963869282344288308) (lf 12953510041) (lf 12953510041)) (node (lf 1153045214564843680) (lf 1026943867054456922) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359083) (lf 8191120055436793167880) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7158066364012550996100) (lf 1080958477897957420) (lf 855765298966937620) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 8855464059666025971736) (lf 11208532131) (lf 11208532131)) (node (lf 12027664488512367419398) (lf 136351656640618) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1153054011731607728) (lf 1130517865612050452) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 139271) (lf 1026926277485690944) (lf 90166933520420) (lf 139271)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1080969471202000960) (lf 16040714443) (lf 16040714443)) (node (lf 3449251) (lf 1130500274902138922) (lf 3449251) (lf 3449251))) (node (node (lf 10537312403) (lf 117656200593419) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 1080990365949755436) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987383320) (lf 1026938369496236108) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3522869) (lf 666607516339306504) (lf 3522869) (lf 3522869))) (node (node (lf 18143888236565) (lf 810731501850624024) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 98964503085108) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1603336999258325028) (lf 136347495776346) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424633) (lf 909801896486158344) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 1026919680415924276) (lf 747680007421476886) (lf 11074117765)) (node (lf 11611185315) (lf 8855247889082935050268) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 126457259556922) (lf 57730333745221) (lf 57730333745221)) (node (lf 1728691) (lf 1130534358420930582) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 963880280748900424) (lf 909823887658270768) (lf 1433735)) (node (lf 97318390292621) (lf 963870387358842924) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178546321) (lf 1008911878103760960) (lf 132505178546321) (lf 132505178546321)) (node (lf 3162383) (lf 1130525564072607792) (lf 3162383) (lf 3162383))) (node (node (lf 118207768879251) (lf 8456454151) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 1080963978207559732) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701911) (lf 1117015860944044108) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 675614717875765256) (lf 3162439) (lf 3162439))) (node (node (lf 846764701413228692) (lf 83567984459800) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11732417495893935505438) (lf 963875885588070464) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66528037642341) (lf 131956831404144) (lf 66528037642341) (lf 66528037642341)) (node (lf 702645113813434392) (lf 5682263784414951669772) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 9740205138888510980100) (lf 123157517230176) (lf 999881587628425238) (lf 9740205138888510980100)) (node (lf 1368103) (lf 864776895462899740) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1026938369496236090) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307161192) (lf 1130494776672829472) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805715085) (lf 6040420363) (lf 936856480538820676) (lf 10805715085)) (node (lf 3288719399) (lf 864785691555921964) (lf 3288719399) (lf 3288719399)) (node (lf 1720516) (lf 109959619117128) (lf 1720516) (lf 1720516)) (node (lf 3490073) (lf 16845045830) (lf 3490073) (lf 3490073))) (node (node (lf 48929945329673) (lf 131956831289355) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148056213) (lf 900818886621462580) (lf 12148056213) (lf 12148056213)) (node (lf 123160269340878) (lf 1026938369496268886) (lf 123160269340878) (lf 123160269340878)) (node (lf 3359063) (lf 738665110377365512) (lf 3359063) (lf 3359063))) (node (node (lf 18143888220177) (lf 8412616101106624823320) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691323553) (lf 12214550604) (lf 106115691323553) (lf 106115691323553)) (node (lf 1957999) (lf 1130517864806744072) (lf 1957999) (lf 1957999)) (node (lf 126454038880280) (lf 6272568601973985820684) (lf 126454038880280) (lf 126454038880280))))) (node (node (node (node (lf 1335429) (lf 94567328596012) (lf 909804096448970764) (lf 1335429)) (node (lf 123708011454609) (lf 1008889885857890328) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495683) (lf 126458871070816) (lf 13490495683) (lf 13490495683)) (node (lf 1657386792662138960) (lf 137998105378828) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 80999653353768227677749252) (lf 131948912001035) (lf 909815091565248544) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 1116978477548535836) (lf 1368201) (lf 1368201)) (node (lf 6376005711) (lf 7896107289032050409536) (lf 6376005711) (lf 6376005711)) (node (lf 17248952513) (lf 137999715991588) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161207443) (lf 117657073041494) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1026915279752085548) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 1026930674659786824) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309867) (lf 6051162634893771505672) (lf 3309867) (lf 3309867))) (node (node (lf 50031738724379) (lf 9150287705672744402968) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711606425) (lf 8855401024664405458996) (lf 16711606425) (lf 16711606425)) (node (lf 6778806339) (lf 1117015860944044122) (lf 6778806339) (lf 6778806339)) (node (lf 3162479) (lf 792708307113869320) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483101701) (lf 100067638861876) (lf 81370840350740) (lf 2483101701)) (node (lf 11476983971) (lf 1080947481909264408) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 900825483422728250) (lf 48933166964805) (lf 48933166964805)) (node (lf 811059) (lf 1130491477466808342) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 105562445267008) (lf 999890383050309670) (lf 253963)) (node (lf 783720904639398026) (lf 1035953269090582556) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62127843434573) (lf 8265105220901695832128) (lf 62127843434573) (lf 62127843434573)) (node (lf 3178761) (lf 1130514568553513002) (lf 3178761) (lf 3178761))) (node (node (lf 10268876933) (lf 123154631229530) (lf 10268876933) (lf 10268876933)) (node (lf 12953460909) (lf 94566456573996) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 117656200593484) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473723) (lf 666607518621007880) (lf 3473723) (lf 3473723))) (node (node (lf 18143888187405) (lf 8855247886883911794712) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 109963377180730) (lf 12953559197) (lf 12953559197)) (node (lf 129757741858980) (lf 136347898544218) (lf 129757741858980) (lf 129757741858980)) (node (lf 3539321) (lf 74773770584072) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 792716002487304214) (lf 13221798021)) (node (lf 125905692565667) (lf 100066027733020) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 109959619084346) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147479) (lf 1130496975293464602) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1008916274136809483) (lf 104459510792254) (lf 1187857)) (node (lf 130304007577765) (lf 100067101720620) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080978823360086160) (lf 1026926276613275712) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3293455) (lf 138001460543550) (lf 3293455) (lf 3293455))) (node (node (lf 963853893275631750) (lf 126458870685792) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170915) (lf 98961147248692) (lf 12148170915) (lf 12148170915)) (node (lf 69825364451407) (lf 1080989262411497548) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293511) (lf 7010456377123196321800) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 126454038216728) (lf 2214846491) (lf 2214846491)) (node (lf 12886466742) (lf 126456723587136) (lf 12886466742) (lf 12886466742)) (node (lf 1621357445551784008) (lf 1130480481410842632) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 864774700399067160) (lf 6272559594774731063308) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 13490004101) (lf 15436529803) (lf 6272631660065350516762) (lf 13490004101)) (node (lf 161631296610310) (lf 864776897476165660) (lf 161631296610310) (lf 161631296610310)) (node (lf 99739700883462732043010058) (lf 125351037190202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181909238) (lf 1130511269347491872) (lf 17181909238) (lf 17181909238))) (node (node (lf 11879456905) (lf 125351037075467) (lf 111057654333510) (lf 11879456905)) (node (lf 4228243499) (lf 7896107278036934131756) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 963880278534307912) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 138002265997386) (lf 3293467) (lf 3293467))) (node (node (lf 10330573015638421438472) (lf 15436070923) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292327) (lf 8855337974269622157364) (lf 12819292327) (lf 12819292327)) (node (lf 6510338081) (lf 1117010363385856086) (lf 6510338081) (lf 6510338081)) (node (lf 3178845) (lf 738665112659066888) (lf 3178845) (lf 3178845))) (node (node (lf 53328528777233) (lf 900803496814116888) (lf 53328528777233) (lf 53328528777233)) (node (lf 17248559281) (lf 12214681676) (lf 17248559281) (lf 17248559281)) (node (lf 69826438324303) (lf 1130534357481406472) (lf 69826438324303) (lf 69826438324303)) (node (lf 83572212875288) (lf 6493947545257412608012) (lf 83572212875288) (lf 83572212875288)))))) (node (node (node (node (node (lf 548869) (lf 864776899422322716) (lf 7453223273088327909388) (lf 548869)) (node (lf 87046200935750735069642768) (lf 126454038364184) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 1026938374999277654) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235982) (lf 1130493675819008012) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 106507) (lf 136351656796280) (lf 84669375234074) (lf 106507)) (node (lf 12282355879) (lf 8265042150715703230492) (lf 12282355879) (lf 12282355879)) (node (lf 13826089098) (lf 8456454202) (lf 13826089098) (lf 13826089098)) (node (lf 2105533) (lf 1130525562998865952) (lf 2105533) (lf 2105533))) (node (node (lf 7674638256168252833928) (lf 7114162183) (lf 130849266401350) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 94564040409132) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1026930672914874440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293473) (lf 1130525566220091472) (lf 3293473) (lf 3293473))) (node (node (lf 10805780631) (lf 131949851967499) (lf 10805780631) (lf 10805780631)) (node (lf 105015642841255) (lf 1008905279020564532) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490641) (lf 1008923972731666518) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375461) (lf 747672309632122888) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 94564040146951) (lf 7010438369321756573716) (lf 1597575)) (node (lf 1335331) (lf 1116976278525394968) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 125356540248164) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507191877809) (lf 1130493676355878932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95118293049477) (lf 105562176585792) (lf 765702102512386084) (lf 95118293049477)) (node (lf 96768164659336) (lf 1008892084881145884) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 900825487046672448) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 137999849930790) (lf 3219847) (lf 3219847))) (node (node (lf 29138736029715) (lf 126458199597142) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446929) (lf 94566456442924) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287234073) (lf 1080973869248757832) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260721) (lf 630578720528236552) (lf 3260721) (lf 3260721))) (node (node (lf 85232590957989897477251082) (lf 1035922482496110616) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2040001) (lf 1116991671688183860) (lf 2040001) (lf 2040001)) (node (lf 15504007331) (lf 1117018059967332442) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 855758701897170952) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 98961147199495) (lf 8191048005539336503318) (lf 4630683653)) (node (lf 8338730055520019054755) (lf 819754098697338908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 105560230330426) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 1130507970141470742) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 105562176995392) (lf 909820589123387434) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 819754099771080748) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 1026926274868363328) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 1130534359763107882) (lf 3326217) (lf 3326217))) (node (node (lf 6641530511650192507012) (lf 15436177498) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132503030833297) (lf 900819993112412212) (lf 132503030833297) (lf 132503030833297)) (node (lf 794701) (lf 131948912263244) (lf 794701) (lf 794701)) (node (lf 3350935) (lf 6493929528659879837704) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638235) (lf 900819991233363992) (lf 103914654638235) (lf 103914654638235)) (node (lf 1564735) (lf 125356540198970) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 126459139047524) (lf 135805726941351) (lf 135805726941351)) (node (lf 3383707) (lf 936823496263729160) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 109963377696840) (lf 855766399552307222) (lf 581639)) (node (lf 12148056197) (lf 100066028142620) (lf 12148056197) (lf 12148056197)) (node (lf 13490487432) (lf 15435661370) (lf 13490487432) (lf 13490487432)) (node (lf 16577781975) (lf 1130514567479771162) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214731785) (lf 1080973869248479243) (lf 8191291221909447508030) (lf 2214731785)) (node (lf 8707709976289488486564) (lf 900814488306401324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 963880277192048712) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 138001460822078) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 126459139121252) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 864790089602433076) (lf 1482805) (lf 1482805)) (node (lf 105785658228184424664121374) (lf 136354877866060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260747) (lf 693629116385280008) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 8265006119719660945432) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 109963377328200) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545429098538) (lf 1130493675550572552) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 963853892201398296) (lf 7453151215494289850380) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 286739) (lf 1008892087498440732) (lf 7231916387398939181068) (lf 286739)) (node (lf 88521223381137) (lf 83571340050456) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161633475) (lf 123157516910682) (lf 14161633475) (lf 14161633475)) (node (lf 1080995317645164718) (lf 1130507969470382092) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1155211) (lf 9060433978) (lf 792721501253402656) (lf 1155211)) (node (lf 127005875364007) (lf 963856087936237596) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436448843) (lf 1080989262411497530) (lf 5436448843) (lf 5436448843)) (node (lf 1720444884563640414) (lf 1130496975964553252) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812127763) (lf 136347495530507) (lf 1071967769371279434) (lf 1812127763)) (node (lf 11745452199) (lf 1080958476085723180) (lf 11745452199) (lf 11745452199)) (node (lf 122060220809366) (lf 109959619231816) (lf 122060220809366) (lf 122060220809366)) (node (lf 3227943) (lf 138003608305758) (lf 3227943) (lf 3227943))) (node (node (lf 10268876937) (lf 702645108646051864) (lf 10268876937) (lf 10268876937)) (node (lf 12953510069) (lf 1080962874132234292) (lf 12953510069) (lf 12953510069)) (node (lf 140752589668560) (lf 1080990368768327766) (lf 140752589668560) (lf 140752589668560)) (node (lf 3539301) (lf 7010528434717234380808) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 126455381024812) (lf 693635712381304852) (lf 1335443)) (node (lf 2886000675) (lf 9150593950447406153752) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 131956831862896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011731837104) (lf 1130507970007253012) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 774704907479523466) (lf 105562445135936) (lf 90165859631140) (lf 774704907479523466)) (node (lf 58827831894059) (lf 1080949679992815644) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 1026926274868248640) (lf 14966989007) (lf 14966989007)) (node (lf 3293443) (lf 1130525563401519142) (lf 3293443) (lf 3293443))) (node (node (lf 10182728842672787832836) (lf 1117010364392734806) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333678096) (lf 1026915280154820652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12691792317210438467608) (lf 1117002667207360584) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3391797) (lf 5682263782215928414216) (lf 3391797) (lf 3391797))) (node (node (lf 85772310036618) (lf 7379508360984463310872) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638576050203) (lf 1026919679543509044) (lf 34638576050203) (lf 34638576050203)) (node (lf 57731139018789) (lf 136354877866074) (lf 57731139018789) (lf 57731139018789)) (node (lf 3252619) (lf 882780299661443080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 98965375369268) (lf 6272631657866327261206) (lf 11074084997)) (node (lf 55528894341157) (lf 810733700873879580) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 963880277192015930) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056371) (lf 137998776336406) (lf 2056371) (lf 2056371))) (node (node (lf 1695889) (lf 963880277192015879) (lf 855780693203468336) (lf 1695889)) (node (lf 1351104630041640972) (lf 810742499382820908) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353743) (lf 1116998268757950528) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260685) (lf 1130514568956166192) (lf 3260685) (lf 3260685))) (node (node (lf 10256777027746147745798) (lf 131950724382810) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 132504104607889) (lf 1008906384169500724) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826911) (lf 126458870366284) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 7674521149379438624776) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638229) (lf 100065759543320) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823350956079) (lf 136351656640570) (lf 69823350956079) (lf 69823350956079)) (node (lf 135255434215590) (lf 136354877866090) (lf 135255434215590) (lf 135255434215590)) (node (lf 83571943604235) (lf 999873891047030792) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1122313) (lf 117659959124054) (lf 8191291199919214952470) (lf 1122313)) (node (lf 125905692565637) (lf 1008892084880883740) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 8456339514) (lf 50033081294923) (lf 50033081294923)) (node (lf 2039929) (lf 137999044902938) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 117656804573260) (lf 936856480001867844) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 94565114003500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 126457259589704) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 1130525565414785092) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 125352782102539) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347742228) (lf 8412580087702768582708) (lf 169328347742228) (lf 169328347742228)) (node (lf 123160269340878) (lf 1117024657037197388) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211601) (lf 720650714149552136) (lf 3211601) (lf 3211601))) (node (node (lf 6375858207) (lf 7896107267041817853976) (lf 6375858207) (lf 6375858207)) (node (lf 12953575613) (lf 1080973873946427464) (lf 12953575613) (lf 12953575613)) (node (lf 16175177901) (lf 1130507969201946632) (lf 16175177901) (lf 16175177901)) (node (lf 1026904286984699928) (lf 666609717644263436) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 1106053) (lf 100067101212683) (lf 76971720097804) (lf 1106053)) (node (lf 123705863938193) (lf 8855401009271242670104) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150531) (lf 136351656640602) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856913457) (lf 1130517865075179532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 7114014727) (lf 855771897110446112) (lf 1155085)) (node (lf 11208532105) (lf 126454306799644) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 131948912394298) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 1130514568150859812) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161191059) (lf 9329164364) (lf 130849266532440) (lf 14161191059)) (node (lf 16040452263) (lf 8412679162496524402732) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 1008916276150272072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162411) (lf 5534653800828964536328) (lf 3162411) (lf 3162411))) (node (node (lf 32437673631771) (lf 8412417942723020161048) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688375) (lf 8265105214304626065460) (lf 16711688375) (lf 16711688375)) (node (lf 140752589553824) (lf 126458870366298) (lf 140752589553824) (lf 140752589553824)) (node (lf 3391851) (lf 765686710423339016) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1089541) (lf 1116987274916986924) (lf 909808493555925012) (lf 1089541)) (node (lf 11476967587) (lf 126454038609944) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 12214845546) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1153054011597390000) (lf 1130525562193559572) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 253969) (lf 126456723202112) (lf 855775194571587622) (lf 253969)) (node (lf 90068884532267570048622602) (lf 1035951070067294236) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040845519) (lf 1116998268757835840) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 1130507971483648042) (lf 3482023) (lf 3482023))) (node (node (lf 12147925139) (lf 117657073336406) (lf 12147925139) (lf 12147925139)) (node (lf 12953460911) (lf 126455380951084) (lf 12953460911) (lf 12953460911)) (node (lf 6376087627) (lf 126458199195724) (lf 6376087627) (lf 6376087627)) (node (lf 3359035) (lf 7674512142180183867400) (lf 3359035) (lf 3359035))) (node (node (lf 18143888236557) (lf 8264952076524132401176) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 9150666023434607001652) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603338648727093284) (lf 8456585306) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3449251) (lf 936823494653034504) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 126455917895732) (lf 6494019608349008805910) (lf 13221601413)) (node (lf 12148056227) (lf 810733703289798684) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 109958276907066) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126035161941164210) (lf 1130491477735243802) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695879) (lf 109960491647048) (lf 96764003287088) (lf 1695879)) (node (lf 95119232770189) (lf 100067101589548) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 1035953271506501696) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211535) (lf 138000521297968) (lf 3211535) (lf 3211535))) (node (node (lf 118209782161559) (lf 9060728922) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 1116992775226589236) (lf 3557187603) (lf 3557187603)) (node (lf 69825498701903) (lf 123153758814284) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211591) (lf 8781325793804024987656) (lf 3211591) (lf 3211591))) (node (node (lf 846764701413228684) (lf 83568923983896) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11732696719070832476190) (lf 105565330817088) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 62129454227529) (lf 136354877915256) (lf 62129454227529) (lf 62129454227529)) (node (lf 810731505138958360) (lf 5903624713299868942348) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 9740205143286557491204) (lf 123157517262944) (lf 720660607472500762) (lf 9740205143286557491204)) (node (lf 1324083581831888902) (lf 7896071240443822080028) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829174300739) (lf 126458199195706) (lf 58829174300739) (lf 58829174300739)) (node (lf 206716307161176) (lf 1130496975696117792) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 9328869452) (lf 936856481612562500) (lf 11879456909)) (node (lf 4228259887) (lf 864785692495446060) (lf 4228259887) (lf 4228259887)) (node (lf 1720468) (lf 8265105225299742343240) (lf 1720468) (lf 1720468)) (node (lf 3195163) (lf 138003608223814) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 136354877988984) (lf 48930482233353) (lf 48930482233353)) (node (lf 846776247694688404) (lf 7896107282434980642868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14967029966) (lf 126458199228502) (lf 14967029966) (lf 14967029966)) (node (lf 3178841) (lf 7453223270889304653832) (lf 3178841) (lf 3178841))) (node (node (lf 35736342732825) (lf 1035937875659128856) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559217) (lf 123157516910668) (lf 12953559217) (lf 12953559217)) (node (lf 69826572574827) (lf 137997836812296) (lf 69826572574827) (lf 69826572574827)) (node (lf 1080947482513244184) (lf 6493929530858903093260) (lf 1080947482513244184) (lf 1080947482513244184))))) (node (node (node (node (lf 1597573) (lf 900814492802809900) (lf 76972793987084) (lf 1597573)) (node (lf 864779649611399312) (lf 1026904284635807768) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907571876035) (lf 123157516992608) (lf 125907571876035) (lf 125907571876035)) (node (lf 1657386792662138928) (lf 1130534357749841932) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 81000833945388945089052676) (lf 136348770959418) (lf 999887084515426336) (lf 81000833945388945089052676)) (node (lf 1450149) (lf 85770363306012) (lf 1450149) (lf 1450149)) (node (lf 7449747535) (lf 8265042170506912530496) (lf 7449747535) (lf 7449747535)) (node (lf 17248821441) (lf 1130534359360454692) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013756563) (lf 1008923973335646294) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 126455380656172) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882121) (lf 126457259835464) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391789) (lf 6272523563778688778248) (lf 3391789) (lf 3391789))) (node (node (lf 50031738740763) (lf 7379472332187444281368) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581237) (lf 1008905279020679220) (lf 1581237) (lf 1581237)) (node (lf 15504023779) (lf 123153758814298) (lf 15504023779) (lf 15504023779)) (node (lf 3244399) (lf 792708308187611144) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630585349) (lf 864790088797028363) (lf 999880487445659668) (lf 4630585349)) (node (lf 12013854883) (lf 774704901707366428) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 105558217064506) (lf 57729259987013) (lf 57729259987013)) (node (lf 679987) (lf 1130493676490096662) (lf 679987) (lf 679987))) (node (node (lf 253959) (lf 1080969472745799744) (lf 91266445148198) (lf 253959)) (node (lf 95669055742090) (lf 1026906485403975708) (lf 95669055742090) (lf 95669055742090)) (node (lf 62127843418185) (lf 8412679173491640680512) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211529) (lf 1130517867088445482) (lf 3211529) (lf 3211529))) (node (node (lf 12147957909) (lf 125351037190155) (lf 12147957909) (lf 12147957909)) (node (lf 11879686289) (lf 1080958477025542188) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 123151745499212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 5682272789415183171592) (lf 3522875) (lf 3522875))) (node (node (lf 2214830101) (lf 9150395792063801491480) (lf 2214830101) (lf 2214830101)) (node (lf 12685058221) (lf 12214435898) (lf 12685058221) (lf 12685058221)) (node (lf 125909249589412) (lf 1026943868799320160) (lf 125909249589412) (lf 125909249589412)) (node (lf 3187075) (lf 909801897425715208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 98964502642699) (lf 792716003695263766) (lf 1105927)) (node (lf 125906229436579) (lf 100066027847708) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874249) (lf 117653516156986) (lf 57729796874249) (lf 57729796874249)) (node (lf 8523800663) (lf 1130500273828397082) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 126457259556871) (lf 999903577189695550) (lf 1140957193)) (node (lf 103915728511117) (lf 1080963977670688812) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670224) (lf 126456722964544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326223) (lf 1130514569895690302) (lf 3326223) (lf 3326223))) (node (node (lf 963870386017198214) (lf 126458870718560) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12148170899) (lf 1026919677798334516) (lf 12148170899) (lf 12148170899)) (node (lf 69825364451359) (lf 1117018059967332428) (lf 69825364451359) (lf 69825364451359)) (node (lf 3342663) (lf 693629114103578632) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 83569997725720) (lf 2214846487) (lf 2214846487)) (node (lf 12886466734) (lf 105565330948160) (lf 12886466734) (lf 12886466734)) (node (lf 1621361844068098120) (lf 1130484879457419272) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 900803497418096664) (lf 6493920523659648335884) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 13490069641) (lf 12214919274) (lf 6493992588950267789338) (lf 13490069641)) (node (lf 1324083581831888902) (lf 864776898818342940) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291179273090748661770) (lf 15435776058) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105595) (lf 137999447277600) (lf 2105595) (lf 2105595))) (node (node (lf 14026940553) (lf 125353654517836) (lf 114355115524166) (lf 14026940553)) (node (lf 7449468971) (lf 1035937877001306156) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 8855401035659521736776) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178785) (lf 1130525565817438282) (lf 3178785) (lf 3178785))) (node (node (lf 88520954929301) (lf 15436177534) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292311) (lf 9150485879449511854132) (lf 12819292311) (lf 12819292311)) (node (lf 53332690018385) (lf 117656200626262) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277151) (lf 8781388844198808289288) (lf 3277151) (lf 3277151))) (node (node (lf 53330676293661) (lf 963853888912982040) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 131953610063948) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13503521126143666798638) (lf 1130484879725854732) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 774704907143184412) (lf 693631313126834188) (lf 774704907143184412) (lf 774704907143184412)))))))
set_option maxRecDepth 524288 in
private def p35670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdf41f28e551d6605ac11791c2a30b02fc58a8ec7019a0344178831506163acc76c822f058e0b2474f8e1f00aa02a40d9918507ba0f941f98e8b238a472e1518dfca38b470c0b1817102d638e472a811102b5470e07691ab00ca081437f86a30e1609e28c2c0cd01a22c5476380bf06163b641638e9f0592387c02a80a9062a3acc11782f106fe39541518dfd23823a2c0e281cd2309470603282770e161a8c35e80e9235646e40b5800300e146e6032816b2367052c8cdc277231f1bb43d08710a30b39c408781e500ca38e41518dfd02ce00ec074912b829601c458bc6e710771efc35e47ff8e020abe3e086e2817f02fc8c283dc817f47141f28b151d8e1ffc5758b21055e20a441380bf011644aa3ffc0bf162a3b1c04587ff107220ec5798b3d055e2c5c1f291c52257033406c830b1db2466c5a0c3f31d152c5e1ee837f162a3b1c3ff83dd167a2bcc05f918f162e39548e0839b07220e642738b41159e26a432e911f06aa44ac3d891b18f8e1ea258ac09323611ffe8d983e5162a02fc04591b91e221ffc06680d101b20bc418a830b1d663b6403291c28fff022c1f2806b07c60e247598065045e0bec13b870b0e1e1a8c35587210db21ffc76c91cb06511ffe05f834907ea3a2c3ff80db092e12bc06380ef1e151ffe7458683011e024470f81d71ce206dc3ff51b9811646cc58a806b017e46448dc83e307123acc032822f05f609dc38786ab0db2031c06e91cb07ea3a2c07080ef1c3e3c2c04791a701b639c4256853f1e05472e06e8ed901c603a470f8dfd2393023c8e3c04b015946e606880d9234e46e28d9d1b3162b02fc72a8b151e22471c1ef80d9062215dc76384fd238347048c5c109021e462a8e3cb151e22395403180bf07ca471406680d101b20bc418583111db23b1c04591c3a336467474591391e15452604a9148962b395403180bf2322156c58a808d0a7e39c404881b12362042476391c107ca470c8e2c39307c5470e04881ad017e033406c82f106163b648cd91a51d16038c0e28e1ea383018c1ef82f1062a054475991bf8dde08bc8dec27723771ac43894b158aa6156c2a7867f0c9a190c78180950a2e2c5429c8e71035a06c4018848b01b212b41ef82190b2946e6738853f090e3c0a8dbc7c90f2f1f0c3cb51b58e26031c35886dca3670dfc1ee51b186220afa05fd1ab1d1602fc73881e51caa46be1bf91ad87e60f7205fd1ab1d1602f405b8091035a070c0d981c51c72387c020809d0d961a9c39191ab1d16030405b80bf07be0f941fa83291db146ae0ee81df1ce239548d4c091234d065e1178276817f030405f80d101b20c54185831123523acc76c8ec71e2208bc2bb857309fa065c1ee82770e221ab437691ab1ce206c408481190226395471c814f02d23c328d5c1e523330dfc72a4197818202f405b83e523560ca4738872103ba1a8c745871704320acc0cf81971485463e8c283dd07ca1e948cc80d101b20bc418a830b06223acc76c8ec700ca08bc045918f016e0ca439086a30e2e0acc8d48f110ae646ac738819f03ba065c7458219148546ae0d681b10432046474581df1ca946a60f681e91caa39c48d3c1190361463e1f2919b1d16467478591391e2246448d280e301d2387c6fe918f0159469619491a3818e4686390919f8f7e1b528cec0f106521c8435186d5018e126c77c519b81da0ca439087270d461ab436a8705018e464478885730af208240d99195035a39c28ccd18507c5465e20485baa32b06cc0da81b71c72387c8c9c053015146462538ef88f4b03341f146b78d6e1e928c7c6810c96013c02885c0a31b196c3489123a24619ca8c5d1871ce146161bf9184a313108c27a5187812206c28c2c37d1e1a193432586431caa172c2898b190a063be2893c65b224d2c5e58b837f15b12c5e72a8f0d0c9a190c2898ef90a062c5a8c1c31907bd1eb6317863709621842120c7ad0e6d08fe11f82410cad1aee35d87c4a303196c3495167a2ce1cda8bfc35522fb19dc8bdc36b22f31ecc397c7c30e5d1ad63da86b50e9a0fa235dc6bb0f6219da8bbc12506d545d634a867ca2e7196c33b5171847200d28b7c4eb028613da8b6c4eb22d704ec27b51698f8a1eb63e3872c8deb1eb432046b98d721bd28b3c7c70f611dd610c85968e631f1c3ba434f8f6e1cc219dc34f0676036a8b2c02f006216a28b1c30f0579458632284e38d2e19f226cc4d9019e138a8afc17f0222051a8aecd5922b735942ea8d66a2b345647e284451f7145668a78fc708923eda8abc32b22ab1c2c8a9c7bf0e4145461dd868aa29f116c2218fbc831701a407d818b010545363ad914b8f421bb211dc0d301ae00d211cc2390476195a8a4c4b30915451e07d8185043d45163168637061a450e25b80daa07712bc2b7502ba07e40ac281903aa28344e489d45158eaa1efc3b6450f8a2a191c287513f8cfe165a2c6c58d0d1544f62c3868aa27737cc29f8df884e302542048270a27316242578572890b01a407f8463010509c6256848484bf09c412f8034a26f14a433b513587861a2a899c3bd0d1544c618982be857708f415d512f8cea16cc896c7b30f131f0c3c4512b8b361902894c4cb09a6036a893c675224b1a44891c7b122431f1c3e2511f8cba148c33b41ab824206aa88ec4ed09de00d288dc3230c41446611e830f0521) (ReplayFast.packedGroup 6 0x2d438986b10eba0f648d78e7e87b310e42188435080613fc78284631dd902ce8ff80bf1d460194181922d07b2144405980dd0d5a01ac9188eb5045e48e4025922b1da203bc73c8185010610e49138ed504f21c4c358875d1d9a10d4924c4ff1da5489e1818065244e491e8de875ca44f48b4032922709663b347679245880e10c2915c04b045e46a472f8303247a1c3438986a70d6248ac3ae8ed5248712bc9168065246a3b3c920c57709fa3b3491fc407086d48f6181923b80ca09e291ccded01ce46bc73c522b811e1c643b1922b246a3b3c2f182b5058a02b291ac08f090d1ab628880dd016e0f6405f91ff1d460c0c0328e4524623ad411792351bda039c73c91cb1cbe09dc08787110d5a1bb40a5816302ce38b41f99237839a087a91ac3d92462144406e804b011e48ce341868123f70a8c8fd522f855a324a8fdc2e70159469e2038507086d14461ec808f23fe3a8c05f922f24623ad48f380d9234e14448fd51a7845e0c0c03282792352397c916830300ca1c3c38986ab0d621b643ae80c7234e07a473c8ed52272489c76852318622479a917c0890116397c75a9187062248a601782c2a3f748b41818065018e1b64355870f23af019413b8197044e3ad418882c28a23023c8d391fb08ff472c73c43d9817e48b48ff8ea3060601948ec8e0d162a021c75a83d907ba14448eb80c707c6034406c91a71cf211fc72291fb03da465476a82190ae511fe117830300ca46a472f81e91daa09e489c847f1da1469e0ee81df1cbe469c72251d7845e0c0c03291c08a230f641ee8e0d01c20fcc73c43d9a3fe02fc32586430b9648a47688ea323b22c5475a822f0606019413b87110d5a1bb438786ab0db21c3435387631c1a021c916864d0c86475c06380e101be39e46f6913907b23b5472282a31d220b2c76985110a022c62916c4a91d990f668d48e5f00d6476458a8eb51c1a021c32686432272040c76a84ab018e037c6f68185245648bc1ec80db005248b2917c185227246a403586830c9a190c8a381d9022248b6286815ca45712ac2568ecf1d9a178c203853f0905475e8eb91a91cbe07a40ee8ed5227239e2914cea323b22c5475a822f0606019413b87110d5a1bb438786ab0db2383404380e5093e031c8eb91a91cbe07a476a847f810e127c38986b10eba1c343538763244e12cc7678ecd0bc61244203847ea44f127c032857709fa3b4c76684430869475e75180651c8a47ec0ef81ed230e465473c8ed50212044c8eb8e2d09fa053c0b48ed2a44b186430b8f08a447042408791871cb94886038800302954836078849f24190cb619680c6a41f483c24f8df4a43f027419486cb243b1f04391521b812a12b406d5211a422031a90cc7af0dd5485e340867f0c5d485637592138f5e1b62908c6db2296052a907c2f9240637d4906c0c70c320cb636e832d0e531ac4394520b83ca07a47285209800e10c2903c5e31c954816044808b1cb9480e07880e91be9480604780aca3ff0c548fec37d07c547ee72f81e51c8947e672e81e51c85464e04781cd232547de3df86e6a3eb018c01e80e702d6477e03880c7233f467c35e4b418c2e3b1237dc7a10df502fe3418681017e477c0478b4106860c548f282e723e708f416151ab87e20df41ee434396823a7c759822900ca02fc16286830d020d0c05b80c123563a2c8e78ed905ce0c441ef83e523d50d0e05f83431db20c2c19e83de86872d0474f8eb30452477c04780bf0d061a0418e82e706220b0c01791871ce202241a191f101da46e474543438622477c04782c3004a0d0c24b80daa3e30bd48f7c065238b031c8e0c6d923331aac38782769683477c5a081b300aa0d0c8c5c08f015520ee41d870a96832d040b191df23823a2c8e58e71238a0a8c6fe8061017e0b6c76c82d71d8e0bcc8cc86a30dce1c2c0cb8eb3071239548c591ed83ca052a8cccb4102c6477c05f82db1db20a8c6fe80e900c2470474586bd00e200ec0c68e38968347148ef80bf05b63b641518dfd01d201848e08e8b05ae3b1c179834316820f7c10f8315039a3acc71c819700761c2c35186bd00e2059c8cc4b41a3822d028e5c1c5232947168e091ad1d1547068e591df017e0b5c76391e7062a3acc11780d505b63b6417991c107ba0f948e251c1a3be02fc16d8ed905ae3b1c11782f3238246628f5c32922aa09da8f4c7bf0e15479e1f1839307bd479618591e387e20f7a8f0c7c10ded477e05f91d906160f7c05f83f123b31a0c34082eb05de024c18891da868702fc3418681019203341ef834323b20bac8eec2ef23b708dc16151d9817e03341ef83431db20f943d280cf01920b1407c80f501e6121c7858e8b1bfa3c0c8d5837d00c2023475982f52339475e2bb857101b208641ef51d58f7e1d528e9c6f723a31f0436b51cf86160fd41ef51c3818e467c37f5195812206b28c2d195036e023c70f40bf962a3b1c05f8021004601a406580d5230e37f41ef91b91ce20fc4745919523863b6205fcb151d8e46148dc8e8b017e3b641f883dd06fe0df472a8eb300c608bc17d829f054a09dc74f8dfd0e1600f4073816b239b1a8c35e8070a3730fcc1ef40bf962a3b1c05f82c71d3e0b2470f8055011e0bcc8c28e8b23560a8c6fe91c3036602a43d281ad06fe0df47388e551d66043c11791b8a3870bcc1f183df06fe)) (q (ReplayFast.packedGroup 6 0x19405f84a5011a0ac405982f90d061a0416291d925160b9c1518ec51bd6185c07491a303be47e48e58e76a5174764047928724f602fc252808d016647fc340867f0c96190c18882c3237200bc1139187251247c4076862f0b963a2430b8dad1b9a11d46b2528983be079472b5287a4f602fc252808d056202cc8ff92871c86024c18882c3237200bc1138e3d230e03b471d81dd23e14a1e2f18e52a50b1c6490e832a9ca71a0433f864b0c8618bc2e5927d1ca54a0e1638e06831701340c55281807601c293dc0bf23fe02cc158927b1d42178c940517ba2f619d2940c6810cfe192c321862f0b9649fe758927d8c2e373293dce4100c6129404682f901260c4415f82c3058a00bc8c38e5b03ca46e473a80ed2346185c75852518f821b2a8d1d1a30655491607880e31d5648d470451b1811e2b0a3c3c64123621e1a91cc41509e948be07c921380aa02a28dac08b235f01948abc22f032e0ad43868eb98f821c6259bc5cb1b552cce909870e958703e4056483180ca065a158d1a9017e02cc17c91ff0d0219fc32586430ba63ae4418808f05620b141638ac307b218cc07c92351666178c5768e96966749ac9258dab0bfe1e7c355870f032e396c29d8ea895870b1c162808b24960be430c861724ae0c941568dd11b562b0c2fd80f91666031c0cf8e6e9667023c92586d90d561c3c0cb8e8d15db01540564ac38116492c7558ef31cd2065c25492450e1d0f669178dcc856320c475c808b23fe492c321864b0ba646a405f80b305f21a0433f82b11cb608bc0cb870b0e1a1a8c35387210e320ad42f18e67246a18cc73480f10c324942158c6811d720ac4418808b07b247fc92586430c96174c05f80b30cfe2ccc3198aed166e4894561513f8bee36c2561c08f23520be45618dcd1b5a324c6ea80a524aa17f4901848701b248e259bc08b1df649ac75480f10c3208bc8f88dad033e324a599ceb910620f648ff924b0c86192c2e991a9017e02cc17c80f9246a485c5768b33158649545224b338c2e3c02576c5e30a7636aa522cea91be6065c0749156856320c475c808b07b247fc321864b0ba646a405980bf0d0219fc58f8aed16662cdc93b82b10bc617f431980f9246a3aa4733819f033a47c452280ed01d249548a08e8090633ae404591ff2496190c32585d3235202fc05982f90d0647648d781d724f646d416480e3227e036441851b5811638247018e05032e03b40ee91b4906320c458f8aed166629142f1819d090e399a93dc49724d649e604a8486a4ef2ccc59b85f7166944fe17c8b1f15da2ccc59b85f724713ae68ff924b017e02cc17c913f24ca3a8475d8deb095203a475c8e0b24ea1ac2933c6d50f7e1b2275cd277227e49946f58ebb011e499c22384411d7e3ae407c8057015949de89f92651bd63aec8ec926724eb112c760513fa4ca0f648ff86430c96174c8d480bf01661a0433f8e5d227e03fc92a8b410c5e2b0a939c08f009602a2529ca4514a6093c55e5257992a17dc6484ac39b5a324c0ce8ac2a4ab01ac341924f010606140c081d4a49f1a0c025804d03b144fe05f8ebb07b247fc321864b0ba602cc340867f0c663afc30c8d2108863b021ecd1ff2496190c32585d3235202fc05982f90d061a0433f8439227e476458a83d91c163a8472e8ebb01c612a43588deb24ae18cc75f86191b5a324c0ce8ac3235e075a358c039241201d413c86bd00261a8c3aa843087b346a489f91d9162a481421c91ff0c86192c2e980bf0166493c1ec92550d6249c604a84ad090d0f6607680e901c638146ee913907b1493e92780f101c6385a89fc43923fe190c32585d3235202cc05f913f24ca481493392712406493a938c6b1246b12b491a46b185f249ac35880ed01d237946f18df32282178c6d5526b894a12a477846b1a4961ac47538e651de2065c2f1870f192236ac922c6ab033e49a2358d26b032e1c4c90486b11be61d74922526b9cb63aa42f18407192236ac218819f0d671d7c06386b30dbd482638587130d461ac435e875d2411499e8ff9265011e492c321864b0ba646a405f80b305f23a8475d8deb095203a493380f924d6036491a8ebd080e10c43aa875d0d461ac435e871324df01d4936c00504f149ae8d48e5d240a01ac06d84af04fa3b0c38781e90d5649a636c80c6a4cf1a0433f863324c14996188926386fe0f8a930d20305f2481472e8ebb1d7e37ac25486191b5a324c0cf925f818e1b5436c86a30d561af43ac9209a41201d289fc08124ae44fa92ec0c708621b6492dc7af0eb148e68d483df07ca0cbc39086a30daa1c2c063827d2471496616b82bea27f01ac326864306fe46bc1f1815f227e03642b9850ca4af118c32684f4a4ab10e4326924f08c613d2929c7130f061d72927c08b2496190c32585d305f21a0433f86332456493c0cb870b0e1e1a8c35587210db2494430c8ef31cd23c1c25481e9018d49466e68c93055a0caa927c08b05f23aac72d8eaf093e18640f4924d9b9a324c06382ad0dba1ca4195524b80ca019c753522b81160be4915849f0c3237346d68c93055a0cac39086a30daa1c2c06381972473067c72d522b9d563bcc0cb84a90e261ac43ae8431086a101c27e8efb096615da913c2790d5b089c16143d981da0f64288d1af1d0d0f6607680b505f20f640cb91af1ce90f6607880ed0176) (q (ReplayFast.packedGroup 6 0x3026325868117be4a741b4824925452b0e1d683c715850d661ac83c7075a0edc561c355139e46a437183cd253a2dcc1c88bde939f0b1472e809305820afc00e8237019a0c1c72c8e5f059a02b470143ad858a0aac1d689cf079a302494f8295053e378c72d8e6f1cbe0184074819705921c2c70187bf011e0154390832f0c362b0c7344c099cb22d4e32586810b7a2bb45ef8c27049e4a72576c39307222dcc1278cd8939f192c3408c3715da39641c889ce95db2614162829f0726397c67282c907ce380c72b80f515d9273e5da824f0b7a37221d6d1a901220eb41e386830c9e190c33f86e3079a2d4c1248295053e0e345ef929d074e0e941ff8c35139e0da432d81ad0e6a08643a88c1f0f7a44da5a9cb5307220e7c5ef4b53a352192c3408dd116a62f7c1d383a5186a273c60492a3849e16f46134c098c8619341b487350ea21ef488f8513181137463278643071a0e4c1458cde8dc7193c3218c37071a0a2c6e8435987660ed41ac8355055604b637191e702594a7e15282a31cbe0b1c72c412d858a39846f791a91c8e4a7c70780f324e607240e28e2f1cf605948d48e4701e649cc0e28e7b03be0724717806302961b9c37687bf0f421b84388812d032e011475282971d254a7e16582c91d260a8476446e3a53e398404891a91c8e4a8c73d81b12396044c7078e2f01be059c37152a3a352391c073816b0dc74a8403080710d7a1afc3df87c10e161b8c0cb8ea5025a383c16582c91d260a4c764412d81220724717812d036606b20e4c09103914a8604880390076383c71781c9822607240d7529fa5360f7c94ec393073e2d4a8f3d1e725370c6418580b2a32703d48c9529982d6059c71291cb1bfd1f163e387c523014a5e72e85e31ccd44ee89d8de28abf125c25a84b1096e157c8d280f11e0e3bec29f8e688abf067c2af8e6ca52319fc3409139096e4a3e31b860ca513192c32192878b9e1842941c4b101b54a0617982f51d4149fe925827d1d4149f693c8ef0a4f7129c75352778226461a713ce2702ca38fa918c06b2461493691b92458632479a91bc31d016548c61bf815aa4474a2471d81dd1c79480e73b81dd03be39748d48e42a3f30ad48ecc0c723a21c624bac9752506382a8d7c09306220b0c11391f09d630f941974e9d80ca09f2747c7af0e1d394e7218e2b1bd637360b3814a948b03a40718ddc92eb0b341648e8e8d831c0c355c7af0d811a8e032928087b305ac102432589523a9a158c063018e48540a840b3a3fe02fc325864301660be4158832507b23aa47209245012a018c2e98ea7095248c4750808b0d4639d48dc80d9091600c48c38e5b03ca043c06386d90d561bac0a8897189fa141c2bb8eae8d47022c254806305f21a0433f81df0c5e3ac430b924c8bff03c406343d980ca17fc19282b1017e02cc17c91ff0d0219fc325864325221a8c151862f0b9625c47258df31e02185c51c816b1d0246e41888ebd07b229124b8c2a30492019417c83c70d4e25c493b91d904c248d49128dd512ea36b46498bb10bfa468c1aa819f06d209041d94b358f8e1cda4b8d2310d4e0be44b8861724ae0ab47624971a52201946ea897514720f642fe8deb1d76390c762922302ce113473b8e2b0d6246e41f98e0b019a48da351c325016647fc05f86830d0219fc32586430c5e172c3518e9d2462185c1738e8f07b249da351c681054e1a0c351923105ce25c430b8ec5058e49da4b8c095166a0b1c1668e0b01e6471a351c22900ca0be434186811e0225c413c92770c2e1c2c17386a306221c848dc832b01da3a024b8c2c5058e2c5475e479f88963bf2353c0e901c6480c91a8ddc8bff0ac405f80b323fe394c8ff80b30c8602fc32585d30bfe1a0433f862f24fd17fe8ff86430c9602fc0598325235e0ac42ff80630ba6022c17c822f032e1c343538719056a1a0433f862f1b9917fe93e85ff24f63af22ffc063017e0be43258643012a174c1ef80d90622122c7508ebb006212a48c38cdf12e209f48fc870f0d561b643cf80c7064e17fa93ece4324f70c441ef51afa3fe192c32185d3072630b2671c0d924f12d0607680e91bc90c9605991ff017e2d042f191af01da0c941f9927c864b46bc93d8b41045e02fc2f18065011a02cc17c86810cfe065c38686a70e320ad419083250c5e338a8d7c0bf1682178c943927b094a023405982f923fe4a3c0ef91af24fa0fcc340867f0c96190c31785cb1b9b337c1918dcca52b1c64949c6a70e1a065a948c3a507320f7293ec6810cfe192c321862f0b9649f4744528f80ca0be4946c0c725171b648e4c6ab0e1e065a5a0d28724f6019405f84a5011a02cc17c928b162a47245a08e7703be031c36c86ab0e1e488c6f582a31d1e49b61148278a44701940ef80c70db21aac38786d50d461af40b5926d00e12d0605f80b305620234252927b250e4a2c8e48b41162a488c03282f923fe1a0433f864b0c8646e41f980cd01b20f741cc821f03664a348e581c31c1638ac1668e8f054618bc2e58ec51bd6185c0b38a38a51b02348fc8e5d018e1b5c36c86a70d561bdc37581a502a214fc27e85771d85472658a80dd01d2038c6f591c91c152d0658a8b4103be47e49468e769683019417c8b4123454a3658a9187022638ac8ca81b300ca0be48e58e0b0082027436486a30e1609f2945d28724f6) (ReplayFast.packedGroup 6 0x24c45d4cdf95860fb2168c09305a20b023d6c6c104091cde3d687369933018406f809d00e61aac3664c97821e052a646c3af056530de04582b2986b1ed40634c278c062f7e32586430b912ed68c3811303b52d8e0ba816f1c412d4e1e683e896770c1c1614b398f921ce63e18738965f018407381df040a052c90c87028da71d1c3694af9811e03dc16d921295870eb43a648bb847a0c3c16146af8f061aba44dce510d1a3952440c0c7233e01ca419d1c304111ed63d086da8f5b1eb471e81771bc11eb60b7816d1bc91cde7278e8502d637da391c6270c191c5e32d8674875b1edc3da42b78dba031a13ace612352391a0d6c35506d504b609683ad23ce09d48d482b71c8e1c5c73d81df00c63b244198683036206b401780230062044c0ed87ad1d6e1cdc4408ee90e46125c252848b1dbd1c8e179808b01da1c8a440ce7b1c8e190c33f864d110212c425b8ee11dca165476e85170b06141c6c148818cfe1a0406d860d01f218da39bcec91d6e0bcc41980d909163b7c39b8317236a3a9239bcec91d6e0bcc04580ed0e6e3ba23d6d1a91c8e077c0768063058603641788313090e3ba476f808d0e6f1294391d1a30c2e3b9a38bc833056e46a472380631d9206c40d691cb005e00c408981b31c1e38bc04380e30082027436586c90f821efc36b87230e2e1cdc16180d905e20c4c245832b1dd23b7c30c84a51dc2031c89c81ed1dc91cde70780871d923adc17982b5045e08ac75282951d25157e76486830cfe0f941ff81b1035a472c01781130366383c717808701c6010404e86cb0f821c8c19482f105e60b0c75b42b7a35220cc341864b0c8619fc340855f0e6e2b7415b83ff0362472c01782eb05de0b0c14a83130b9630b239bc8330d06193c3218681071a0a1c8f9829507260b9c44d455f90661a0c32786430d020f9444d855f071a0a1c8f987ac84eb479c730873704ea157e1f28b2e84eb04b48f38e610e6e2b741d68e5f05ee1a0c34082751cba48142af82e71cb60a8c1178de3056a03a443fc71722a60ca213ac67f0d060eb48f38e610e6e0adc1ff82751cbe04b418783131cb639c40328ac3186e0bdc1e9868d110239b490691391cd11cde13a83ad1cbe479c73082f7025a0a1c72d806507260e4443f82a9062639c439b8e5703c20f9c07688bb234a12a473247379ce2397c17b8ac30e6e33941e9868d1cda44e473488bb24192b0e7388e5f0cfe1a0464c868d1cda44e4734863313bf186464b47378c9a0f345da8355076e1cdc3e3872d130b0dac45ec12509ed226e5778b3d079a2be243fc0651cba48148ab4275a3ce0eb4096887f04ea396a43fce61106647cc2af887f15de2cf41e6839315f121fe34186810f59157e34186810f5a2b7215bcac3188d09d609683ad1066479c341867f04ea0adc1f283ff0726157a419c6830d02024c04782eb1065157e03283ad1cbe479c73082f7025a2f2c43f8c3711023054356870b0f7e1c8419480dd01e2036c734855f227239c43468e6c856f396c03283ad1cbe479c73082f7025a1a0c3408b3b1cae22f46408aef113622645e586ad0e261c3c1c883990f061ebc5b189df0d5e1c6c15b8e5d058600cc113823705de03d410f81cd1c461224634812b024e399c2398014917b2cec72b91e7167201ac72d83ad1cbe39840968ac3073222f406e80e901e2038c10f82251bc639a47019255011e44a245ec06505ee22f41e683cb130a1ab4389870b0f061efc36e87210656184c5a98983018d2d4e24b80db0c1a040c738849f1cd11ab603286ac917b019445e83290e4a1ebc38786ad832e09dc3568e5c9677479c72d8065075a397c73082f7025a0f9c07683290e4a1ebc387827c967339843278643071a2cbe5618bca8f5b0a5417343ad825a0eb41f8812d075a1d2694d83de875b0eb43d68e61165e0d0419e8ac30e920f346ec864b0d020a7c1cd8e6f0b7a376c2ea8dc88e931eb43a48e6e965f1eb473083ad167a0f3457c839315b91eb61d6864f0c8646a414c838d0f5a2b0c19e8adc958730dc1e68bde8f5b192c14f86810b7a46a4327864305320e3433f8ee715ba309c1a08c330baa19f461a47498c960a7c34085bd0e920a6432185cf19bd1d2619e83a706962ce459785d516750eb632586430532173c648412da3ce0eb4096864b0d021d2414f8e590b7a32341278b6307222f2a3a4d1a90c9e190c14c838d17950eb6096864f0c96190c34091e7075a46a43a48bcb071a0e4414a8b631d2216f41278c8c8e931d24623839317951d268d4864f0c8619fc3408323192e2f2c1c6828b050e1eb21d6ce5f025a479c730889b058a1d2406683ad1cb20b1c1668e5d1c060b0400e80ac912f08641ff43ad825a479c44d82c5052a2b0c72d8e611cbe0bdc44c8897075a39723a4c2f7025a226444d8897058a0afc72e82c71cb20a5472d83ad845e4a5415c43598cbe155434942aba30602ca096d1e7075a0d6439b87c70e9204b4764829f1d260fa45a9412d875a39848d48e47058a273c75b82ab06b21cdc3e3872d058e0b2470781c91c5e042c0968cd986aa0da2604d2791dbd2bb676f84a51dd1273e04889ce958708dc16049cf85821b8e0179186875b0d6439b87c70e5a2b0c1d683cd15d90eb61d683c70dc646a44e74b73844e0b02576c64b0d0230241c9839116e60da412485bd15d9)))) (q (q (ReplayFast.packedGroup 6 0x15dc27e9275085d4cee6e484af261e3afa13ed3290a224cd413e86a58a763bc213ec3050112079c03080c70db21ebc387847304fa3aa2239c08900c2031c36c87af0eb2101c239933701b215dc27e86a5085d4cde04986d50f7e1af403082c3046e3a3401e80750d4b112c7564473880e024c03080c70db21ebc3ac843709fa15dc06c82c3044e47120cdc09301120184063830705a20b5415f82c3058a089c0cd8ef10dae1f0435286d50f7e1b2404480611d2a384c01e84728337022403080c70dae1f0435286d50f7e1b2499b803d26723aa4704840703354ce603091c4a66f1b5c3e086a50daa1efc364808900c23a5c70384070072066e0cd809ca66b0c1404481e700c2031c36c87af0eb23af475d933380c2101c21b930f09fa3afc998c4af0aed4ca628892e51e0649ac763809311760f1c95e81e70112018406386d50db21efc3d786bd0eb2496477c52ef89fa0ac292cc40724b24a7e2258f0ca4b3024c030842f00ea13f401c803d0aee387c74f80d924b149b636c87af0e1e3b1c04988bb1d660f1c95e806124da4a7a972c1e70112018425b85730af24ca46e483170c1a3aec997861325de3b143aa8759089a1efc3d7876d0db2132406382f725c94ca6973932b26524cbe9968ef11d7612649798ef2a65b128424d8ebd25e63bea995c2f706023a8a994c1e70112018406386d90f5e1d6438792ef26254c5e33f86810626183497b8636a62701847538ebb01260c4c91352ef896e15dc27e8061247e4ba675e92f325dd4b9e25b8b158c96190c18692868dbb043c1584511a62e14e49898ef70dba4b9c7778ee5162a482c0ee8510962b3c4458a82ff09520224946c06125193bbe973808903ce3bba973c0df01d64ba2777cf1105fe3bbc77b84a924bd1b7698b85391e224c4c77b84a9012a022476188bb1d5e0c0c97386dd1dca079c99452e78a723b0c98980e925ce0c1c76a53299dde497c77b4eef9dee11042238eef04e23c1a16ac30705a92c568ff8eae8dbb0224030809311760c4458a8eaf05860f7c1628303044e0f9413b87130e161e0c3df86dd0e42031c19481dd1daa473c7434473a63e0274239819b83360052774c0951dd24c42993d2fb239e3a0a992d1e31db94c8e8f18ea4a5f70254256810525f6122a990c42f1dd3100424440bf817e3ba2973c09501ba03a406f80eb25ce0b0c01280db095a3b4416a8e16a63f00e4050531d89fa057a98dcf03075e1a3432586430b92325298cc061032d4c5e9789312a62b03a425092caa62714e429d8efea61f12640308407261d4c46030930f888e10c2986d209032d4c2e03088bb05863abc11b830125be3a6a984c0e901be3832983c0e9094e4b2a40ec4b10c1a189c97b9305103a036c0369288903b3b3c341868110394bde04982c3004a4bda40ec08f1c2a0bac164881ca60b3b3c75e83c70d0619fc340810301f23a041ff93039c2a0bac572c2c915c94bde341868101260afc16180db046e4bda980c49d01d6018422384c90aa210d297fc42f00e64bf627e816302b94bee01380daa5f312c4325864306320f8c30883890b9d4bde07c82eea5eb024c18982c3006612d424552ef80c23af477d809311760c4c07592eea5e712c43258643012622ec1899286a5e3025425a8486a5df0b0c2238ea9046e0c0474b92df818e00f496f52ed9e22141c72a52eb8c9a190c28b8eb71c863b0c76385070d1a35fa974ce1b246a3c1a973cec31c163afc29f92351d794b9675a86271d7d11c62388c60a5c749e493551859d163ba48c283af058a06a400782b28dbf1b7c0635157a52a3adc17f8ee8913748148ab8c870352043c44d5157a2ae0ebc7218ec30d1a141c2b552e1818e4b7e36a87bf0d7a01d296ec44702ce01ca96dc16702994b66030816b02994b5e09692971ce14b5670a8e1f0a7e4b4e2f18482a5a31a3429f8ab2a52b0bf494a52cf8bc64b1a966c2fd075e004400981a908f60ae2965c44d24bf018492f52c98a8a068a963c53b1901339628382b08bf717e42fd8ce4965f05ac597526ba4d63be42508f02a58b1b540634ae587ce0ebc57252c3a5360bdc75b52c1a40a4a3472e52bf894e39928d0c0c707ce468419752bda57a0c0c1828ea4a57b3acc1808ee8a5773adc75e92b98d1a14fc6d852b78c96190c95ac5d319214ace2548e7e8e871d0c06352b18bea02ca3d5c7c30f561902957c22f075e0b1415952a580c24a92956c3af07a94aae3558724a553018403c52a789fa15e42b852a5807a01c2951c16b01ce0bd4895529f9d8e0b4474f49218c8619fc326808b010e023473b8e0b1d7a3aec91a85070a2e165475f858312414a7603091dea5370bf41798ec8a39b01848e641c9807200ec70481c91c514a561828ec6a4cf0f9c19752218b061322895c06124261e0c3898277001e0014895521380c21b143779220a32312ac8c84b33966609f2906cc19079a2f0a3a1c6db0f421d0a8e6d1cd0da947ce25180c6a3cf121c76f46f9a4321be28e8c015018e474435251db8dba0acc38ec7830e39474e7488eb52387024c8ed51b5861a18428abd1571ce10b4611b82d0a33f1d642175157875e3b1a3a9c7af0ea5454e1838ea0a26f04449184e858e8e1d7a16ac08f05aa0afa723d267018d388e36b80c69bb70ebc06391d303453766186862c9ba33ad41d78ec89b93) (ReplayFast.packedGroup 6 0x3ada288c447093612ec044806103ce144495e84b9018e1b5436c87bf0f5e1af43ac86d309fa3ab4958816300e6001c98852b181ae034c0ae929180621222756c08903ce018406386db0f421dfc36b87c10dee03640698199032a226c98582c30a0e089c99c8e408da71b643d7875901a6111c24d8061264114460f3849b011201843698511018e0c04757875f89fe3ab2369c4b503ce0364069844709360224030928f018e0bf418092e91d42101c16a82bf085e3824162875f09221b4c98f528f80c21b5c36c87c10f5e1bdc3ac827d085d144625a849b0dae1b643e087af0dee1d64988827d83ce06640448011080e06a41d792e88333144413e819901ce03a4075935323ca4d3a0ccd28f03324ac48f28198a51f09f40cc9245a48a02fa0ccc19904fa3b72915c0c7242a05328f1c67f0d02066e18c928e833314440cd857709fa09f40448061033248ac9a091e3017e47fc2548ec91dc64d4c17c844b03ba05dc911c0c70daa1b643df87af0d7a1d640398007085d478e288857704fa0224321867f0d02193418b860d23c618dc94892f12446144c97c8ec925363b9c98a8edea68348ac0cc819b04fa14440448061268202fc254932324061d643d786d9018e07740599352a683066c9439341094209f494480d10632479a943c64b0c860bc49435341833609f432586432682112c7718319250d4d069158511033615dc27e808900c24d5406386d50db21efc3d786bd0eb24d04217535584fa14440ee928906324d4e77091391cf548ae0cc8511033615cc2bc857709fa09f4030849b088e48ac92b80bf23fe3b2430c8514a4af0c5c5ef522b888e126c0cc8511033615cc2bc857709fa09f40448061264e02fc9019257033e48ac06352578c86192c2e99256a64f111c24d806117be0bc418c83131d6e3a941179247085e100420393251dbd066614c8198a44706540ee92231cf64ade1c483e2a3c737242bb86430c9a3adc1f183890a252f7e24d860d0c2614520ccc19b04fa14440448061162a02fc2548bdf23c64c8c3ac87af0db2031c0ee8199256e3a0473d830b264d4ade89c91cf1dc1066613e819b162a02fc254808917be478c030851126461d643d786d9018e06640cf81dd0eaa1efc364846d26aa4d3401c809f08ea4ada991c4a90aee13f403093230802101c992879f08694c9604a848aa3c70bc48f192bca64712a42bb84fd00c210da5efc061033614442bb84fd0ae615e413e8b15017e111c91584a90c86192c2e9808917be495e25492570a2b10d428a84c8a45712a436c87af0eb210d25efc19f018e0bc41819322833709f428884b703363b7405980d904fa4c940cdc27d0a2212dc257819b1dc202cc06c827d0a2212bc0cd91e31dc1066e13e85110966066c8ff853b1dbd066e28884b7095e19fc3408bdf0c6609f405f819b05fe111c259849701120654030864b0c86174c91591ab26ae031a915c06124563b3a8d5c6d90f5e1d649874bdf84fa1444259935317be46ac76f4bdfa6b609f428884b7017e066c2f18bdf19214d6e9a985110966036413e819d034214ec76f83e307be473c1c483e51d022cbc725535384fa14440cd84b301b24d6c9a991e31dbd4d4e28884b70c86192c2e9827d26a602fa9adc27d0a2212dc05f819b05fe125c06c808900c2067c06386d90f5e1c3c0cb9322833709f40cd8dc923fe3ada0cdc511096e12bc33f8681033618cc223827d017e12cc24b80d901a6065432586430ba61acc15f82c508e64d5e0cf9333a4ae324a239d203011201842398ecf24c318648d1520385f20c0c75146b380c201bc9308eb4833709f40cd8dc923563ada0cdc27d0a2212dc05f84b3092e0364069808900c2192c32185d326ae4d6c9ae819b05aa3adc75091cf06064ccc90186b2833709f4707819b239e0774702535d8922319a9adcebd1dbe0afc92b83df068a324a9abc27d0a22125c06c8089033e06749ab876f03360b548f18eb6833709f428884b7017e12cc24b8e0b033638229abc27d0a2212dc05f84b3092e3af4754819b8606066a3b7c039080e124404f86cd0d961ebc3e087590ede4cea9a3c4af1de509f6288827d01ce037c0759357011e03a49a7934d075e03749a39359090e4d529acc06d0612036a9a3c51109664d1a9abce17227238129aac64b0c862c542e9935122723a0474593538bc632429a8cefb1e16178c95b534f9cf244e4768534da69644e473b82d51c094d2e70b82d51d7d4d2676382d51c3d4d1e13e80eb0a2212bc29d8efa84fb1444994827c9ddb19fc34084bb093e3be4352c317251d11be22584411dd909f613e85110d4a01e4778827d0d4a0ebc237847918d14b261f38c4680f3125c2b98579075e079c03084a1093649ac3cf8efb227220747408efd061a05dc76783e700f21b0410546a5a5921a9236ec1e701121b729a2c4b71df14b2613e82fd0112079c03080c70db21ebc3ac86d70f820ebc288853b268a15dc27e879f085e1bdc044801125914d1613e82fd0a7614442578efb088e02240f38061018e1b643d787590daa1efc35e9311268701849a0c00700e94cfe2bb84fd086d4cf625784b71e154cee0308447085e4a9c262427d8a2209f4994c09525cb12cc243427d8a224b949359329060a079c288808900c2031c36c87af0eb209f46e48ebd1d763724203933b00c2)) (q (ReplayFast.packedGroup 6 0xcc0448061018e1b5436c87bf0f5e1af43ac8489097211cc92c8f028d67190c32585d30cfe1a0431986b31d8d1d5606c84470376018425b8755018207a457c8eaf1daa0f7c1f291d3261a3b0a8e9c0d901a60b0c15f8227058a47aa3aac4b70376022403092df0eaa3abc76a82f5018e4a2c99a475583761d5415491d325020bec75151d38eaa12d40448061018e1b643d7870f23a64c6475451d3811201848d5d1ab018d1d5606c92df096a034c22381bb0112018498582c3046e4cd48e982f51d523a3401e80750d7a1efc3aa930ea3a703640dd80611d9e474c203803d00ea1af43df8755249210ba99ac0d901a6111c1ef83e526160afc1628061018e1b643d7870f234a475e06991d71d454c2e75a8ea105ea4c8296fc4b7088e022496f8eaf1dca0c0499052df896a0364069844703760224030933526160b0c11b931b1d4a3b2474982f525bd4c6e0dd808900c24cac98d5335896a06ec0448061263f4a6c98dc27d018d4c2e25a81bb0112018475a8eb7251f0bdc063928f25c713fc76052d3a4f23bea93ec4970936126493e52d1a68e3aec94f8edd1dee4abe1d7868d190d4a7e77c926d89623bca92bc4b709623c1a913c5970ae5461628985769ddf06640448f111d863bbc74a8efea2a7111c03085770ae613f42bc92569deb124447b4e95880e4b4a599cc8718f615546384b1f8352000c03a4af983ce07a477241bb853206ea13ec6d90f5e1d6436b87c10dee4c3c988827d1dbd06ee8f281ba89032ccc063433585f6065a0ddc199090206ec770810515f2125c19a4af9890206ec770810503322be477284af06692be624081bb1dc204140cc81e915f20cd639180bf0c96190c2e98943128e36ac63f8db101b617dc1838dad1d6e0cd41568b1e8e470c343914af9890206ec770808900c212b42588edf1dba4af420380c70db21ebc3ac8431089a3b9a0ddc1bb092e2c54288c49725c506ee0dd84810a22079c0448061162a4af406386d90f5e1d648a993230daa1efc37f86bd0ae615e477991391cfe3bd40bb8207254a06cc0db8e9515f2384a8a9c57709fa018477c929f086914460cc864b0c86034c06c84af096e12cc99e8efb0ba636ac63f8db10bc60f342fb9335199236b41a282be837712040cc8511162a06ec7578eab1d661a340828c8712ae256c06d83af22a506ee0f3808900c2144458a92bd0376031a782cf071d8604149574347836e4b420ddd2bd0902066432586430ba606ec4a18dab18fe36c41d7868d0bee3b0c1a38dac83771b5c3e087190dee079c0cc80891e1649b408283af045e069c0d482b3230a04341628e390376464c70f45118902144495e92f903ce022403080c70db61e843bf81990c96190c2e98f051d5e3acc3afc75f0ad53c160f3808900c2031c36c87af0e1e036406981991e0a31fc6d883af0d1a489c7614f0583ce022403080c70dae1f043b187190dee06647888f0b24da12b498d8eeb875e4b340d3854b08f914460f384810112018425a84b11df63aac77984070602031c36c87af0eb210c42258f0489033bac240851103324c2c2bb8573162a13f42bc80bf1dba192c32184471d5a174c3aa8db11b561efc2fb876d09914c2e0cc8089096e12cc76e80bf1dbe101c987931f25631d5c3e0876289031204775c4970936127c58a8ef8890314442408b15257a3baa957c093060e036a775c57709fa2c5404481e700c2031c36c87af0eb23ab436b87c10ec61b543df876d0d7a15cc2bc8ef91dea1174262927d033202249a1849125a6384c16a8eba9d5b018422384348903079c28881990112018425b84b3257a031c36a86d70db21efc3e087af0eda1d8c3ac84811d4e3aa4759840726164cea240c08903ce018406386d70f821d8c38c86d50f7e1b2425980d901a606649578447268a3bc4756848108fa178c0038eeaa55f02240f38061018e1b5c3e087630e321b543df86bd096606649578ef11d5a4d0c23e52af8112079c92f45118a223b74957851103322c5495853418202036a1a3c307068d4c8603080c70daa1efc35e8075000a47121a3c093057e0d1c06d52af8a224abc76e531fa5a611f475b849105aa383a957c5110332018495792f88ad71a342b552f983324ac632586431dee3be42e992e8a55f079c24b80d901a6022425a8ef11d4e0c0406386d50dae1efc3e086c90dee1c643b18ead08fa001c9668eeb9d760b5415f8e13058a0282756c301019e034c044848d09223bac70982d500ae3aec95780ac8a23066404480610c96190c24d84470a222c5495e85d31d5a3b9405f81e925613ab62888b15257a111c24d81990112065403081e7018e1b5c36c86db0f821ebc3d086f70eb21dfc21a84fd1d5a040497c80950916009c01880db060e226c0c3815ca5f31b643d787590c86192c2e9849b03324be4988530ba5a6124475082d51c114be62038eff1e064ba63468db09d5b2c5436c87af0eb21b5c3e086f70daa1efc35e81e70c86192c2e99279097619fc2ca844709364c440cc808900c2001c008840700e6069474081f91b2d1446223849b03320224030864b0c8614447728ea503d23ab405f92bd0ba64ac60638db11b561b5436c85f70f7e1ebc3b687590992155421a4ead893606640448061096a3b7c203930f0eae1d643e087af0ec61b6423e80c709220bec369ce0f05aa) (q (ReplayFast.packedGroup 6 0x6ec96180c70db61e843bf86d70f821d8c37b806d03320654341867f1da648345eb83ff2272226c7778187263a15aa769cdc901120e0c9758e430aee043c9774ec58a2a37240cd8ebf1d6e3a647638b1f0112018413e81bb2586031c36d87a10efe1b5c3e08763033212bc2568eef1d7a1a34203847d0a8e159a74cc19b163e0224030827d037614546e492c3018e1b5c3e087190dee3b1474c8edd25963b9a74cc31700da066c0dd819901120ebc44881a9034e003c08681b305660b1416482c71d3212c497880db103a03e470e93151c253a6671a8e171d321a9402c80cf01513b166e48ebb25963b125b9c64b0c86172a28ac51516e63a9a3afc2c5065114560cd8b1f0112018428a92bd018e1b643d7870f0ebe3b4c1d781971d493b4e321864b0ba6066463f4e8d81f202a23afc6430a2a192c2e992bd03362c7c13e8199011201843af8ea51d6e02fc0498dab238a36c411385f705820b148d1475f8332066c28a8b1f0112018495e80c70db61e843bf86d90f5e1d645b98eb31d423a34991875f1d5d3a3606c933696e7066c28a8b1f0112018495e84808a2b066c58f81bb0112145494d8b731d1a4a347524e8d8112018406386d70f821c6437b827d03320ebc44881a9034e003c0d982b3058a0b2416393391d192dce0cd8b1f011206ec28a929b251a3aaa28ac19b163e145493681bb16e64c5c75b4b7383362c7c28a926d04fa06ec17b931723ae3b142308ec0963f079c0ee935315f1145628a8b1f03764a6c13e81990112018406386d70f821bdc38c8b731d4a0ebc44881a9034e003c0d982b3058a0b241638e8d9c1248bc7464b738db21ebc3879318963f06ec94d819b011201847558ee1045e079c8e245158a2a12c497992871d6e079c93a91d68a2b066c7558ebf1dc20c0404983130586079c113851484fb06ec13e80b304fa1ace1e385f5248909f60dd827d1d99123e346864b0c86172c6d8427d83763b240f3808900c21acc76c8305018e1b643d787590336066413e8dc9091d09f676c8ed104fa12bc99146b383763b340dd8ec903ce066c76892f3091f3ad4359844b1da5066e93e819a86870ebc5e1419b83760d0c059819a88e747141628b72833711cc0cd848f1dba372425d81bb0cfe1a041a186330336066477c8ebb0c320ebc641448f88e612ec0dd867f0d020d0c319819b0332123a28ac0892671123e32586431df2174c90544738376066c7664343833612ec1a1831907c60df40dd8ecd23c6022403084b71d4e3bdc17a81e9235e031c9458eba8687066c25d81bb03320224030834308e6372435292c3096e12d457c8ef11dba3aec06386d70f821bdc38c8763259a123c23e4473833611cc0f38edc88e7066c1a184730376022428a8ea5262e0bd49468eb68a2b12ec0dd867f0d0218dc044806103360d0c17b80c70dae1f0437b81990a2a0ebc0d4800f26723a9a28ac19b08e6183418991d708be3b12239c08900c212dc57c8ea71dba0c0406386d90f5e1c3c7538061032e4c4a1a1c1bb1d99066e25d81bb0332192c321867f0d02066c319847323fe0d0c2e98dad227e36aa239c4bb037619fc340819b0c6611cc223819900c2480c6e491fd163e079c57c80bf0aee15cc30c84fd0af2145258fc19b240637248ab8199037612ec33f86810c6647f4239808900c2031c36b87c10ec62c7c05f8eb70c323a544a791e6963f066c9018dc922ae022403080c70dae1f0437b86d50f7e1db435e8199037612ec33f86810c6647f4239844724920ebc58f52499d8e18646dd84c90d1a15e42b98ec2a40712ec0dd867f0d02066c319847303320224030864b0c864af42e99203018e079c05f920b1d91480e321864b0ba64af425d867f0d0218cc22386d50db21efc3d786bd0eb21c3c75684fd0aee09f4901920b8c3236b2901c06124de3aca13ec6430c96174c7648ed925d23b520cdc473097606ec33f8681033606ec25d84730d4a09f40f38af90aee15cc27e8579264d1a9633f86810d4909f622381bb0112018413e929b018e1b5436b87bf0f821af437b8b1f075e4c8475246b3811201840dd929b018e1b643d787590dae1f0437b86d50f7e1af415481991ba2223c0d481090022000c087842f00e64bf4722427d83761acc13e932b05ea3a9213ec4470112018406391d725ea09f28ebc08926423a82359c1bb1d923ad497a931a88e712ec0dd81990cfe1a042398dc90d6647fc31991fd23ae079c57c80bf1d6e12cc30c8edf0bc636ca8ebc199037611cc6e486b323fe12ec33f86810c6647f48ab84470112018406386d50dae1b643df87c10f5e1af43b686f70eb2475c58f83af017e18642648547098d2c7e0cc808900c22c7a8fecdd11db2320464391eb8bee320a8ebc4bb0cfe1a043198eb71d6a3b1c30c8dbb0d1a3b0c98784b31d791ace23980d9096e1acc57c92b724151ace23980d923fa12d40dd808900c24c7c3594755836602aa359c4b5096e11cc6e48447037602240308eb71d864a3c75a4473888e12ec0dd81990c96190c33f86810eaa18cc2e986b308e6079c05f8dad0c323b24030920923ad11ce0dd8755016606ec3aa86b308e6190c32585d3097619fc3408633088e47ac7528eb3075e4cca8f5c0892641474e76492af1db11ace95e9203068511ce0dd80d901a6065425d84470eaa1acc15f82c3058a) (ReplayFast.packedGroup 6 0x1e413a8e61012206c40898e2f02ce4a840308497096a12dc76f8ee51dba101c4a143d18e460c3403c868307a23c341e8851100f22cdc186860d103a2c5259bc091011e02547018ef51ccd20761a6935887a314443918e9900f2190c32680d3092e12d425b81bb166e207473492571df646a40d8808d1c9a145c08485071afe31c41e882b0966f01e425b81bb092e034c3918e99061a01842ab808b05fa031c36a87bf0d7a339240ec29910392c7e28392da903b01e425b81bb096a125c06987231d320c3458f8ea908e2399c77f83010116207258fc079096e06ec24b80d3061a2c7c0d8802f05862cdc17e913f86023a8259bc7231d32066258fc079096e06ec24b87231d32396c18081988a231c8c74c830d00f21a0c2888e611dc202448ca81b10046044c5b9807904ea398404881b1022638bc0b392a1025a018424b84b5096e3b7c7728b1f1db914463918e99061a01e43418b370a223c367348f05812246540d8802302262dce5b980da8a231c8c74c8b3700f21a0c2888f051cca02448ca81b126b2044c5b94f058e463a6459b8b148a230c343918e99166e1834309851105fa022c03c806109362c548a981bb018e066436a86d90f7e1ebc3b68759260239b477f84878122121a74cc07901ce037c0758e831c2e472c7344b3780f212dc0dd84b5092e034c28882fd01161c8c03080c70daa1b643df87af0d7a1bac6728b371cd2495c8d481b11c9a0424089850725b638d2672c07900c239948d481b11c92044c7188c7f807630260b38070966f01e403081991cce3bfc8d481b11c960424089850725b638ca40ed1a90362392c0848ce48a231c8c18680790d0620742888dc91d7e397493e8091232a06c40898b3726b22dce07b810103b52cde03c8e5d2352390c04881b1022638ac0b3803b025a018425a84b708e23b0c2ab8b1f88f6250e223850700e622ee217888fa3aa1af2391c4b10e451b4e03c8e611d6e024413e4511962a2074186807901a612d425b85110aae11c40dd83010da5207606f80eb26951b4e046849700f2018406386d90f5e1d640cc8e6924ae46a48d38e4c8aaf01e4732827d1d75144603c8e5b04fa3a82238c0791cce3af413ed229036106ee0f581ef1ca246a4736419980c202348d5407980f2039c0748199037639e40598319237106ee8f2819980f203ac07480e7033206ec238827d269e474c76a427d853211c40cc807901d2037c07581bb04fa192c32185111c1e02fc91a8edf0bc62cda28ac64b0c862cda288c19908e20ebc0dd864b0c86174c63f4471833201e407480eb0376039c238934f1d923b6476a868d1b6201e4074847103764c240478eb511762dca238c19900f203a406f80eb037609f4073864b0c864d249a686d308e237241848ec325f6172495d447180f2037c07380eb269a06ec9a4819908e2192c32185d3128636c43468f0488e3066403c80e901be03ac0dd827d0c96190c2e992f91b6211c4346844d1e1d11c66d58db11a1217dc2668dac84fb3b447708f0b26960ebc9578c811e0e178c77d84b325a506ee03c80eb01d206640dd84b10e46145476483af178606ec258872300f203ac07485151d920ebc0cc80dd2612023c44780db062e3a8c0738e79016e02e404480610c9e190c1c681970726061c6048712837701e407580df01d206647688ee126960ebc14c864b0c86173c63f4079837601e405986b300f1066e1f38c4080f309f42888b1f04fa066c03c831725e211c476e84a11dbd11c69788199075e20742388c8080f301e476e807903363a6458f81bb03321a0c33f83af0aae44e41ff8c4107ce39fa2abc55703322c7c1d7819b1d3209f45e183af03323abc06180c5011201840cb839307321c4c620878307ce1bf474381a7020606cc10f455784fa125c0cd9279163e0ebc0cc8c8704fa155c63d856118e2128c93d854f055206ec9828bc30332030c062808900c2193c321867f071a065c0ab83930e26164c604c783043e1bf40d981a680f3066c74c8b1f04fa125c2508c0904fa129c25081bb03320ebc786932900f13c3615486830d023bfc91a82eb1c363b4e1648aea8337066c779827d033612842538efb26523c1a74cc1bb1d323b325ebd20d17ad3a6613e81bb0942129c76793291da92c7e58f8e989d8b1a0c33f80bf1e2244e41ff8e8b1e1a0f9c0bb8bd70732279274cc51104f93a369168ed8963f09f40dd889b1d76129c99693291d85226e24b93168a2b3b4475a831325ed09f60dd827d01661acc13ec27d033606ec0cc808900c22c7c28a8dc92586031c36b87c10dee1c6474c889b1da63b7496892c3163e02241d78c81112206a40d38ec5001e04340d982b3058a0b2416392791d1a3bbe2f18ef09da7226c74c819b163e0224030827d037614546e492c3018e1b5c3e0876303323b4c77080bf1d2a49c476f4ed391363a640cd8b1f0112018413e81bb0a2a372496180c70db21ebc3ac86d70f821d8c38c86f703320ebc44881a9034e0044007810d03660acc16282c9058e3b147698e8d255e4cfc7774ef789fa15da746ce391c3e3a7c02c8e8c9da706641d78891190e022406784af095a3bbc96a868d015238e402c8e9e9d8b321c640867f0d0218cc8f58f0a913714546e4889b1d7536ee30b8dba91373b1428a8dc903363afc75b8e991d8e2c7c044806104fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c18280c69c07134431b4511829e25f42bb84fd01be066478680912352465423f81b10046044c6e6831302124cac0308511032e022c117871326721e0c36286ef060a054472543058c9e190c1c680df00f204b4341867f093211e41828bd722720ffa4bec0df029e066478680912352465423f81b10046044c6e68313265601844be8ea1039239047148eaf0116059c93d91de92fb037c0a781991e1a02448d4919508fe06c401181131b9a0c4c995851112fa08bc04580612672065c25187131ca238dc3c181672425373633f86810c1a036c5b9863692e339244b88e3096e71a0c5b945119c5625c47214199829e037c3418511012246540d8802302260664352831701b62dce08180f903b506660a785112352250c06f847f012206c4089932b25120c4c0cc8b3b9d5225f67258e3312e3059c895494380f2190c3269185037511fe07380e908fe4c220ccc4a1011a4cac04881b1022604248d48061018e1b5436c87bf0f5e1af4375870f03324c64440ce411c5225c496d4199812206c408991a91c56390c0cc8ea08a23053c06f80791cbe399c17b808d0a221a94737931503c206ec89c8e568a23101c25080df00f2397c17b8e5b25120c4c72e822f0a2239ac2bb84fd00c2112c369d247085d144603c808d05ee06ec73693071cdd053e06f807900c2034c06c8497096212dc74c81bb029e46a40d8802f02260b0c35885111de23924718808d0076059c8ef451181be0364069814f036200bc16186b1022646a403c84b7037612c428846b1a5364b0c75a451196e63c2475f8efb1da2022c98a43d19d3201847158e431d7e00ec96e43059d323aac7268e350333059c351414f80f212dc0dd84b11d32125c72f8e671cd2399417b819881bf01e4096806107a2037c7308275017e02440d892a10062044c7178167029e022c17f85e31dbe122c76e8497095a12cc74c8ee11dca111c0f68880829f037c36983071d6d037e1e8830501be37241848f0524f2454a06fc30500f2144406f80950916399401881b081bf14441e892bd060a01e409680611e1a02448d4919503623c140d9810902260c1c358857709fa250c06f85e31c9638cc01d8167029e1b9c3df86e1025d037e8d48ebd1c8607ac06f494380c239547638eb303d646fc72946b1860e02440d88113021246a403c80610376250c06f8ebb0d623aa206fc0910362044c08491a900f204b4030808d094a178c7158e4302ce052c37687a10db6031c07380df1cee472c705494380f206ec04881b1022604248d480611d8e3c44729808b23221bb43d086db22ae031a288c3d1257a0c1403c80610a2215dc27e8943012a122c01980310802461c7388e5b095210dc3ae87830e262cec03c8061032e39724a1c3050a2215dc27e83d1257a190c32689432352144a4a1d26b00f2018472d8e6722a6101c16884371cb21d7411491bc8a23190c1e8864b0ba64af4182807900c206ec2888095091600c42008409230e398c7388e6d088212a4346843112fa1d643d786d9018e037c74c92351c05144632183d10c96174c95e830500f204b4327864d24d6250c75691a91e0a0e3428b83070a22022c8d585e31dfe392c3468dcca35702440d88109235201e40dd8e5525da0ac48abc0e701be2cda756c6430c96174c03c8e691ce239b48a981050d1a024c183897b01b5250e1e8926b00f206ec95e8305025a0184327864301d6455c04891a903623c141c6810902260c1c28889430116031c36c87af0eb21bac7568e530a0e481a8abc0eb24d601e40cc8e669e0b1a0c782515380f24b5a182c2990609155e04582b0860b01e41828eef01b2034c0968557253e39940d8802f05863aec2f18ef125f63bca777c0d901a601e409684af267a12cc7348efb0362178c01782c31d7d155e32183d10c96174c18280d900f219342ab92fb1e1639a478391a90d1a393428b8dcd8a0e36422abc07903760f4495e80d901a604b432786430aae46a40d8838d005e042408982c308e2039c06f8511166e178c74091cb1c291446321864b0ba614447614557892e03640698079025a39c472d8e67252e023416a82c31c06089c06f9338860b0a6403c83050aae06ec1e892bd1b99155e06c80d300f204b49a284b31dde155a6e6c0eb092e036406980611e1a46a40d8802f0212044c1618ebb1c9238c40458167242111c624b8079025a0184238808b018e1b643d786eb1ca6178c7258dcd1c65394e0308e551b9a38e2238c49701b2034c030806f08e2023406392151ca53c3603c8e6496e7111c075849701b2034c030819908e2392c719808b0076059c440430587a20c1414c84b981b2034c0d8802f0586044c08491a900f204b425c84b316e63bd60f58e551c9633962f18e4296e74a54075849701b2034c03081991d5211c4358ce4b0d6238ca25cc0d3036200c425d848909712cde74591cb1c3d250e03c81bb252a01847618eaf1ca238dc358c22f02ce46ca288cec70d1a30c2182c0eb092e01e409680611ce20c143588dc9240a4a5c25981bb0a211ac603c8e71060a111c0758497025a396c358929709662072358c07900c20b543588e02903b01e473886430c96174c18280eb0976125c03081bb097239b4346897d0a23031c36c87af0eb23ba21e8c0790d060c343918e9907a239847708091232a06c4011811316e6) (ReplayFast.packedGroup 6 0x131a376c33701b51b9e19c80da898f16542638f0a89870a9426144c7875e4abc63d85831d15130e03c864b0c8637bc6f98dfd075e178c95a40df962a01e423f84b700f2130c06f82a51bf1130e03c82a51be5037e925849701be122c2389205098e1f0436b8757018e0a9426146b38b9e1822261c53f249612dc24b872300f219fc6f78df51be20ebc2038c870986163c63d44c38aaa130a263c53f096e125c06981010e4619fc3b18511030a131c7708edd080e11f42488e0f009602b419e858f0449131e24b84c68a231d8c38c86f70a7e01e47758dee81bf1c8c23885111cd2395c07780df162914462888b148d5b03bc8e245118e46122c23884b701be144435886ad1d0e03bc92b46b19df603bc74046ad875e19fc2ca86430c9a14fc2868b328987130c21745119dc203bc73d44c78ec61c6437b853f1dd512e603c8de501de37d2245c079054a37aa238c47105fa0bec7524471a27e3ada06fd24b096e125c3919205018e11c406f447f854a378a238c4972496031c36c87af0e1e034c18684710d5a396a237c46f056511c624b924b018e1b643d7870f0dae1f0437b84b700f20c141d7846f054a09dc6f4446f801e08bc0d48ea90a7e3aba182c079029f0a946f740df8db61e843bf84971d7a397475d8ebf1d8639dc29f858325c6159205ec4b70d4901e605e807901661acc03c40bda3ca01e603c80bd1cc202440d8803101be122476f40df80f202f413a8e61012206c40898e2f02ce037c23f92a1025a02340a78ea51b923adc35885e3017e072494e81ed03be3b9473d84b722721a920e4c4a11db9053e0468079017a09d473080910362044c7178167232a06cc06f847f25421a8c35f87c10d96053c0f681df1dca39ec9a991cb1c1e124404f414f81be02f4764807904ea398404881b1022638bc0b3847f0d461af43df86e70daa0bd4046810900c2031c0a68497094613f42bb8ee4817b037c03c80bd012a053c0368dc90d624bc40e492e50375072604a8079039211bc73241c9812a0c140e4846fa52206c21e8c619098d072603c80611cbe38ec9028e7101d212a406386d90f5e1d640e49325080210247318441085e13f428385771cd90c1603c80612352397c9028e7101d212a406386d50db21efc3d786bd0eb20724992803108021024731803f08824bfa0e4c0791ce212a42568ee91cd1053e05e807900c2053c05b80c3037612cc2bb9325128613f420084092352398c732846f007e22ec03a414f81be4cac05e809500f2053c7668e651d4e03a48d481b1022625c20a7c0df017a4cac0a780950c9e190c32681c9235206c41c68031091612e425684b31c9a3c2c78385170d1a141c60641c9a656053c03c80611ce2397c72d84a901d2072499284091cc611049909209001609e20e4c079095a12cc40e8e68829f01e403084b525ea4c940188409230e398c72f8e651cb6397401f844101d201d435e87bf0e16065a05ec079025a02f40e48dc922a646a477a80bd039237248a980910362044c06f847f235201e40968199252a053c030806f0d0619fc1828ef91c9638cc75e803b02ce022c8e680c7092e3bb48c885fd1df63bfc89c83ff25660f9c0c989ea860b02f40e48dc922a602440d8811301be11fc8d48079025a066494a806100de1a0c33f808d0a220c1406384a3094a11e424c8e391e223c2c0b3913907fe3a2c0c983e713c90c1603c812d1b92144403086d50f7e1af418285e318fe38aa182c6d50f7e1af40308c7f1c7107260a78f0d235207240f58e488393037c05e814f257a3c3404881b1022611fc8d48b3b017a4af406f814f1e1a01e409681c91d1a128c252847909323b1478541c9811a02440d8811308fe46a403080c70daa1efc35e8305039239046048e28860b0234182414f817a037c03c812d029e37248a991a908fe066477a9153012206c408991a9252a49ac030847107a23af47258e33011600ec0b380c70daa1efc35e879f00e50f468d486430c9a461494a8061011a031c36a87bf0dfe1af403c812d2352144404881b1022646540d984af1dde0f443b785e325322cdc1f3820488e3454c04881b1022604248d4926b00f204b40308471011a031c36c87af0dd6144437685e325da4b6c71c46ed80c238ac58f8ec28a23339472a447180c23af47258e331dfe022c0b38507245506667678eb50bc63b620a7c0bd01be01e495e814f235206640dd894309723bba0ccc0df017a4af40a780910362044c084802f0c8646a423f864d0332461405e92bd01be053c04891a908fe06c4017810902260664935806108e2031c36c87af0dd6220405e80df257a053c8d4847108fe49ac18244718c9a190c28b864b0ba602347258eff0a0e24a2182c0610901066606c82c308e1053e321864b0ba649ac03c867f0d0239c472f8e67029e07840dd8e57227218cc73493330c320f4c6ea414f811a01e472f80e9259639ba05ec0df00f2053c0cc80bd00da1a9418b8e65012246540d880db02262dca05ec199029e037c03c8f0d012246a48ca81b10366008c0898dcd06260c1405e81eb03c206ec7228e211c8638f401d91cb2272393c7008ef316c60b2422e8c98860b037c0a781991e1a02448d4919508fe06c401181131b9a0c4c084932b00c225f42bb84fd0a223a847208e291d52022c0b3814d0dce1bb43df87a10d7a)) (q (ReplayFast.packedGroup 6 0x1c0a288c64b0c8613444be44139882312c33f8eff0aa6164c62143219d7a3b3c34186812605013e05086830d02013c19091390206104c36486dd011e2c7c89c80a12656079c04480791bd237e403284a32526144236ec3af01424cac0f380890d061a0417586dd12520b240718aeb10362bbc29f84791d5e031c11791da8dbb01e489d8ed31bb91b261d78103227201e434186811bda3b5429f889105460b9c7488aeb0596471c7064413820644e499581e700f21a0c3408deb1d6a3a847618065094614fc209808f163d104e03c8deb032244e476181030112382c07180c70daa1b5c36d87bf0f821e8436486f70efe104c11085790aca3b0427f8eba8827038c04481b3034a0a8c001897501390c8605086830cfe0ffc1908ea11d4639d41a3c3af13d50c8633f868301420ffc02784b12656022403283050ae615dc2bc84fd13ca03e420983af045e2ccc59b834715ca2c5436e8a3f06420acc8cc871a962b128473f46dd845e0ebc03281e70112031c36e86d70db238f43e087af0dee1c643ac8b151cfd2cde03c8de513d70f9c62389eb18812cce050804f060a4cac33f868307fe12c42b9857913ca03e404780790d0237b458fc04b23f52c5696682b3085e0b1421c925524e5104e25885730af215dc33f868307fe4cac03c8deb1d6a39dc1f380ed068e2c5451f4347809601a4047864f0c96190c3268bd7071a05640ab848508260a8c1a34b1583ce02240ce82090e0a1e8436d932f018d279603281e701121a0c34082eb03ae25c41d7822f13ca11fc58a8e050592038c57782b308f2476258ac3af08fe2b961f38a3f988e27ae23a8c3e93cb0ebc03c8ded1cf238340db8a3f05960a8c748497183ce022475a8e0b1cee06dc07183e71287082453e8a790e0a11e461a446f8db6031a182c0650cfe1a0c05083ff2656079c04480e503360c141d78943091614fc74383e701da311c23c80c70dae1f0437b871908de0b1c1518e9a8917012c33f868307fe193c32586430d022f5c620838d07ce062424282a30b8239f4739848b1d11250e025864f0c96190c3408ed50a7e2f5c1c68189090a0a8c76585c11d223b5c245c5af18f90c1699581e701123ad473b8ec301da128c06386d90f5e1c3c93f419b8d061a0417581d703360ebc182847f0a7e3a1c5728e1a88ff310457583e705923812182ce791c1a3b540db853f14d9066e75a8e0b1cee3b0c0db83e70a7e29e2072c0791bd637b46f2913b075e066a027c0a10d061a04245804f1d420ebc182847f015b0394056447f9d463a8475586830d020bac704849105922ba2182c04f1d420ebc0508ea30d0619fc1ff8e7507ce310429f847f1d5d013e050848b060a250c4b8804e8bff12642ff40ad8096023c07d80ac92fb173c30340e585460b9a027c4b70aee13f42b9857900ca4cac341868105d627941d7804f1da2385c1648aef15d611d4574404f80ca079c0448499009e383470c80f1018e1b643d7897d1c25013e24c83af01f6019403481e70112039424880c70dba2ba436a82c905961efc7228e910eda061402784c50872020a4f2c4b70aee13f499581e701123ad47058ebf1d82038c24c80c70db23aec3d7897d880e110c8cf4943928625c6025808f01f648ca4a1c6830d020bac4a183af125225c47688f07059214fc57549298d061a041758e0d1c3614fc4948aea92e312445748c61059214fc76a49438d061a041758eb51c163b0c75f853f09222c1c494c2a312e90c16050848b26561a0c33f83ff060a11fc45dc06503ce022426383af045e220436b87c10e320acc162881c910322047688e831e0e03b48f948818932031c07880ef1cf1207602580f32401131e33f85951d6a39dc7618ebf09870f9c29f858319890c1633f868301420ffc0eb847f0d061a04175867f0b2a130c1d783050a7e29b46308c7b18822bac04d81ff1c09130e33f85951d6a382c73b8ec31d7e12441f385831959122e99581e7011201e46f48df51bd637b403280f109320ebc11780c70dae1f0437b871905660b1416482c71bba379c04780550916464c07a8ddf015204340d981a289170ebc33f82d108ff12dc9134347848e00d216ac0790d0637f489d8df91bca4abc6f582d503ae0d1c6ee43438a7e4abc26343059c363a1c78381b7092229a2168c67f0b2a01e489d8df91bea37942c18c7a81bf2f2c2618bc28143028403c847e81430c1404481e7068649ac92580df01260c1c1618025057e0b1416a82d1091602843cfc1050a2b12bc06d448b86860a94321864b0ba601e46fe913b25d237e21a1c07908fe01e40a7808906861c8c06f8093060e0afc16282d505a20aa4925932f01430a9403c8df300f237a46fa8de71bba0c04021849101ca391c05040df8c96190c06f834325ae079c76f8eb7017e178c2e98515033e32421a1c3431cc24b9c0dd4343a5ce2be206fc079029e190c1a1864b0ba6122c96b864f01be0e341d78bc88edf190c326918489170d0c96b864f0c86037c1c68ebd0c96190c2e9853b18250d0e327864301be0e341a18e671c76190c32692e71cca145c73685070a6e300a1a1c0df09164b9c1528342898711d45df43438c9e190c1c680791bde44ec1a1448b8c9e190c1c68ebd1c86190c32692e71d76145c76185070a7e300a06fc48b01be130c96b4763875e4b3a263cf110cfe) (q (ReplayFast.packedGroup 6 0x172c912848a864b192c32185cb244a338206fc0df079a3002182d32b03ce022476c8eb31e16019424c80f1018e1b543df876d01e201e46fe80fb00d2064410f82251e26493c2bc861b0567020c21c84c881cb19fc34091390c664cac0f380890c96190c07282370b9648941c98c2e846f19fc34091390c6607c43258643269e172c76b86150a7636b2100c0791bd637d41d785e313bd03961f2913900f237f476c8eb31e1603ec151849901e23a7c11b80e51c3e0b1416392731d8e086418285728337013c050819b1e063bfc3468f031d9e192c321867f0d020c920cdc2b3015a013c05083430402066c32586430cfe1a0431785cb1e1e185c670848ba6660f346ea447f80f237ac89d92af1bf10d0e99581e7011201e432786431bfa3acc788806901f601948c8853f17ae0644151838d1d3e451c1148225036609dc2bc87130f061bf43c081a50aca042427e815c8567013c050864b0c8619fc34082b31d9e3c0c77f868d064b18bc2e58f010c2e3752159c0a1009e0acc100864b0c8619fc34083930c5e172c95c8f0f0c2e30ba159c64b0c863c4429f83930b96304a11bce9f01c60b3407242019db23b540cdc53f091d06661638aea81cb3acc03291a4815b19fc34180a107fe013c99581e7011201e40568df31d523b3c7818e8100ca0f9c07680e50126066c77f8199040215cc1a187050f421b6c39380c70bf6499a100c497098506667678e8101da02243418e1503ae06640db80d914fe29f42b985fd0af220ca0cdce811e06079c04491910d1a031c6688c4b0daa06743df86ff0412160477e40e59d9e3a041f380791be601a4781867f0d060ffc340831b1d7a0c841d7808f01e6311c625841301b617dc2578633189102b633f868301420ffc027932b03ce0224056819b01ca080411b8e751d160c9423f85730aee13f415983270cfe01e46f280f30096165c034864b0c861a0432685d30a2606240418485054613442dd8e7d1d1239cc2d78dc288ff0194959809301b212bc15f8e83058a03c493043258c96190c2e9853b19910ace03292b303ce0224159423781264cac0f3808900f20f9c076847f1d6637a419282370ae60d0c38287a10db6492c06342379d66192c321867f0d0212bc3198eab0ba608da23fc0ed07ce024c0f3808900ca11fc25280c70daa1efc37f848b09860d0c2b944c380ca024c06c82bf058a4692245c1e7011203b403284a5018e1b643d7875907ce01e4245857709fa48fc6f8448b812601e406c84af057e0b14907447f80ca03b41f3809303ce022403c8dfd060a15cc1a187050f421b6c06384a11df10d0e2bc80f300961d54104430580ca024c06c933d057e0b148ce4201a656079c044868303ae066406c85730aee15e427e82011cea3a2c9598e0500ca038c159c0c70db21ebc3ac923f1cfd08060f3808907ce03b41008e09036e20144a1420183ce02240328943036e387c25280c70db2384c3d784070eb210da072c67f0d0602841ff804f04020c141f382b31d660c94757853f115a0392182c67f0d023a2c743853f0d1a18bc6dd8e88856719fc34183ff07ce0acc29d8ccb19a217dc90b8ccc856703b4032932b03ce02247889191018e1b643d7870f054609dc1148e9e840301e46fe8de5227637e41f3868d19a1066e33f868307fe4cac0f3808900f237b47518e791d1a3b6403280e51daa066c10085730b2e0acc921925324750ace049822704520b0416b8e908403019473c809301b212bc1618ed1044e1ab20cdc06503ce022470680e1018e1b643d7875903320364920419981261a0c34091dd057d039699581e70112193c321853f0d1a2f5c668838d031228a410182010ace031c3da877e815b19fc34180a107fe013c99581e70112192c32186810636066405680e500d2066c04780f301b612bc319924b0ba60acc1d793510bfe1b5c3e086f70e320c14007853b03510c1615c85e31d160f9c624861b1e250ace7638e771d7e0f9c11bc61919c1066e050804f0cfe1a0c1ff819903ae066c1d7868105d614ec23f419ba6563a8473b8e0b00ca0f9c0db89710a8229e2072c0791bfa37ac6f285e3075e4b22056c0a1009e19fc34183ff033202b4072819b075e08dc18282b2846f066c072932b11760d0c757419983323744963404f81421a0c340804f01260c4c15f82c3004a08dc177848b01ea036c258864b0c8619fc34086370d65122e027831301260afc16280a12656079c044848b1d523b3c740806507ce03b444d91a48917028402786810d06024c18982bf058608dc1778227004a0b1499581e7011201e444d848b096e036c07984c71bd9122e33f868307fe4cac0f380890916131c07980db0962165492585111d5639d42618eae8a2302240f3932b23822202263c0791bd237945a0806507ce4692245c0790cfe37b473c8ed501e614fc06d84b10b2a3b442c18cc518f60f346cf42b39d5e14fc24540ad8cfe1a0c05083ff1d420c14263404f81424cac0f3808900f21a0c340804f1be63aa475e8065045e0ebc28880ad05651b26078849d018d0ace75e8ecf0d061a041758e150592038c57582b315e61c643e086d7018e157477f91391df6126c77845119d7a0ebc754806500f237cc0348ecf2656079c341867f07fe3a041f380ed064203cc0258413096e15cc2bc85970a22020c0b1820b2392) (ReplayFast.packedGroup 6 0x1e0c3a240c7860201940f392ad032e1c3c3d7874081471d1c3b540a1a3ca013e050804f235201e40518df31dbe3b3c725829d05464cac0318ea91d2e08a413b87130f061b4406391cb232a38540d980e5810e038c16680430139031e02780a1014601e46f9829d1d520a8c74b82291dbe4cac8d48e4b00c609dc38587bf0e42193c321838d1d9e065409686830cfe0ffc74080ed07ce2eec19482ad058a273c75e40a3832a04b48d480910d06193c3218681011a053c14e82a3071a02f406391cb0322465417781b30386273c1bb847101ca028c4ba819907ca157c04681eb0362469423c8ad68363192c34085bd01e2038c70b8e1d1c0e08dc56c85af1c210666321867f0cfa0eaa051c4710d021a0c17780bd0c9e190c1c6808d1d4638b47068e911d6a0114165822904ee2b5c38984750f061b4405140e5817a39047228e3f1c0238844ba822901c6010404e91990d99031e8d480bd032a031c13a8ea51cf63b2474981df01da461c11482f5011a06540968109022638bc02291c504f211dc07240c78cfe1a0c1ff91a90c9e190c1c6808d032a04b45eb847908f646a405e932b033202440d881090226031c73a8e731c4a08a4022827701cb00543578712818f02440d88113232a06cc0f5932b235202f407280ed07ce031c8d286d5058a1efc4e786ff040a059471382c71c55039605e8ea31c5a3a44114919b01c906668d48e3d1c8a38fc0f080ed07ce469416282c7139e390a0a7c0791bde37b40cc82f7029d06660469195038606cc8e591a900f237b46f08a451bba377c17b806303d601040cc809d0d961f0436b85ff018e37d425191391bf1066603c82c50592273c6f5414fa35201e46f68b411bc237940f583e724ee377c085816500f246a46f08063011a46540d982050e061c143d787a10dd61b6c0a680c709fa125c25185771bf1039608581650295028614c80a0817f02443cf40a1809e46a403c864f0c860e34050814f032a04b41fd82a517ae01e405f8df2814301e4050814e81bf193411b84f48143013c15280a0817f11d406f8bd2817b018c0328e4081430654096809100f237a46f98de5060207840508dfd0bc637ac183827c814302340328079061a1c8c6fa84b90932031c36c87af0e1e09fc113822f058637aa027c079009e028414e8de28143013c03c80bf009e0a7415983af01ca02840278dc9040202f414a80791bda1a0c3408de705ce0662168c06d0706056a05ec0792276450405e420180f237b46f9867f0d0237f423f91390c660802159c04f1b9201e414e8dea81cb0a6402740a18142013c03c80bf853a37ba050c67f0d0602841ff804f1b9201e434080bf1be63b3c7408ebd06420f9c1d78c4b188e104c0728f030bee18bc62440e5809637243418681096e1a94072829705cd07260a9812281cb03fc90040bf809e028433f868307fe0a746e480791bd637b41a38de48143013c03c80e5009e01e405f80a1009e0a6c6e480791bfa1d8c6f540a1809e01e4072804f0612028425b860d0c261c8c6e4920503ce072475e8efb0d623bc478082fd00ce126c22280c70daa1b643df87af0eda1d6426492a7086907260f3804f0e463724902829b00f237ac25c8df51be237ec17e849900ce101c222925c8143013c03c80a101cb0a6c6f740a1809e01e405080bf853637ca050c04f01420a6c16a40a1809e3724391829b00f237ac1d782d0809f19fc34080a1009e39847338e5f2656023407280bf227239a424c80f1039239c431986191ce2396c03280791bc6192c32182a31cb2172c1148dd5238a0f4c99941c99cbe44e473480f10932396c0328e61265612dc2b985770af213f47358e65080e110c5ef842f0626491c1178e5c817f03940278e67011a028405f8e6d00f2378c32586430d0219340c882a3046e396473185c11cd639bc2d78e650a1a173c27f8d88817f39b495f8e610376396c032932b1cbe01e46f18e6901e21b2436a87bf0eda02fc0c88e6f0c360aca05fce610376397c0328e6d0d921b543df872101e20f9405f832e81cb013c72d80651cce02340508e612656397c72b81e107ce03b407292d71ce2024c2528473234903967308e5b01ca128473240e581da078404681c90c2602fc0728e68839303b40f080652341066e049913081cb0194258860d06264b0205fc61b1cdd013e050867f0d0202240278edf1d4a3b2407281f103922bb40cd913926a618cc0788305017e192c32185d326ae482a182c0791bde0a8c749822923e1066e0cd81c983e23a9476480791bde07249a98ee3060a0a8c7494305896e15dc27e849905ea01941148edd080e110c36941c99d4a022457c8ee5094614fc03c8def0c961a040c882a3039208dc76d85c125e63a4c76486830d023adc17382c7163a16bc773423780a212120e4cec900f237bc1518e9304520bd40328ee101e24712072c04f0142039476f419b9dca14fc05f8ec90c96190c33f86810c5e172c77386171b5903967648e7b1d4a072403c8def05463a4c11480ed03ba0bd40328089238902b61898610809f0224050807903ce4cac02780ad033644e40728df31d523b3c7818efb00ca127c0788619018e1b543df87210eda08dc0c882b381f601a410f8225249e15e415942379d623b3a072c0a1009e02b40cd91390cfe1a0431980e5060a08dc192864b0c86)))) (q (q (ReplayFast.packedGroup 6 0x21ca435c39f074a200c43582ad110521ae0148019028e023c049883d0fb604a47ee809b10d538663d9872f19b1385e047809105960b1c7fe4e138b3616ca708c21903ad383e8118fd3036e4092706c59b055a11d42f54e09811e024c0488ffb20fa0b2483f4e078bde0baa39ec6a30e79250e25089429c0b166c2ea85b29c0300a40b08b37005220ca6fec08f0122084c0eb4dfb915e150c4544df9811e02440eb4df78daa1f2a6fac4230f5d37ce0dc9004848b2c5c0a542438486091432b4df181160bcc15b4defa3620f0c8c544838942101c21b92b10905130e0328229098512962528407086d37b60878c989bd7023425186b29bd30c040f792689bcf17642ea8d208f8b1f143d84de58baa16dc6f1d12d0ce93786035850e9bbf166c2da4ddd8c3e376e35b87b89bab13ac2894dd1910210ba6e6cfeb02de3f4a2fdc5fb0d8d36ee08180f51fd1223e24d8447111e10d2672c1e5021e068a670c58909b53346049831101b53266031922a8df3042c0dc81e503461be40a64c9780ba00d2648c22b059630da0d8c2f3065206c461b4c8d895210c263fc11902c1312e18883da98930d3c3a64c47822606ba621c5f70d2130fe27a8c358ca216ea604c6950d152f7e2f6863697af19f432285bc928b1a941b44903928a240a1dac3cd076925162a1894497971a741a5862e977713ac27c4b73884613ea5b1c69b0d152cee34d84d10b2d2cde27584f687730ee4345473b8e760d3c0d645e98bee17a2599c6890d0e18b2235c08108d52c7e34e868a962b050427c4aed8b46168401a4ae5811a022c2f44ad9842e036a56bc14306ed29fe1aa83b694fb023404589e4948b0eb43cc4a3f875a19da4f5c4af09ae036a4f2c59b0bd5277e18883e2939f01943ae925b237649a4005923a92fb03e44bac057231525c64ba81e512e125d64ba904303da42124bac1eb03ce07bc823497183d2079c8324943880e1134494c431111f223c03a492182061452379c0630a0e1bcc8a68150917700fc074845900e922b601f844108622206447807290ff033c066860c8f2302743c882069067060c15948058cae08e401a85a104e50b561f381e105a91f1e1cc8160856b0b1c11582b48f87015c90043f587ea08923e0c5a90cad1efe742842e8f6f022c17e8dda8f6b20ec91d47af89d613d23c1c78304f51eb602992008f53162411247a787ee1a2a3d0c05902220dd43cec183028d1e6e0c3821e8c57005c8c546298c5618a434542db81ee015416d92008f2b0f0c2f782ec8f2704440b04791a4a21c023c6c039036e0b523c5d23b002610c2174c4b705d11e1618c91428f07494c21a47818d82081a3bfc35507611df60dc812e8ef716141034779a31e48ea3b9c3190c190b8e06683de85c30b8c170868a8edb00cc21546e1829a47dc370476b8a0e05423b1c02f04e5183e1d283e085d30c6430742e585d21a2417242b585e64a1415a44c58eda13123b0c05501ea0b840e880a88eb303d4900475587ca0f6a3a8c6ab00e10c1616482f301161cd400283048817103420586568e9f015417192008e8f0c641f0474581c6010c16687348e8705ac25c40ab80a602aa3a0ce9d0e7f494c218414f83de053a182c2f306091cd6043921e89030194240471f811a4c5238cc2f5260d1c4e03392088e1f077c8fa470b81163232384c49d24411c162a789208def0bdc93346f5811a3a522b5c4ab0ad51bce25191a68dd7077c96c46e583be4a8a36ec49b26211b6e03c913a8db311748a7407580c201d2038c06100e101de030807680e7018403941a38112068a15ac08b0569069604481a4835302240d4443380ce10ca218c06708610276043809c885f019c217443780ce10da21ac0670869069e04481a684f7019413d415180c605420a6c0630299052e031814a88fb023423e409f810e027a15cc08b0571120e04684828daf061c16846d58f6e1bd2369c7b70de51b463db878a8d9b1f0c38f40158f5e0052365c7af0ef11b263d786e48d671efc96244c38f7e130a358c7bf0f391abe3df87608d5b1d443a746a98ea21cfa352c7510e691a8e3d3879a8d431e9c3c645118f8e1442346c7c70f2919063a387928bff1d1c3c245fb8e8e1dea2b3c7470ee5157e3c187908abb1e843bf45598f421c122a6c7c10e1114463d48640898f1df42a640158d520052261c6a100290b56073806105a90cd603283348973043c03191ec893f0dd402c818d028d122604991628163023c058446d812a1222148c06d05210b0e04982c2857b024c15e42bf81260afa15dc09305750b0604982c082bf01ac0af416180d60582041c069010502a604780a8815f023c057415d80d605720d5c091035506be04881ae814311b405041bb83ce06ea247c183226d122e3309174890b01b488c447f80f237f223dc0791bf111e603c8df688ef01e46fa447380f237ca238c0791be1104e03c8dec87af01e46f443d380f237921a3c0791bc10d0e03c8de2864b01e46f741cd80f237ea055c1cd01550c8618c9282860b21fc15a415b80d6061c0ad42d58f5a01c2159c06b02b509fe029918a84fb03a4351427987760b9a13bc69704eb198c33e420185ee03b41f383288363487438c419983ce019464b4197809603cc8c540ab811e03d4055414f829e0ac40a8855d0dde04b41eb414f8ab615643a183d6825b) (ReplayFast.packedGroup 6 0x72c0d7419981c201a40358f4b03be01b47c380d5036e081c381921903320f7c7d1485780da3a5a412c4390b0e1dbc41280cb01ae13740348ebb1e55209603680691f16092c034882f1f7a1dbc21c80cb01ae137473f913d010e1624035806900be3d547b7850302da077c07088570c4e3f4418184a91049215e0348f9f00d216247b780e100d63d540b68e3b04e237b2417c0691f7a10f47d948259932396c0088436849701a47dc824b0f233ebc21f8fca849701a43b78587019610e406b84dd1d763c9c013801708561dbc2c38ebf06e616240348f6b01c201ac7a881df0046005c12582c5078638ec0a38f6302c606dc3c8804304ca3de2125c06d00d23e247dc85891ed60384043806b1ea2077c4128eaf0c4e17347e6829f105e215c18184a91ef2092c8f7482580da01a47c48fb901c2021c0358f5103be035401282f5104a0b2415e8f92904b184c02f882f2346394c4124ebf80d23ee421c868b1f9639fc21f8fae9d77032c00b8def23623ade2f7868a9d6b0f6c7d14eaf80d23aba6f6c06d00d601a42248f551f163dbc7e18f670a060bd40ef808d094237b23b7c0d700d61dba759c3750046005c89e83bd1d630e940a34eaf9f3e3e642248f9c9d5b01a475184129d570b241668f709d530b2c7c64ea780d23eec7e484491f9d3a8e06b8069004e4c94050c0a108e5209621688249d433a847518e91888e11347484ea39026257406b85df123e15d41ce4ea18872035c065806909b63a8c7508ea59d023eda751c43901ae032c26d80691d023ee2750c0690db13a06740845d08be4412740d0ff08c24402119c23300d23cd472fd03d08c240e2119c23308962cdc81f80d70aed08ce59b80691e7610e472f82331cd63ce2119c06900d63cb47408f311d3e3ce2118c2330462144274fc16d0a061f9a740c5891e72110c79b4e5f80d23cec0358f2d1026397c7988f390886140c79b8589123d397e034806b03e2064a409c43901ae032c03485791d02397c40984db1e6d396e3ad925b229649a4004814c902715e472f83971d02204c21c80691cb63f1274dc59f0b793a6632886450a253a5e03482a69d2b0c0489548138a4a149c3fc813b0a92204a749c92f0bbf199c2ef4e918872035c065844b1d21397e74084391d26397c2308e5b21fd397e21c80d70196136c8804b1f9cbe2c7c1124e93889610e422680d701963a04748c4db22251746397836e8b9b174432285cc9d1b10e472d4e8b801a10da315c0cb0c553a0e74190770372400a741c1bd036a3ffa740ce8308be117474091049d1305ac8144e538cce394a743c65b0d1d3a0e740839700d23a0c29285270b0a146449787f91ed2063459b4e839d0201a47dc4e81888e111422180691f9539fe01380170bda10aa73ec3cd230139ee01191869cf31cbc1b44e779cee3c6c0dc8f589cef06f40da8f189253004c00289289ceb17b42dd4e718be21a2a1cbce71072e39d473180691f92111c8814e75872e12ec73a839b10cd39c61cb84bb075239d473886631cd539d60348468915b100c4564e73a5560caa1cbce63072d39c62ef8e6a9cdf0f1c1c64e6d80da01ac0348f8920aa05ac8464e6b9cd639b448f852711a139b628e852111b539ae3f687df0a321f9a2efc06b1ba90e5e1d385df00d641c41cb839d01960ea4112909f02d639aa2efc39700d639b483783a707520e74035906b0896032c112904b01ce05dc035866f01ae032c95490750d8a157c26f86130bbd39b61cb839d02de0ea4735c39b0fb139968ba84de873b01ac0348fc91ea6140c7dd439780d6143c48f8e65072e22ac1ce80cb00d2058c10182251ed90e5e1cb886c9ccb0e9c7324e698c1a1742732c06b0a1e247c4558e65073a032c0358163040608948254e6580d6143c455891f01960ea411287e7040605bc84f439d8fce0e744364e6381ae15ca730d23b231e054272fc0cb044a0ef41104e5b81ae032c26d4e598d5a1f323f1c5470fc5395e18e82a69cab236c3ef82031145394e036859f0b9d1c4e389923a9ca3194432a82469c9f100c21e842e9c9b08a491e404b809603cc0414753803e009c01680330933447427c441b8932123423e841b0ea61d92725c315256d392606780cd0c21391e20493249c8b14fc0d44e4183ca043c0a8417f82fe057231ac05b08d210aa318c6310d0a18d271fc1b3033a46547b04e3d83d6054271dc1cb188d38e62c78de1225138de1e18e35976a075a10dc06b00d2086c0c94e3380d6057401480da9c6313ac33586569c5f1a7c8a84e2d89f613b42154e2b8b3616c2714c4190bb216c244bc6890d0a225a713c5e5236e1a3a712c65b0ce51eb634481d70f5a075270fc59f0b753876335850c884f0d7c09b8376883f107c2138034928b25143c747b58f6a01d249bc4bf0c39248e48e89230aa624da3c6c1dd0f19381643c8885901a150c404486b8bda1a2a42ace01074e221c435886110320cf442a48798a96151447b48559c3a0eec047809305d60b942f888551109216e272923890ab09241d2839f10f2387c3d987890e5e336442d8e0510a921e631c883d10f233642ea85b31c431a843994e1f8cea17543f88969223e220c4924e1d8776023c04983451c0d386e047809103b121ae43588609c230ef404780911c21220e27588778cce144a435c86b077a37e410c88770a82)) (q (ReplayFast.packedGroup 6 0x9f473d8372885b1fb41cb85250ff10dce09280691cee074c3ea42af8fce04945dd4233833200ec092806b00d20abc1b98193046610b43f985df0fcd08ce157806903320494035837303263dac01d87cf03be01a423c810b0872017c3ec8233242203bc0708fc51e4e09f43c8423380da01a47c482f506063e747e682330c4e3f2c3fb839b0bb61fe21b9c03b049610e406b80cb033200ec15784db019601a401180170b1237847e485070fce084c40581af1ec606e48c58f26855f066409282af09f50b4e09284fa855f00ec21c819902c601a40b28f6b049601a423c80cb04e2215c7df82af0b1216346f08fc9125a141c10f81c706e63d8a157c85701ae032c58f84e084fb215c06b80cb002e136c26e8def16c5011e0f68507029900ee0238199055e249c169803b0332011c22c816701d210e406b80cb00da017c74082710b0e118485d90fd05ea09f435e8ce10ade44222c3c16701d2035c065806d00be42e487d82f504fa1af467091030adf07b46f5445980d637b2169c2d3008d0fbe19183ec855f0abc21c84591d010abe0928439004e005c169842b040f13dc32881cb853e16f201dc0470076426c2309098807700ec11941c581ce1e0201dc0d500d600ec0ef81e120c207141f783de838b00ec0ef806b03c641ac023819902e201a4238812508723a3489e81c50326396c0ed87d4807710e406b80cb09b6011c0cc817101ce00ec0e581d18ea21c0a0e5c579008e06640b880e70046081c0d981cb035e3a0a0e2c199008e072c0de8171024a10e40e28857202a115c80b41c580d63fe40348471227a40640c990171bc207120e5c1b30c55071628087e6808f01a40cc81cb1f7201a40358f4b02d2049401185871e46011c7af81af038a15ba023c06900d63d2c0b485871e46032c00b918b00d201ac7a58169021607940a686e9055e47842c38f23024a035c0d9812f034a011c0228fad1eea391c7da853f1f7607442b7c193166e1f9a0e8c0cb0e9e01a423880d703a21a2c2c58b370add161e034806b1e96042c73d8f5f03ca1b843be41cb80d2161c0e5477d80821df22c3ce5f00d201ac7a58199024a3a5c7b481651d2e01a40358f4b1f72064c280851f1f761fe42c3867d1d3f191c27b4e9780d201ac7a585891f7614047dc4e7f8ca213e272fc06900d63d2c7dc85010a32147c1cb89609cb71a1406b80cb1d761372729c06d0cce173a36dc54f01ae01ac0348027004619343218347264a461c28b85070db6246a417cddb0c391e060b5878100e11e9e35e807087fb0ff43d34811838a462a1b9c53f12350b7e32e86768333066411941cba2b23ef20ccc06b05be20bc226844b20e610e40cc881105be01e4746882f088211342258e530a9e378487c904121ae215c0e583730b1a05ac8504e5380da42fa417c2df00da20bc85c8461217520be16f806b105e37b6834846120d920be40882df105e249e868846121a520be0cc82df1d1a01e42a78439105e05bc0b590392132072c22c858c905f0bd416f80e9033207b4895445990ae0b4a1b9c4a700be07b428387d101d20bd43598c990d7a000c03842df9d1a066403482df1f7201ac7a8850700da11e42a78ded0396378421c8fcb087e3ebc49388570b9a1a2c2c686250d2e116216fc1990a9e37b40e58de1087201a4417885705be11240e6858d06e50b7e035806908e23d2c7de868b0a021a5c34d82de905f01a4417844908aa3eb271dd1b9009d072e34381cb0b2537b60348dec925b1a7c34583f90b2520460348811125a37b679a8f3908923cf2496c8111cbe204e226844b208120460cc881104661a1c2a7843901ae032c0e5859309b520464088232849701a4412824a90233a8c21c80d7019618a426e44598332153c6f0806b00d20dcc7a88fcb0a0e0b7a1b9c19900d601a427f84491ede3d5474f839910d90b7e49685db125d0b4e16990f108c243ca169c45708b24412119c06904661b64752844908963f1a119c23310223a02119c06922b23f2a0ccc81304663a840cc82d3088e11342258ded222610e4220844b089a0dcc03c90f910ae1a2c0e580d5019601b403583f7053e42d485090bf20e600f4073816b03be01c435e86c323d2156410382df06a2189c726911685bf0b7c71d901f036e422a710c22f23dd37b61198ea103320b4c2258ded03961134036806b214242fc83986e521ad16de71085b69bdb0dcc412844b089a110403c84390d16215c87c482588962046226844722250b4e0cc8e811d420664408837300f210e4036806b0b12209483490b92132039c0b5910508b243c442b868b05a61b9486842d387ee0a7c857803d00da42e406a80cb00e21af48f482d306a2189c726910685a70b4c19a90c4904b06642308ea11022162421c88252135215e06b80cb1cfe1372412c06b20da077c0b580e700da42ec06b80cb0dca434c26e806b20da01b485d862722160c0c895437386e63a042c38811a20611848844373888e113422591150b0e444a0ccc069033245647de8069049745647e5806922b2110c7e341cb831a008c00b8373039e051a0cccea104663a9c2c485870ede204c21c80d7019601b40358069004613741258825089211547a58f691f5a3aec0b68e7f1e46066431385cd0fe604ec40881b7035e3d7a0ccc76f00d244f42c48f690046215c75981991ebe) (q (ReplayFast.packedGroup 6 0x3d862cf85be9eb319a42e74f4b8bda3a6a79ec5ed0b851d660ea875903b13cde2fb861c9e4f01441534f2584d6170a35ac3230d691f7e01d87de9e37196c61848db8076232e465854711b53c662598e469e2704d427c4b4b8cba2d2a788c5cf0b920a243064f0f8a8e2e4a61ac14309f526de27a8685186926ce4d989b70a462e5a786c29f07fd26ce294851b13652e1e7868b86885b17dc2164f0d8a8e15045c24f0b944e14746be4f098a52146c29289ee9e0f03241128df89e0b3c14291852b19ed3c164f9851f14253c0e78190e70b0a4252781c5810afe42422c1d09321ca160c8744e5184923942780c5470a822fd277fc3070579366e2a18d9a9dfb28742a18a029df717dc7434def9bde4c92417c82f1c493be610a83fe9ddf139431f8eee9977155465d4ef58ab63a1a779cddd0e2d24a609289289de3156c3474eefa2ee13e2776c13b16e53bae58d854316113ba6607854317ed104620885ba9dcf093c2ea8ee18cb63b82772c40908d937862758de09cbf397c1b74ee384b24472770c7171cf344bc3d9863d1cf13b7e31d89449b3336642a385411a8936666cc85431aa13b7609d84fa9db7146c2928cfc9b3b151c2a08d4097232e9c2a18b909aab36742a185411aa936766ce85471a912e7e14d85cc970f2e1c2a18b9e9da33b442a08ed98a8e352a76acc1b1da715046084ed19aae150c6cf4ec59d8a32b42a18cc49d8b15042a38caa9a9b35342a18d948b6b447427a445b88b6115422490ee869f0d3c368836d1d8a16d2767d12d0ce53b3602d842a9d97168c12c85bc9d9317b470f4ec7850a169c1234ec5882a049427c4ab99d8a2a742a38ab89d8b152c2a48d549d833b0453dccad0a9629ea760c5470a9229d275fcebf1aae152c55d4ebf8a8e152454f4a519d7e2e1c2a58a509d7f151c2a48a4a9d77016427c4def8bda37ba751c5ed1d451ad635a86749d6717b47594eb78c62173414d84689bc7378c7154eb39bde11b22e8c7b3025217422afc55f0eb93abe2aa868e9d4b17d47524dd99bb218da756d1b50c6d3a9e2cf8e8d8cd23a32373c34d0dcd02c602a80b09d4b0c743184ea38d2a18b2750ce9b0b9a0a4c3184e9789a218b2748c05523153a3614585ce9ccf0d047334e83832e0bba740c4ad096a18ca73dc4ad264939de1a086369cd7119402884689ccf09941734dc59b8a19da72fd1790cf12df62ea85d916f939760988034947f196c51f4e5b8226051a6c1c5250a3e360a474c03b11d1228e01d88a28f2300bc01887910585337e66f86769c8b1a6c2c74e3f86820bba701c28b0b990906120877e9be70f3438b91670efd37c60d691790e2d37be2089196948b29143e54ded8ca219142864deba2d21a426f4c59f1ba11e8e3d1861c9bc3198c2864dd18cc21722690c5f71a4137162e887b28adf13c432b45698ad215ba693cc4907d91f163e286768dab0f3463c45eb8daa1e642f5458b8b16349a691c0d50069347e2fb918c99c31a941b54b1f84de1702522c3ad0e2d24a6124836e924f09942e148f58cb644ba447c26505dd20ce52285e8904b0c4c31747b78102064a39ac1e70f6d038e07187348837101420d480b80ca37a23bec0eb111d1bce0f686f2860b038c18243f582020fd2086c10d0ef91fe60f48e448fe712a421a47e78d36380a385c2fd0e151c2607787088e0b052438246f781da1bda37ac4a10de915ae0f7856a8fb303e46f745d381120234733808b1cba372497a864b0c86174a36dc02501aa0b0c0119187240a01ac03483470686043c238802701ae4c9423984a11d5a01b41eb82f50db611ec2bb84fd03ca013c8dc8b4105611f562a0854711e91f463c088928f9f0a94318479181b24c923c0c089011629fa2e9c5d312051dbe323867c8ea3488c000800d1ba11d3e494827a8e27194c2e746f981d21b62378c40308651b8607c80ae84030b1c10046d992521c4a35dc4b70ae518ae2ea8c8a829f053c6f990788c13197432f8dd68c0f175c2ed8dc48bff34942c5c5f71a3d161e334859f0b9115a62b491588adf15a47e386d91f9515a64128e808acb175c2ea8d22891308a4180923a88b3169c01a442d8cb6448c34743cf847a12221b9c121230d0abe08c923084fb0f0c34d8eb6849704441bd8832846708d4148405f8c0e0364304403b80d6017c01d823308961134839423380d601a47a884491ea9086e35d868e8333077c0768c9880f330dc38e8df080bf00ec125823300761134220844b21f200ec0cc823300be10e4225844d00f209f485081671cf601a4092806b0326074c3ea814f837a06d4800405f855e00ec119819902ce16246f0805f0fce141c216405f83320494157821b0b1237840f88579007608cc2258167089a042c02f842d03da129c283804706e61f4445586f10bfe19e42b285690f7a1ab41f583ed079e0f34074814e885b00ec226844b22290dce283842c855f00ec74882338076066409282330a060abc59b891f0a4a10e42168e6a855f00ec1198443055e06640b48503024a2cdc09280cb00d601a401180170fce246c0c98213101606bc71f8f610df2462c79242af833208cc0b4803b0a060494157837308b216241098de11016151448d4459966e247c292842d875224ba1b9c06b0fce143c2a7858908590abe0b48503024a10e4035806903261f9c287876f055e) (ReplayFast.packedGroup 6 0x13602680829a470efc3454cd582064a0a48bc5ed0b7923b6094917c91c70c349a048db9f8a442a465cead0c5921162f68207078209a42de865315ad20160ac8e988ffb056428943398672181431847d78c8e192409142078bda3b2c10383c304ca0d047338e9b0b8616f417780930c96168402b80a516c643bc01190d0857f168421085ba840f17b4765820709b60afc7648e9b0b3e108412488050d3618bc31b85f50c0618148d88def1bd6210446588db024a073c2c9854f0fae43440368f5907551f5e47688e30fae0dbc39691211d0e1ff23ebc7d70a562112476c98910ba20dc44f88c521722602471c21b122d236e2f6859f1d3613dc32382950b9d232e5b18e3b1c6921061de82191c6920162f682bf1d9210842cf84db040e3b2c8a6880521a201b47ac913c900b03248638687217d0afe26d82070bda3b2c15f869b0c5e18dc26788050b7619442d084f90c2204d40688d22900b0afc10385ed0d3618dc267862f09b63b2c210861101a2035486847f58a86319a15fc2070bda3b2c15f868722850afe2f68207057e431c46d91430cfe136c88e87f50b8616ec27c86530c8a04d440247f58bda081c15f90c711b6136c21090d089b717b42148f24857f0ef434e8bcb229a18dc10c84cf22320ffa103c5ed040e0a7c74d4207857e456410385a304b20a0c1b08246840f0d342f6834b22b2232c3e184db0d3637ac2148421057e081c092813509e608ec6f79163039e164c2a787f5006a01ac2bb866b0a251fd63fa88408ffb1ff429588ec8feb25e4471852b0fe921064208989106e227c462885d1302335412490b89083210448b4cd5906e24444a9898108ea4072420c65b22e61ec4890869310820f3444a48418cb6210466a917ca2c72d8c71a8b33a39e013a103c5ed040d232e14f85c289b7456415f8339069a0d2c2108429230a136c59990c722c604d409d80830ad2232c883918100694616214842101a6035c883918101ae108421480d321a12cce30884db1665458e214834d06960e648b151818b4609641418246a2f3194427a51779222459e2a18952a2b30a7c8ac4917922e150c4ad48d58fca1fae291852b11a91f963f285430fd5458e900822503b545661a585ed0b7a19448b583aaa2af171c32b5153877a08640ed51518a9e164a4e1c3cd1385453e33581570a2545361de869d217e18dc10a80f91c6944f601d8866a1a710a486950c79c3604ec78350c18b4609742de50b38c0a0b0a852d279009d18263048d909bd704ec10981d306e613da099c3c103b6075c09990a48fff0f346f58cd8825f1ffc09750aba49a104a3a9c4210ea5318e8558c7b0a86318a855c5410a8e3182854c2c70efd42960488034a00f401c85482c92149407680e90b30596431a853ce490c61404604a913ca01b1a1c3175009a012430480882cb2155402680482c7059a4032804d0090592429a8a3c413249a013a15fc307057d450e85f8e490c5d45061e39126a27f0464159513d881200d289dc46d0b4210242e04e89a26e40c47448f38a273042c0a65137a2623d440b89048a26305940b38f6aa25b0c441615125a64a013a207c40f264914f639c87ab0a7a0eca891d1490a19446618c8610a2170f341f550ef847600d426d80d521dd3a067409278a17f18dc885862ea06b42fc81a50b9855a42e288bc669220e195a784c3cd17793c167848f048adf047432b435f8cd615ba1aec35d06be00d2869c3c10842434a883c361220d442e25884daa20f0d8c01a50fb895e136a877c6110c61439634d8b630c5e435e8c1804e9f5f196c7d750cba19643ac1d7908a8437196c10d50d38286109a66acb7106aa311265cccb90a8e3352213c42706ee0d7401a493392c6255c2a88932a1a3447401a813509ed2f061e68bc0a17f42fc83150c5879a0ec285fc1671f4d3f367e68a1d0ab6284a3a8c0670ea1045608a81170cad42ee0678224841f083c06d50b999b20f3412050b59c321c5a857c11b0a25426e05281d6948b2914743509384262cea4cfc99f15fa14ac4d1499f8a3e148c4cf45b78b6e0da2848c54319e5423615985129c53166c714507f8cb619746c94bb18cb630ea5d1c5d517612e3e5d28543171d2e365c68543174541f65d48543172541e60ed8a2781f21f0a506ca270a8628326b5cdb50a8635aa83bc2130b2d2ede5db85d716fd17962cd85e49cdf197c7374ee189a211a2712c24f1dc137762fb8ddd1c491e8e3c487a2a0eb46c42cb506d9cb21a42835c66109c5412e06785769fa315047e850478a8e2fd2821c5d916c93b7e76f85b28b4b19442e744598b4a116261bc5a7186d39be398912109ce156c2848693029239ba81ec523146140e62a18d56a03317545228efa8f8b196c3e2501785ee03c48d24a3f86b228fc3e54945928a377a508c41509f5099e28d85291421095e12b826700694056334828b200b16942e750038bea17326afc5431abd1ad62ea86b480f30bcc03c5001869a13543184fff8ce644b47094ffd8a8634ca7fdcd330ab6355a1a7c4e5069d3fe60ca81d48ec701643b14fd18a8e2c1a7e6c5530aaa284265dc55319753f1e2cd85e69f8b31241b54fb7881610aa7d9c0cf0ae93ebe89286769f5b040c1124f9f8bee3bca7c5c7591f13015c0ec461f8646187a61bc2850b9d1c6e11580150e3630da7b4c29708cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2408681ab1e063cfa020c57907ca038404f8041038205c40e8820c813f07c434f859715a60e9404b91530382027c4c9803907ca3b8c78181ab2052408c0bb81dd04093b8e0ef816b0409264e59b8f0313263cd204fc09722a606ac0708ad303820f942bc8ee303ba082438092511e5e3cd401c809f04e2125481b4f2f83822b4c59b83a5012e454c7978f0313253cbe5698ee303ba07042bc803908960e9478181c52051264e79c8f2d02da140c4c94f03966e13dc277815c9dc73cbc816844b205d3b7e16482f306513ac695583289bef37dc7b1816b208906ae0d584f69cf310ac0188eb087ef0fdc739c629020a1372297c5030a5d1e76088879c9cbb101c25084309c9b00e40394df782ee05b479f4b0f823a0582582c01b16092c2e06985769613017401a84211e49059611582c70361042e0858164960b00c421541bd806600c4582416583be05940de8041025e082a582c3650815297652f854314b90c162f1830495a707c434f83a515a52bee179832e95d30d2c26e4ad3846e165a565c6970b2d1dee077877a8b073c0c2c149a1823205724b1c0fb0449190672687150c821772411c9cf086207fe006801323dd07e60fc820303fe264a0fcc9e303f229da13cc5ef04f1208641086391dbd208673c8674883f37dc588841f161e17545858b0d0b3e20842df8249159520866fb8b11083e2c3c2ea89631615107e6fb8b11083e2bec2ec8b0b161a167c7468ad2883f37dc588841f160a208c4d08e5d15ea447c3de86ad1dc62c24410831d07da07c459d48219dc62c242688e5d1bee2c4457a88210c6217d45898faf079a2ba26edc0e91ce601d2565cdf71622107c5828ddb1596208432e82d31b893b8e2a08b069cbb0e4c5694233862e08ca411c39915a5208620f8b051bee2c4428d8b090a46268428f8afb1042208c4ae8b0f0baa2c2c586859f08462dcc2df84f5027a3b8a4aec0811dc1107e20f86671619107e6fb8b11083e2bec2ec85db16162c345878ec90bda3d2c765826b12ba2084411852b1342108472e8b3692bb107c6ed8acb1bee2c4457d85db161e17645858b0d1626196c7a582491c9e371220fcdf7162225745878b0d0baa2c2c2cf85cf083e3da42df441fa0561a046fb8b1112ba2c3c58685d51616167c61b88211046107c2788fc8a05737dc588895d161e2c342ea8b0b0b3e405e2e782950b793f26857865692bb2c34410882312ba180c30280db00ff135403f846892bb3f2432885cd0512143480088211046036c2b6895d160d3f262e7828b15a53c9602e82729c9f049459b4df787362b4a6edc39115a528fe28d8a3e92c7176c2118afa92c317b421185c292bb1504584492f9bee1a4a486c28b07c512362fb8de30bca123430e48b1893a07bc80b487586961a747a586370c5e170c25886111c920c5c15383a500a2118c04148519526150c553484989e2144a405c0f1093a46923b5c5f722820ffc18e8ef28dfb017480846f985ea1be21e8c0f107a11bbe03092e08dd307b428091388d83126c2818e4e8a2b03fc03485148a0b024c18780da89731284203842e891307b43b543d58f86076a1e4c16b20a50e760748074872f19748bf423187920fa20d1c3c71e4904b609680d70aea08b4036806b03460e5c32d83d522e61ec489084890aaa0d641ce9103217a41c481583010a0a042c0f58167029608c43bc4489872e068c1ea812d01ae15d443a803b00d601a488190711f9240fc10d87c5095210d408581eb02ce1d6c8a5814c87ab24341cbc1a307aa24bc43a839687ab08b42aa83971091068e360822c825b08b4360822d116221d41cb80d70aea2144405865f045a0494036806b0046005c28d90bd20e204b40d98147035e058c84484b90dde46ec3e284891b8904b632f822d0a3601ac838880b024a008c00b812d028e06bc0b1908903ca043c25c86e923c245fc0d1412d845a146c0359071073a04ec096816b0fc504b632f822d0a3601b485e806b20e20494065909f044a070c1f2908903ca043c2a081a50dfa1f14096917f06020f52499c3970cc621d248fd1690359246e2a388a6922719bc1d5490d845a146c45849018276064a477c355076522c62a388ee8d83151c489420581ce0814360807290eb08b449985550aa6246a428c22d1093151c486480f8a8e2402405c22d0a8e21223f6c003029908b64ae822d0bbe247a3e9ce991ca508b61168851072221d2284cddb0ce908b64ae88750cd208b486089610cba01b42e68f25073217d41e387ed0726148c45886770a121ef48be86ad02ca0faa398c3550a2118fe39783551dde1442284d0c112c201b40358353071a0f1c7d78962845b43044b0806b045a41a429190c70fd908b686390c112c201ac03487ed0a4643bc8248e89045a0e7c45881f70286203a116c06b00d243044b087ed0a463d4482a90ef2092039c89b803b0cba1f4c428911f22fa37143d8863f045a00f439880750a121af435584a712c647a4405923d1f5d43be0658225072621d282ad055218f0e6443a505580d601b486089610fda148c82a50c1873621d280ec5ef0d3a0d143174fc5a3160bba73ac4231ce93c96036806b0cd23d64329838c9d5b01b42e64e7f8be239fc2e04e678bda108c70f4e3b8be243020bfc11102fd37be03192108e7f1cfc91e4005800a48ea693cd270359) (ReplayFast.packedGroup 6 0x6cc0dc8f6d093e3cea4c5c0951f82101c250802d003210c421c843f08563ec2491c6610a0e138c6f08922821f02540488fa51eba25b47a4810f1f5125b633084e301a615ca087c10f0de51c1e08580d301a2032404a80931312221c334889f051620641cc8f59118a194c1e6838d1f4a3e3c7c28e330942101c19a84fd0e0d20661c98854902b3c7c7b882cd1f19042e40c895301223d7c0498f910216227c40a83af1f452056068889f07be0674708881490330e9c1d1839b103202447af80931f22034400c802b1f0e08bc19a870d1d72262c7ba8273058a25b24c5c0931f2208bc0488f5f011e3c8c06882cb12db1c2c75a48198736024c7c8808f05320a547cc82e51eea0b1c40c410b81a615cc0488f5f012a042c4a948e381a60344306848b0c21215e34386891ced1fde14583410bde0a9c1cc804b05de0b9434386370c5e03fc859801d01051fbe2f78c088f3b38ac6f1878f0c7633823c6cecf1c551e1e3c38c7b0a9229b23c3c5450a8229ba3b6cab30a92367a3afc5f108522c7a3a2c2ed01ee462a3a0c3bf04c20b9a39fc3cd20da442a13dc22904f518f631e83688e6f08642c947278f0e16c2383d253086d1c0e2b68e388e030ff431646d58c0a18ba367c66907190ede1aa82ad076d1b262cd86750f661ec429acde3082a18fa297c24f1041142600e876c89e7280c2a58994898709942f885bc87fb12dc47143f78bda18b2040c2a701020eaa1e4c0e90c362bea1dcc68903ad0e0675892a486db13ac8a743298aa63a1a182c543151d0b768928409009d0b662758b3709ea016c3ce42c1966e083602d84f4841312dc3b9420581260c4c66a41d183a61f640ea41c586023a720e0c3010e8106de3338c37200a00d20d5c4a90db105c618982c2821b163c081859281cb330c36a8d9281c73fac81781b72061027611784a90e7d010e2848620808325b441b824f10b900e60f8869f07ca15e456981c10082164c08681710e6e07140a183bd0d163c6401c81ab00860fc407281d0808703845698041021a05c40e081c5028607c439b869f077a1a2c2c98f19007206ac0218597095e0f942bc83ff07ee18a421c842301c617cc162809d0d9e156410481e103be3d22071c16b041900e60f8869f077a3c340f8869f0b2e164c257805b01c20f942bc83f1052a074416082c50bde0b6410282090182077c3b982dd0072038a16ecf451e9a0c147ab420585b20b140e880e10e024944102809d05e60bd401c8f80858316e4792803308562cec2f942058e0e1ca40e880e10ebd07160708ad3008204340b881f10e6e058c34f859700b607041f28579038a0b14717820503560b741ba838103a2051c0148023022644a46fb82f103ba0ca410485590e4d08160708043013a1b3c2ac820903ba311c6fb41c5838a05c4086869f03e2164c2cb8ad3040a2b4c0f8810d02e2071439b84231676089e2f983fc841b0f940bb83f100ea418c36181e1041907160b8810d03822b4c1f2857903a2089c0e2804102e2058c02d81c106ea051c0178f250726108c52d41c583e22b4c020810d02e21a7c2cb859303820b040e241d183a205dc0b5905e83a307447a342c1887208160f88737095e0fda0e2c20508721a7c1f28579038a0e04113c0e5035706ac0bb83c881cb038407287450d9e0304106c559041107160f8873702c6016c07083e50772311c0a38df7005e077410487070e520b0476f81c4840b13cc0b581d182da3e720e2c535007205dc0e2905883573de40b68f4282e307c45698205044e07448a381f101c22b4c0e08041021a0f942bc820d0e061c049288205044e14bc36481710d3e165c2c984af0dfe1aac62381ab024a0ee471784c3074a263c4c5898d06aa0db43968999166a0ab453f878d0a6b3e4c7c884491f2d130e0b88e2f0d3e0ee402086c900b60e940a3802f0581074634f8597020a164c2578ae8835706ac0828ae88357010c04e82c501ca021c27981d103563d6c7cd8f99079e043c20384c31f0505c62978227040a0f942bc81c101c2083438092510e061aac92d810d03e20104569817089e7417c7a3844b20b90e0602d83750b7239e20b8c69f0b261a242cb84af0d0239cc1ff885709e6016c1c084d70bda188c2f78cd1085600cc01680310aee13f43fb87ef02e214d401c809c8fdf0dd45844535812e402429a87ee870312bc1c084dc8fef07440d547ef9efa112c85846cb8a86290a1c0c0cd20960f8c1c085128d9307c404b83368a6b11242308eab1f3114be0e0822703e2025c1d28991066f0ef471a4227840a0f942bc81c101c2083438186ab021a010402d8ad3087210742118e4d074a15e41f2820d0e061b2c21c852f03e22cec38387291d1e496c34f85970d92384429a87f721a244a411382f1247628e41978289066e3e0a29ace11077a15e421c852f03e21a7c2cb84d30b2614d43f790d1225228cc19b82850b9a1e141ff45358baa14d47dc8e5d1f7d1b264cb899b0baa0e9c4ce452f9eaa3f2c2978fbc840b1a7c0f882710b2d07460218070821b07c402080970222016c0c1810d056505c60d581711eed06ae02180e51d5202720b8cf7f094a3dd2086d1a9013e0e3c0a3409f877a075a020cad303e20e9404f804102e63c0c744410b9f7614fc7da404181c22b4c0e0809722a6027c2bc83e5021601041d2820d0e06)) (q (ReplayFast.packedGroup 6 0x3f6c14b8fd9058e0f3c7ee4401888a0be430c80f109361c94390872b24b61ac42b38c8d086a18042648401080e15547f391491fd91d967ef82f901e2111c0d58fdb052a3f7c2238619093603c47ec803d00ea1b1c2b383d187a2151c26447599fd611247f7474d8312183e78a815b88963faa04ec09d1fae056c08c8fd503ce46b47f0409d83ba07847ea8fe1227e02747ed83150c1d027663f92651fba3f9489f81891e2a3fac22584fd02c602747f8874186320f8a04ec09d0fe6001c440471d880612a421b47138e7623ba385c5451a8115ce2f783410e8112465ee83cd1791053e0a789d288a305bc0ba817720490f6607383d88597114416582c71fed11467f982c920a10ee650f85431409081e24d8585088613220dcc70b05d9053e4e189c482670f345e2404d81fe0132085cbe30a96296a042c45121fd0086010808f0122381409d808481c71f1c0c94085810a074a00cc019005609cc38581b8810b084c0e7402182160214010808f005a006401588790f9e04cc44240858216038c0428b3b039d0216071836702160214337802d005200640a78125028e081c46a83b90a8622441cb891c877322341cb88f0840f13ac27a82070855053e047809103a63812071c367021602143b285db09221d640478091077222140a780e28773023c04883b90ae623342a188d68ae7108c61f40e3811e00a400c8091028e038c4424491810a1d942ed85d506ce042c01485730fe225a4291892509d6199c248908c8ae7034c064808f005200640488573028e0ee46fc8687039e1f942cb852309ba108c70f87af125515ce5b98b370fd61f82085c71d0f9e042c0f880850192206410f8573024a386c1e187650baa176c389874d116a2dcc4524713824a1c4c5b9881e8e9b0c8c3a64765929e150c4854573821615cc3acc7590a8602144a785d512811d66042890b0baa23fa2b9c10b103207c406880c9012602442b987590a8622a448589050b3e130c1a8841f06460fbc3a5853b0e5e420470b836e8eb3021406880c9011e22bc4a788f70bb6235c4a3859f09860d444148323092a124c211900e8ae71f9406488190216021406880950eca22bc4a785db11ae251c2cf842309861ebc1a88573123a0c8c3ac47658fca032440c810b010a034404a85431152242c2ed88cd120a167c261842306a2107c3d7832311e21d6629190d48217042c0e7c1cf11f6150447b41cf8a86151c49e410b83e202140648819043e042c18e8759039e37ec3a6c3ed0e9a0eb43b347598122032440c821f00321c743b2810b0e161e543ac8125063a07c43e787db0a8622a4693888c8f9f213c2a1884c8f2b023c04987948e170064015870a8217032440c821f0eca1c7400c802b021609cc0dcc3c30371042e40c87650e3a07c43e781250126023c17280950ae61f6c2a188ff109a093c08547db915e213c44886f512b51f3e049808f05ca032440c821f0eca00b400c80910eb21a243f3842b09f51da632a84f68ecb1d9442a834b0bda1a6c06980d10c5e3a9c30847678fca2cdc3b38543223e23c23b3d11f12391d962f680c9043e1a6c38e80850cde034c10384d11cce232a38ec0c90e3a087c3abc3c10286386a38ec38f10a91c4e04288350baa20b2385c34104e51c1e3438f0687b70d043174085810a0e8c0428391110d043e32486530b910216042810f22ed06e604780931c0d043e1d4881901a2023c048810f0e0e074c092839b07b606e46f088651112218401482b30fb60f3441e887310de1bd42ad816b20c91c1e40c80c903e2089434b867d0c8e198427b8125112a22e44bf88590deb0d5446d410f9032032410f80290e0e1bd4037810f02ea44da383c0190052051c08787070736200a383c08f00520244071816f1c1e1bd61cd82b2821f0e6c3ed40e18bda21d2042c0e1021e038475380848b5f18342e64573883e150c41441a7902a069c78e82c71e41069e16482cb1ee50386443808510fa034c0688de90c1a17b42cf8661202d021604281a701c2221a28bc6490e2503861d480190192020c07091750c8e13d447184630f9d127e7ec85af1fc50386070866110f9038633e829d0d2e038424f41a78736069a24fc95f0a82251a0d3c1a712f219a4248c28b01c1069e04289891302069c248889f079a0e4444f82a3011e024c24f834105c9127e049883700820ab4851449187ca03441ef41a787262312085ce090a76401a042c10b010a043e1cd89788217021443e409981a2034c308408581a2021404c866907c5038606980d11cd1026607080990292021408580d1021e194428b83e30736025404889531262141c7e0853b1ec9043e2e7808501a2243204cc09901c3038406988830aed03860428b0b091e2cda04cc099010a03449314099821602540488f3f1ea63d3429f84a7080e026423e876524b610dc27f8f5081333d4c04a8f4d01223cfc29f808f1e2e12447a789530cc2034c064906b1cc902160858067012a023c042809301221c1c1cd8e01021e25b44b880e11e7e3c5c7a28f531e9a14fc25380990dea238c7ab409985fa14fc1d787690ece028c38e86fb0dbe1fe40d38099001e1c2a0dcc0d30ae609dc2bb40e18736380408781eb00ce025404780850052024c04889231f823ca47b28f9509420ebc17e898b0eae496c75c91e124d2324467280e11ef6) (q (ReplayFast.packedGroup 6 0x1bec0d484b7096a127c7f6456f83ce004401887b50ad712842b3d3251fcd06a60188567035245247f341a982323f540f384830df6042401782c31fba0ebc29d81a88acf04647ea803109061bec084802f1fda4c9424fcfe70ff20ebc2e2448382363f6c388802f066a171217ec0230052037407580db09623fa2178c1191faa008c0148ff105e2037407580db1fd212bc2568fe51fda3f9c29f87c7094a127c2b542f19fe204647ea81e702363f6c0328011005e0b0c7ee822f075e0bc415c85e31fce1ed4018849726490bc604480111d7208a4711411b8706046a08ec4a9018e3c54223925e82373f946ff811d023600bc14885671fe204647ea801105fa0a7478a84830ade07a47f684b3095e3f9c7f482f10ec9120e01780eb1fd212b42578fe71fda14fc24185c585863f722b7cdff0ace0a7478a8ff1095202242b742fd9bfe047408d802f0522159c7f880230052036c17e8f15018e03fc7f442fd8052008c06d80dd1bfe047408d802f0522159c7f884a902323f54044801105fa15be0ad925e85fb00a401180db03ba3f5c6dd93410ec905363f8814c85f73fa46dd80ff1fae3c540b5844d25510bc67f2829105262e7c7ec8f1510063fba008c2fb00223fc417c83808023004425a8fe7096e3fb47f282fb05e2042401782c31fba0bf47f08e4b0de63f4a008c2fb05e2008c014802f01b60b0c7ee82f31fbe15bc00888308adf0d3430545678b8a455a17dcfdb05f63f741788505805e0b0a04ec1ef013a0dfc7f0422989523f92103c6dd1fc906267ed82291fca48f438a8e850a0a1f940b181891fd23fac0758fdb1fca08a491e87150ace003c7eb82070c2a3fba282c4a90eb210d2270c30d25050b1e38a91e91d0a1af4218800700ed06267f580ff095e3f940078fd700d23fbc010844901b60a947ef80ed03121ac418b83131fc23f6c7ee81e107ce0cd43888e8f0ab21c941058afb0af2184c27041899fde3f7c03480ff0042036c17881890a0a0a5c1448fdd05ca3f641638afe83133f947f884a9001e3f5c7ef80ed1fb6173441189f703be06247e9454d801e15347eb455f88ba3faa2a6c16d1fd503ae07580ef0a99070622685070382004c3c1455d9b9a3c522aac0ed01d215367eb800f1e290a6e17c829a893f15743ad44558a0e10d2201c29d1e290e0614c8fde85773c547f083e705ee039c14a8fd907020b1416382bb1fb90a6e30b832e84a702e44a1803d10610616226874e81f73f8c201855e818f0a6c3f08fde801f0a747f5800f1fb63fbc01080fb00d2094c7f18455030a3fa42588fe50806031c7ee8cd106263f844908fed094e0702063cfdb1fde3f9400781851fd2094c7f18455004203ec0348cd506323f840c8849f066a3f4c38a8e850de213f427f89a11fda3f543d483e5018d127e19a87151d0a140c3784185830a3fba007c00f04a706447f58fef046e3fa40c2c1851fc9003e7f78fdb1fe23f8c1298feb08aa0a8c00742539fde185c3f5400f9fb2127c320400b83d6018c005926905623a3c007400b8012002c730422b8c3203c4178831506223f6c7ee85551fb20cd48aa85dc81830bc41848fdb045e48ec8c78e4080233f947f780dd019e033406480111e2a03fc07d81571fd23f5c7ef861b05e60b1c195872b0ace081c7f54011845609247f28fef01ba033c01e844d00ea250c35e86bf1fce00442a68fdf058e094c723849e802304147f4801109363f92008c1011fae04147f480dd23ee475401e808b1bfe3f943be86dd09fa004438780c105fa0bfc7f08ff10b8a171c2b78fd302d6052a2b7c38902c2046c2b7470f80c21c3c3598fd303ba07847ea8fe1071231fa3aac83b00e90df60b1816b05663f4a1afc2f3058e1d541c0411f862a37fc017811f06fa195c1af866705210df601783150b8a0df41484837a3aa3f940ad8434906b05dc9544831852a3f62416c2a31fb11de600880130ef20532414c75b0eba452c8dd814d001f003c91d415780d203f406d4153836606ba04ac189030e0e0c7ed8f1502c602ec7f5837f1fc202547f4845d10524aa204ac15702a6025407f80e2812b01ac0b18feb03123c541c18fdb012a3f92414c6bd23d2071204ac0bb018a125c22584a109523f9c7f8809501b60c4c7ee822f247620ec954481f8816325a40ac0fb1b763c543ed803d0afd200e01e89428a2b129c28a8fec8fe3140c7f547e58f8e3fb22bfc0eb00e9061601087e5001a004c2038fe70fe215fc25a80fb0fb601a424d843509fa140c27f8fd31fda06144d08e3307fa1e147ea83171fbe3f840f38fdb01e247c23f2c7e50fe33fc41e887ea8fcb1f6c24d84310aff008407d80690eba46ec3f2925b0ee21f6c24d84b71fda15fc26487eb854a3f7a264c0f10c3613223f2c0db05e20c4c18b8fdd10623f6a3f0c3d11fdd1f6e2218fea8bbb0b1c195455f9fc6127c21f8c8d0abe1772241c5e309061f1e27f8fea8f6b022c71047a79d3a12048f480010f4d15563b385548f2b12a492d8e8f0862004c91e476781e20c0c22381aa8e4309c47f146b180d203fc3c2860180423fba28ac4a109363f9c7f480950a2915561518f148803000400587b487a3111430c80f109361004218925b07a1100630c80f1088a126c20083d18ee20f42200c013000e186417c80f108020cac16284450d563a3c03a923b1e2a) (ReplayFast.packedGroup 6 0xc47f2800b092e15aa005c0c11faa028c7e980110212008c014811d1fda0adc00580c71fe200bc25b80db00c63fa46dd80bf01fe3f5c7ef8f1502d60662031c00b023a3fb40ff82b700c63f6c7f280a31fa600440748fd703be043a074c0c71fe204747f680631fb63f9400880230052003c1fe87db1e2a3f7c074875d1d0a46ec36381f481d33f943ed80c71fe204747f682b7096e00c425c8566818f002c08e8fed004603047ea80c71fbe02fc7f48fe500c63f6c0ff82b701463f4c008810f03be3f5c00780e8818f3f940318fdb023a3fb400581ff056e028c7e98011004600a408781df1fae003c4908f150ece3fa2005c2b700c63f6c7f280a31fa6004408f80c71fe2002c7f0830b06223f7c7ee822b066a3fa438a8e85094a1c74114411f856e018c7ed80a31fa6042405b85551fbe0c1c0a881a51fb9031e15b80a31fa60044084831906263f847ee81eb0aad018e08e8fed018e0c3c7ee808b00220c247ef855501463f4c03183151fc207ac934921901b2042408f8fd71dee1bac201411f81463f4c7f287f1001e3c5406383091fbe15540518fd3062a3f840f5830f1fba022c0088122818f04747f680c11faa04840518fd300220424011802903fe0adc0638ff1005e12dc06d82b103be07ac7eb8fe1023e15d410e83de818f08bc0638f151fca0a643b242b79fca028c3f88fd2818f031c7f2422f823a3fb40ff8fe501463f4c01180291fd224842578fd701b6077c07f8f1502d61fc47f280a31fa600440848c990ea2023422082298e423f9a0ffc0230052037407580db095e3fa20abc08b029b37247ee411d823a3f6c0518fd303da3f94283801105323f7c2aa829d052a053478a8fd9007a01d436386ef1d0a3a2a0a6c29d0c1d04760ab8fdf03fe04740a641ff9fca028c7e98109060e3f740d28488805f00bc04585c482af15540a6c0a31fa607b47f285070022043a091c1091b9a3262087c9cf03fe10da060c10f01823fc40518fd303ca02247f280110212008c014830d05fa048c06d81570202041478a8fd71fd205ac24d8dee824703047f880a31fa607940448fe500c6004424b84b5096e12c436f8fe71fda3fa474284070a0e1f6c217410f9fbe048c0878fdb1fca028c7e980230052053424b849b0a2a036c6dd8f150dca3f5a0a6cfdf0aaa0ae2091c555014606543eb8fe501b20ae42538fed109215da060c0c11fbe15540a640c182463f940518fd3060e3f743f880c0829b3f9425482b882473f94254810f1fb6028c7e981e501120044240811d9fca028c7e98109004600a406e80eb01b63fa4257811c821f3f940518fd30212008c014810f01ba03ac2aa8fe91fbe0c249ac879f023b12b47f686f31fcd043e0ca810f023a028c7e981e501123f94008829d04523fba08ecfe50146008c014802f092e12a42538ff11fda0c5c14880db06c6048c278904a821f0654051810f023a3fa40ca822f062a0aec0518fd303ca3f940848023005212c466a8fef01b63f5c17d80ff0d7a3c548fb816b0299047614582991fbe065411783150576028c7e981e501123f9403180110936047415b8ff10e523fbc30d832f07ca1d1a15dc0a305fa043a117c22f1fdd0ae67f280a31fa602240f2810900221fc4158422f832a3f940518fd3004600a40878317045e125c24d80db1fd236ec08280ff1fae3f7c78a829b82d60aea117c0a3032a043c18b82fd01463f4c0f280891fca004414e8229a5963c52087c7d7021e1724328812283fb0a747ed41e783ce3f4a0fac0050739079e2a6855c8353100424041a5a31e0cd20b2c2991fb504666e692a88147028c0b28ff1062e3f6c1898fdd061a3f7c2aa83191fc2036408c8fd50ade3f920b2c1a50e1a028c0b28fdf06123f6c18381a8834b04647ea80a302ca3f7c1858fe1060e3f741d783091fb608bc06c801100623ae415c85e30acd05967f281e71fb6059478a806102323f5405183151fc20c3c7ee8555034a03340448011021212a415b87350e5206cc0fa83e507ce1e6c7eb41f58aaa0a6c7f7416582323f5405181e71fb60c547f0830f1fba0ebc7f0800f1fae0f9c2aa8165052e3f620f3c22900ca15540d280a302323f540448011056e1ca48dd81e71fc207d478a800f1fae1bdc30b8fee83eb069403281191faa022400892691fca056c3ca41e7862206a67ee822f2479069605180cd02323f540088023005202dc0f481dd03ce3fb47eb8fe10f0a003c18a8ff11e2a3f6c7f2811b82b606aa074c7db03563c52051c0a300623f942b380290046028c06d80dd02363f6c08c8fd50022128407481dd1fae003c6dd87db0db23c52074c7591045028e7f281a91fd2046c7ed80e90a0a3f7424b806502323f540448011021207d47f884b7096a3fb47f381e90a7e101c23786df0df6028c0d2854b08f907d6117849702323f54008923d0e2a1ed474281e905e23fb420384b31fcd06a607485051fba125c08d8fdb02323f5400884af1fda07a43da40e983523f8408d81191faa03ac17e8fe91fe212bc2568fe51fda3f9c29f81f51e2a03a40738fdf1fae3fac27f844b200635dc684815509960fd20facfd501d63fa42568fe7095e3fb429f8ff1001e074c2e6800f1fae03b47ef80eb1fd22aac0fe81f50542365c5108fd909960622178c4970fb610c20d4c1191faa042401782f10906)))) (q (q (ReplayFast.packedGroup 6 0x3f840f5800f1e2a018400180dd001a1acc35e80751fc6025401b803d01473f6411a80030196003c78a800b20223f9c7f2871f1fdd025600480071fa63f840f5800f1e2a018400180dd001a1acc35e800b23be0df47eb80e91b7501d60078f15007e000c06e800f1e2a002c06080711b76028a006c0031fc202547eb8dbb001e3c54006800101ba3fbc22f80750d7a47541034095801e3c540448fd50002001c7e9800b02d6054c16a40099fc202547ed80bb01863f8c005808b1fba08f40468fe70006032c37e8fd90012001c7e981eb01ba003c78a8dcd018d03a60078f15000603742af8074818f052c58b92a4818702ec0048001000e3f4c0f5800301ba003c78a80c31fbe04140808fe91fae114c0b5824500e5030e05d80891faa022c7ee8009000e3f4c001800f1e2a002c0618dbb1fae0f9c0a98b2e8187000c06e80c30d8a1ca47f7861b018e0caa061c00f01823c5205dc0071fa607ac00180dd001e3c5403086b324d21af437f9219018602ec0608fe28187001c7e981eb0006003c78a800b1fd236ec0828fd71fbe1d0c1f38fd502a60f6205dc0071fa607ac0078f150006037406580c9001637fc1bc8385016e3f6401e855f0ddd02de11a881e812b001c7e98fe103d6000c06e800f1e2a3a54023c1e7000f3f9402391d50006001c0828fe9012a13f40078f15088e126c21a40478d7a000c00381011fae04147f480dd001e3c54009cfeb08ba20d2003cfe51fbe030c7ed82f5012a13f400386bd23aa47a43ac923b002610ca003c00f1e2a000c06e800b000e0acc0b1874d2551001e0078f151fbe030c7ed809509fa000c06e80cb0192002c6ff866b000e3fb42858feb089602dc03a92a91fb200fc0238239103e3f8a003c2f5001e3c5400184a701d2078c7eb8dbb0fb602ec0fa80070f7e1c52074c00301ba043a061c00b05a23f940b1800301ba003c78a80c30d7a056c95440c3812a13f4001800f0016475436b874d020e12e47f386f10e410256005816102ba02540b1800301ba003c78a80c31fd236ec0828fd71fbe0e0c1bf8fdb1fc20bd40f087a681873fac005816102ba025400180dd001e3c5422e80c31fbe04047eb829906fe3f6c7f0830103c206a2061c00f0976002c0ae8003063a061c083400380063f92060c03f08a615fa04ec1df1fad011e005816306f60aca001c00b008e030c00180c109fa057404a8160808f02747ed804705ea003c78a855502b61b62060c00300d603a425080c11fcd03a6023809d1fb60bd42aa810e818303a47f4800f1e2a486c0ad8047013a3f6c17a800f1e2a15540d58ff106263f7419a871523d23a1435e8433000e0e72001c0e91fd2011c04e8fdb05ea003c78a85551fa603ac07d8ff11fde12c4010844d0182129c7f680110b121fc40018fe10f0a1f4c2ba4003838a1c448f4914b0d7a38f4001839c81f7003c78a8047013a3f6c17a8555023503ae023809d1fb60bd42aa80eb1fe212a4481848081d73f4c0748fe9008e02747ed82f5001e3c542aa8fef089a240c37c871f0e323f9c7f6801101d63f7419a91e90d7a0462075c205004e4522074c047013a3f6c17a800f1e2a1554223849b0db10276023831d001e3c5404e83171fe203a47f487651fc903a604e830f1fba0c5c7f880470aaa003c78a8fef0c2e0a547ec82b5017e178c3928fe70d5609c445d8fe2813b01b40748fe924363f9c7f280e91fd201b404e8fed095e180406d409d81d23fa40368fef008e15540078f150042036c2588ff105f2027438f40e980da3fbc01080db1fde3f9424b800f1e2a117c023861b0aaa0f447f884b7096a3fb47f3930f0eba496c74287290ee21b1c2648709255215e47eb8163044a0f941e483311fba031e16283ce817f0bcc2ee409d813a07b47e94047808e3f7a05dc4470afd011e0238fee81470df47eb4047801e3c540518fe5089a01b47ed806b008e0a7c7ec827b007a1d52051c16501763fc4010800f1e2a0c0c05180db017e3f9425480c081470c0c0078f1501b2125c0518fe50183113436c40a3801e3c54051875d23763a7205dc021001e3c54031830d1fd2036c0758497096a3f947f3930f0eba46ec4a1803d1fb20a4c7ed800f030a3c5205cc2f924d1003e3f580b91fd203fc7f78021001e3f5c03480bb1fe212c406d831706260c647ed8fdd1fc20cd47478725040220b205dcfe501723fa47f7861705463f6407d823708c60a740c440b983fa3fbc05c8fe505ea126c22284c90ee2496c747878a8173003c7eb85851fd502de01e80dd00e901de00584fd0a063f4c1c48160808f3f947e987f11b9a3f4c01085551fbe03ac7f4806f017e3f9422680bb016e02e40238fed0f3e01b47ed8779105210c2023cdcd1fa63f9422680bb08aa11343ad8e8522961b1c023800300ed02fe78a85551fbe02ec005830d06120c1c7f88fdb1fba0cd438a8e851fca11343f982c709fa058c0ae8dcc814703740758fe9004215547ef84e11fe2036c7f284ad0146101c7f340a3889a3232031c10509c100467eb8f1502d602ec06180c5002201b48958fda805f3a547ed40118c020044186879e80233f5c78a8fdf0dca3f6c0178f1500220a6a017cfd71e2a1b947ed80110d763f5c78a816b0292125c89489eb1fd6064c17485c71fca204c250850313de3f9c207851280230c5c3728fda8017) (ReplayFast.packedGroup 6 0xc4e2a3854b10a10c46295851f142d0c3e26b86328617323c66d8e7d1b950c2627e8f051a2a14744fd43078d0a41da0a9c1531bad095e32a84ed09de095c00843039e0a286468085271b090c0627f850120c10bee259848685e71a1c34483da85ab092466c42d18a862ac214dc4f509f611ac149c4ef028d07ee3438689068207ec31742678a8a2e92129c663006107ee1e186870d1209941498926820300dc1298266806f094c1dd83c31d820bec14d83551c9e040401b82d122f500de72782fb053600dc0808549035a1cb459a87810e5e1d2c89082c504a6176c16a852b0ce20c0412286f5047a0f345a9869103c607ec0ce877f05e612ac49c91a28603308c1cc8a3085ab393c17d829b020245fc168c545008d040617d8e4f053600dc12983c302020b546f88aba82030bec727829b035a1a943de803704a60f0c08085410ed900de1e1803702231524168403785f60a6c1aa8e4f04a60f0c088917b006e011a088c11105fb2adc2a28d96822300840888a870a8a3412088c4eb0cce08b43d78b37083a109461b8513022200d217dc25307860efc52842f1879a0aea16ac5d9156a002c55b42d18a82151c54842b78a8e2a5a14dc3c304a61e1a149ce3b17be25f40a84253856e0efc12983c304ee0a6c14982d50a9e0b44727824505d329942a28c1685ab1a1c2c981f11c9e1bd4168cb4d0a8a291a166c66b1ba90b2e799816f204d0b1e0b68f2c85830ebc82d42bb87d62b0c38b42b98cd607fc59b814702223752129c3c30cd60efc2758252856f0eec1e182b5856a29e42a18a74856b15142a58caa856311a4451429b9786151452c429398321514533427b84aa098c01a410d821a087c2c942799cfa2ce411e426784ce0f0c55c427596fa2eda133c68704e9055e0ab917284a70b64289424b80763952122c91f1cf906d60da910a847b0f3447742358ca619243278655048637240b885ca845f196c606422b8cba196c6bf413d826204f401a411b8406046a114c65f1d5d08761de8ef884171a7c39b4207868a09e2102c667200908060b486e883cb19bc0f241ff89d60b020fec6430c96173c02f41f582061b6c1908021239e493476b41ed8d0638d20f5c2671e15079e0b4913083cb196c30440f581ea20420f0c05922e1063e0c7804c83a7016401a8273084216d20e2c4cd0bda180c75041af8d2e163a0d5c141026a11620d4d07b211605dc7b341a5827e2cda08dd10b1586046a0ccc5f50b0d06262f79134830f0f0c3f74185827a109427c41838cbe0f345a98e590d250596587879309ed058620e84f482bb12dc306415b824a3fe20abcac32215054e6e985f71b9d05460b882e4829b17dc3d18e2a82971c0431b4123811647e204bc09705963fd2090c51302224232018c4eb166e13d402d842b006210342048513030648c4159824b009e38c208fc6b70e65047612787890e5e18f42d94119879a45cc3e287bd0afa046208dc52922e50466356910a821f093c083ce1922e50406292917281f70f341ac40f986e6074a075c33b0d3a0012074c5d70baa34ba063c319018e460c1de8bb481bb27c42a189ec818f027c1ef40c582e61dea061c3550b6d030634f86970755025e04b82cb209e0b3482b40bf819a087a057c0f5015d02ee2fb8fc68173075c02981d4816f15b428740a98bce1cf41d840a397822f52001c0030c0e028c2ec8dc28147181c6e9409d8bde1eb204ac5ef04c638fa03bc69d0bde0d1431b4075877e109a038c5bf0b86194c344837680c30f0c0ea40478cb636c460c828b12b619746bf89570cb213ac1608dd502b206da01fcaa70a9634fa01ec4bb0b21007e018801f028d00de2a28850805f17c42e040139ffa35ca008c3c115ad003e3239188801b03e4054400b8be2099474d4009893a07bc359400781da02e2002c3bd07fd000e68c8de70aca34aa000c0091fb60a640048fdb000e3f4c0078f15000a3f5c0b58001018a000c06e81071fca3fbc1298fe7115a1c82004c0071fa6003c78a80051fae05ac00180dd00123f6495286bd23d209ea004c00105ea0a7c7ef40058002000c0808fdf05ee3f8417a8fdb018a003c78a8fe5000a1af441b80771fd5001600181011fbe3f9400082f51fb62054418400180023f940038fd30006003c24d84a9094e3fa46dd8ff100223fb2000c047000e3f4c002809d000a004c36287290d7a475400480011fb6055c0068fdf000636ec017838707163f940058fd9029a000c06e80bf0c26186443f8ff08017000c6dd80071fa6032c064800b1bfe02dc7f186c11fd500be0018005000e3f4c0f28fd5001200047ed8157001a3f7c06e80cd001e3c54005802f1fba0d7c418402f835e0854625400580023f6c0ab800d1fbe000c06e800f1e2a01848ef8037007e00f40518fe28003001c0078f151b9a00240038fd3000603740078f15005e0f9400086c307e615647eb81df07b215241054001800603740078f1500e2004c0008004805f002417180028027000c0038fd303be3f5c6dd80dd001e3c542af92a8800b000c06e800f1e2a018493491df1d1e0012006c0071fa6000c0808fd703be04147f480dd001e3c5403086b30d7a004a004c0071fa6000c06e800f1e2a3f840f580091fbe04047eb816b005e0e04004c00301ba001c7e98fe103d6003400484811fb5002600480071fa6)) (q (ReplayFast.packedGroup 6 0x109458a449f851619a401085cb07731944185c1ab09ed05761dc830b02ba126e1458205093307fc21587ae877319bc1dc8da082bb0c2c03ec66b00420a2c80a8e8d1c0630dc4028ded006a057403e830d08ce01741534137826e00d2244caa90a862a5222cccd918922d4a1dcc54322b90c2e1858dc31b12371c1c98cd7073228cc29184590c550c2e1c983b91b160e6451a911f0f6236948908dcb0ab60c2a1dcc39307320ee41458669093232fc66e8523223e1ec42448cc689330e641dc8487051612642918d750a8634d224cc66922e611643d88c7518fa122628b8e6e890f36a4241c5431ac111661e6845889030a347ac447583c213e2237c1490d9d11ae2a38d3488b345cc3de86ad1f5e0fa630b83e8885f17d47d7403d8a9e00f2213c85b0a21101e1e38004813b035c22c80d7013a109a085c2490021027604e80d7084e035c237845881af035c08543778d36164a06bc43108d602761de80d710aa1a7410c81d10416165c26b8407085e04d4026834b000a0cec1bb8bcb203a0c5404e82a706e6074c28484f488df11bc06b446b88d6035c5f98bbd17a211bc5f4811b147e271c8b68be488df1a6c0e882bb88020eaa06bc0d71a1a424406bc10b01ae11d415d8beb17e62fbc23783c7168e3b9c568833d000a10c2237cbf3224e17dc5f642bb88ea11ac5f58bbd08de1ecc39c8bf317de2d1c15d8ee71be223bc0f88ad1024a065403044758802042a002c69f0432001206bc0d717d503a668e80e91a5911be38b8bf285772fcc5f882bb17a111ae5e88f0917e50d3e156859b1c1a11d43cc834f0bd509b6036826c88bf2fc42918be488bb089c27b426d950a150c540425b84b6152c2a48cea84b72a1c2a38a8080d70efc27c806b09de13b4136825b00690cfe199833f01b51166679854b15151156067821e88a713dc27781d9a30e0762217c4f709f613bc2769187085d11368d89187013d111e5bf89af0a462dda21fcd1b13ea148c67c443b99e6150c68644378a86342221acd0b0a8633c2219c52319cd035606a8cec88632fa42a38be286bf0d7c62842d385a606b2203c14309ee069c27d84ed080d10be1be842a80d301a4688442799e6151c68a440f96f2151c5ba440780ba10aa096c12d18b5100e3288e8c88031d5c1ecc14304af095c27b41d19bd645ac09d821309f6165c02b837303a10d261a483d8838307046754017802e12620f0c01703c1095e00b825684f7005c13d413d802e04f20d5c0170355052e00b814a83a7005c0e943fd802e1b9a03ac01700e90fd600b845881d7005c07543e7802e207a031c01700c50f7e00b911687b7005c57643d9802e1bb21e7c0170b6906de00b81b6841f005c10743af802e43421aec01706b90e7600b90d28717005c2134387802e441a1bcc01715b10dde00b89ea8677005c3c24309802e1e7a181c01706750ac600b914484bf005c12f40db802e036a116c017225100d600b8034844f005c88e41c18a863412096cc530baa316206bcbef0baa2fc206ac5431a0d01b62a5854519d101a62a38cee80770c2418140278d363a5a00bc027074e005c1e7803a802f00ec0138017067a0d2c21186db044d009634f8774804717542974017870e070400b812d0076035c06a83d9075e25da00bc03b038204b4013839307b2009c34f806908ce105403682a704921b6c0118017004a108c792822d05c20ac40a38b3709ee0de41c5839c8563009c0368219112e031c2e68f1b0739092e34e8bde845b009c36d8e2f0259089609284e509ed00ee013803b0726219a0e0c39f004d01ae0358376834f050c3b48010812f069c804816f012d068e2dc868a81973a7c271406b8caa13e2021c2610021009e013804301aa01b42e680d70c19010e013803b00d223844b9846708d2105425d897b0846259c0218977073621ea021c06d00d2196c6f285d50492395c0214027870e00ec03483db004e23ac4bd87fb08ce11a41ec8ead0c4e09c41584027870e00ec01383d911d21f7c470806b0a46177c468406b80da17342fa803b1f5e068c4334027870e00ec065806d00d601a41168225004e23a43ef824b11c214a42e68e6d214241247b590990bea086c7d784a70381009e116838701ae01b4034802708d2203c2e693250c4e1f8c158c38701960894116803b0562080c1ef85290a3a3a4a1efc0691cda3dac84c909d211e128437c43db8076122c47083d9126645d21ecc0691dc10f3e0348466870f0e641c343c987860b9a195c32b20c90ebe3068eac873b25cc6f2896687171944323806d0b9d04b6035812d1cc6143a1c3c387071601a4035839c871708b42a08870870f20042a588688563231c1c382b1079222aa158c3af05620e2c46183cf07b2228c03485d508ce108c45943d980d641cc283910487a30cac83143cf875e0e2c461865b0cee1ec4890868f0bea3ab445b43af879222ac1d788070a96229a1e4c06b1d32394c45b43af80d601a41c588c30a461f741cec21312010e2e83588b6856322fc1c388a309a20ac21c3c91b04590ac603482b0870b148c8b94381842a426a1bec05b1f110de632e886c86bf151c6264359884626dc33e43459b920b9a042c43f01090cd687c91050876444a117c65d045d0cc60458087011a402a197c5ef0fcd0cae19585070a024372195d0df0a0643a2190c4d108c9) (q (ReplayFast.packedGroup 6 0x11c43798346802b1a747648f4b00ba167c33485ed0042089415f84eb07be0b7418182670c6e03fc8554007800e121c03f8393000e0e6410d839100de0cbc00a8cd703c23624519852302f1078634d83410bde0f0c31b927121c905e65968bad191605268b987bd0d5a1ecc39c83cd020e42a45a9406f8732001c1c9821b065e005434d80210cd613ac59b87af024a04d401884d10b1e2cec20e854f0ada07c41bc84a5094e07841fe82870c620a9c8c185f500de0e340a48245090e196c743873f0f9605e44ed4245995e150c66340318cd600c210dc00700fe085e55e854b1ab1001e19780150d360e4c03f838507220e5c10b81e5000e07dc268858f1676153c0f882450436364451d8bb301d2325210dc2790436148c5cd8b191b1a093c85c8c768437086c7528cde84f326ec4d38a37049e42e44ee4245872e07944f48cc116e203a462240079206176469288df194233ec4fb8b7b000e315210bc015065e0e141cb83910bb21a6c1c9807f004219ac27581ff166e1ebc0928135085e09140fb84d10b1e2cec20e854f0ada07c410b84a5094e0ebc0f083fd050618c415385f5067601bc1c6814904f2111e6b485431b6109e632d8e8704f21f2c0bcc6d302f1091659b812509d619ac6928b7b0a1a153c1228c54885f32c42a18cc8872f1a6c0e843858bb20cbc1c9807f002a0e641c280bf80422cec22a83fd09a22cec31880bf0c210e16544854b19dd0d3e4cb8a0501362692197c07f065e353c2a18d96865f0e6403f832900fe0cbc2948547140d0cbe197807f0232151c633432f872601fc2a38cb08653151c6b442b78a920ada16fc01b240109e64ee89bb134e28845038a3706aa093c1a740b98172480404f42759db6344a133c69d00420c0c36a80da8453015c0ed42258c061722106cfaf18c60f34762407b80f610942334205844e0f7a0d5c4cd09aa036a0a2c689201904de0a2813682fb04f427b412b841a13da03fc12b00fe126a0bdc237054d055e02e8f2680ff00541458e030356181400a802100fe036a095c66f072604ac0bd8399072205f410281570a3e111a102d04316dd055e0bd812b0722055c70185f51f5e0f345ad85d916bd05ee1b3812b02f60e64201801f89ee13d400f8ecc83f314ac68141f786820cba095c015051606ac1c9812b09a21a6c2bb858e83d70de459d41ab8c0617320becb770bb22e620abcb810bb22eba095c12b03560e640ab839116da2da44d9817c835704ac0d581eb07222e5a0f5c12b02ae0e640d581eb072229420f5c3911366081424f41ab8256055c1cc81ab03d60e442a48a4c83d70e444d98228835707ac0abc12b02ae0e445d5415782560e44787412b8732055c0d58f05025607dc0be8cbf0bb232720fbccd30bb2327a0d5c157073206ac0fb89e3197a14a42a48a77093e17d465d821a83ef06ac0ab839903d6279c29183850f6229ec80a828b0cd200842528e6f198907ae28d817c835732e40abc39902ae06ac0f581f71b02176467b41f788d617642a4817b150507ae782817d03d617644f988d911ba001c62841eb9e0a100c27b8125072e32220bed1730f6244840be41ab82ae06ac6df85d91a2d06ae0ab817b035617642a48a8c8357152455f417b8806008427b81ab1d19055e1cc815702f6004c337854103d505ee1cc815702ba19c428d8523145628b42cd84f3093e27642fa8fcd143a09e429d8e2682bb05746c385291435057628d903c82af0e647688157078e05747d74157a2e61eec35c865b0516089413381571546284c09488ed03ee05ec1a9846e82af07e40ab854914d5099e8b987b1224205f470182058bea45cc3d891211f5e3bd41024225844a08a4639849f079a10ba114d1730f62448424f85f51f5e0ca41e68c70844b0a2c33491730f62448480a802102fa127c25285f51cde3ebc102c3cd18f505f6114815d8bea380a095cca70bb2337200ac15d002a03962ea866f22b601f62a18dac802b0054145820500fa126200ac0e502ba00541c88ba2802b05742ea80e520fe363c1cc8a390a46324c00a82de81d3148c88f80158f661ec4397801481cb03a4072815d0baa0e4413340e9872603940ae85d501d215146bd40e982ba1754072839901d2148c095412d8ab639f2074c15d0baa03941cc80e90a8a3332074c0e502ba175483f85d905be1eec3de86b90d5a04ac09481f701d104ae2a28a2481d3371466f83eb02fa094412782f71bb503961c9815d0baa03a4552839107322e74095849f0bea17546bd8a1720fe17546c98cc318f203941aa873f0ffe1a440b985ad0f9214f4122412b8baa0e445ce907f0cee1ecc3d8872f002a31e2074c15d0baa0e64074899b223e1ecc3d8872f02560e4452a412b8baa266c291865d002a29c2074c28b0cd205742ea866f00420e440748275137a4054291911f0f6212945d28e6f177103a60ae85d50bb219bc09580e911ce239465289f9025a001e291800702ad04ae32e85d50256148c24f8a250bea139c1128ef5147908963e489e103e71cbc1aa8cd90b5a1eaa095d01505160084252865d0cd2175416f87b30f621cbc00a8c831cde326a00ad17f044a12a2003c1f305be1ef435687b122421ecc397865d22fe336473e83cd16a612a40958127049a1584348800709d20052254ccd90b5a1cc2253c7492249129632a83870943) (ReplayFast.packedGroup 6 0x9841c64109868a0a9a083c3410bde0bbc1758255216502fe00e82551f8901fe0108107203901c62488c30804f005401380710bda008473a842300fe194478983da80e301c40e48027002a02fc26890930d361dd42008474817f009c0038071002a19bc084810f017e05741d583c10286046a05fd16d017d066e1b98f8a817f001c05f851b0a82300a087c109004e01c4003802101d6099c0cd410980e204240388007017e0e7c2a3841f16922efc0878bf88213001c05f8bdd02322f2205fc0071839009e00a807102121a6c26880bf17be17b401388cb12ba392425b834b043e164205fc071039207ac0388109002a257405f41eb873e005403881090d3613441a586310bea163c2a78e870f921e24735829b082a085c0508a531bbe2b020e4c0071861041e88c81068337001c4e68529183905767249000821301c40e441078d3a08840844071802a12a401081eb095200841ec8015020e0084254800703e601c40cd815d1dba45ac21282578c8e083661b82268337001c00a8021077219c433783ab00423b748b584250c8e2e1c7628c63044e0a142e585f5033639443ff41f3a2da1262038c0151cce041c254800700420ef40758267093226cc08d812518c636640d687330e5a1a8c59a8071055a0edc7808ed513ca14ec607411b89f61f0c22941078952041c0a1802104ad041e00a8e67095207cc768800706060834083842f02322d3a083c00700e2041c127811a841b45cc3d987390f62196c8b584e5170e3664762820d0e620d542f090c486072f142a38bbe84d32c4c2a38b2a83e7001c00a83a5093208bc33b87b31cce2e1c631917f024a13dc27281f31da9099e1de8edd027608441ea41eb89a20ce40f586031d6d08561338603179503ae06680cf042a0f8c0754015802a09a4147c43719dd09a62ed801508f201f210dc007184907062a185471b2d05e62f7834103f6249c132821b05dd04de2a18aaa81af05e41734015802a002c06b4015802a001c337809d06ba04dc1348302826f001c09b866f0382005404e828f06b90de65f1854317cd070600a84e1038104de1cf8136860700841ce8f6084bf033427941c186f2070209bc35d002a001c337809d08622d1c09b89c704322b445f683bd0cde2fcc32d8bbd089a117c18141a782861d4c0d384f709de097a270c66f01ae21141aec01504d9035e00a80070cde035a00ac015001611e42ed85d9000e30a2183ccb50a86333215fc2bf1536150c55742bf8a9615146a34015800e13c42ed84790bb230a400a866f09c213a4147c3ab026f0c1c8b582bf09de0a3a00ac59f004209a400a8e9b08521084344838b06ba04dc142824703361732278c4f109c21a7c23c85db09fa0744226831089fb11e42ed84f10a560e94505854b13350c1e09d830709f513c61cf84f0889b086434f8b3703fe1dd409a844c81ef1f0c06680f709e70f8c00244f18bb611e427084e9077a08640038bb118662b7c5aa8bcd060745fc33b81250f66075439c830289d311e42ed800717fe152c53144e188f2176c00383791841136e2a38bfe899311247d144bb852a173225ccdc90b9911e623c866f108a12a2259ca4b0a86293a254c00714ba001c252c54b0a8a2fd224fc52b0a4a13ca24cc667090f13ac0908b3688f3001c2ec846e88eb001c489446f97f2150c608411b97b6306c61589cb02362f1a235c54b0e150c1e344821320f20c1a217cb6d0a8e2d9a1efc421075d0e3674182a68713015402c81da870b0e1c71884eb03c20f6a1bcc5470a8233a42ed8d4680e3107c2a38543163500561348070800f001c00a82e388460b8a1a6c34d1a6d0b8e01082e2869b150c6bb432f8ab6342200ac0150bb6001c7538cef0bb610da181c195076d0bf621182e389ea09e427684ef052d0056171801500fb01f46b242e39d4e001a15bc69f22650a5e135825900690a3e0108e9b1d9609ac01a428d844e05f2143c04f166642aa13cd1790b7d01c601085bf00e216842d181368497033406c84de838b041c631404d8962161a00ac0070bda005402687e709a2009c010869b1bb2071434d82458496232a0e2c34d038a036a026c0150d36001c2f6804d1cee001c2f6801500fe0134337884509ae462c1a081fb111d013600380150d3617b4026862d048a092e25b858e848b1a6c2f6862d119617b403f80211d96089c1c982bf0c06092a03fc01b0852091403f404d800e00543378845099e17b41c882bf0726136c0108ecb044e092c02684f6814315142a58d42809b1a6c2678e7b004204f40268279223218bc1e280a116c509e689283c516c5092e010859f094e0f7a122c2bf004216ec328864b0c8a11d200ac015000e108c122421b92fa086a122cf3d044b0a8c233421b92ea03dc85342058cd2181414785ca83c319ac3fe4015802a001c337884503930adc17e41799d220baa084c30307fd01fe01085c30b7a10a41ed406f8696092a00ac66f000e21142f680210cd23b247a5859f00ba00540378f05057e173c146829708f20812037c05d0b3e19a401082bf0b9e0e1c1468035044e04f48ca81c8802b001c00a8ec91e9601742cf86690bda00841128399057e13ac99283df0cfe0b7417190bf0106028200acec91e9601742cf86690bda008400a82bf0b9e0a3414b8205006a15c47728c2705ba11cc084847b0712))))) (q (q (q (ReplayFast.packedGroup 6 0x7e60fc8a1a84af194412b84f888bf38441168024886710cc28d85251a0510ce2198d1683b3006c0a081d885bf02e48c382df108102e610c83bd0171116e89d804e888b13ac0f0814688870e4c09b44338a3e361a148c3f90d15097e148852b086504de10a802704be19bc11a8445026d097e12f8234868b2d242a38b4e856f3f44775425f842a009c1058025095e0adc34082190d3e0ef42218279068a097c26e4455960614ac4d44453867a02ca227cc830a8631aa221c21508860ef4013402f805e095c73f444d8ed62e0215bc219056e192c89d85c1009e07b43d287c2888b258442244438bda2d8c325891681fb03f4177421d970212fc5c94137867a002c2f88e2f2276017c10e40a18142152c09b443f893e096a188c31119fe148c4fc44378cd6195c289837f009d09fe1df827f019a0b0a217ccab1dea32a2205c40b07b500b6015802d0b51109e2f687e6815f02bc370859687b708e43e0439d882e0bca19ac46508ce12b419a4279884609e2168c39d0a960b421d1c749009d0c163378305087d0e461e686b485d30e4420083a307b60ba2099cc2302662f620d3ce49034d05ae0b59066867f0cfc153441f9abe369a1f7c285054d0f6e1cf802687b3191c2d243d580a2020a1e0cbbf079a2f4a19ac0ff09bd028e0518c0c810b021422d83c121ee110c8794085866a021487a844521e10f06227843d22010efe3a282e6874329cc637809b15e50b2686190cf0592404a1ceca9d0a8a3522150c05f01660a840e6438d8a4614a4699438b8aa234f21a3c1dd03be0d0c8d48346868b165c2c981050c5212bc26e410fa082043c7e543398a7e3f0a01cc039214100ee1a2803a862f0ce418b43459e0a0d12197cd25065e33ea1c0d0a11f9605ac83943398bfe0ce21aec4af0b250d161a285270a3228621a2ca2f0a42361219ccd211a59036606c83e2862f162c694431387b60e1c718430f8f8646c48258590838307046a185411a9d02860508a9681030c4c04085490a8a34fa182c52b0a3e2852176c2ed0a961b2a176ca410a8a2c1a171c2ed0a960b8a176cc610a8a29a214dc65d008e1514182429382760a6a0f9c65d1ffa011a0dfc4c70d5e11f20dac23d036a06b2013c02717fa150c60a419384920b3a013c02703e608d410a916d0325009e0f983a108de00540138b370f5e049420a8292804f08d40f98015004e06fc3d987891c56105427d813b0429009e013821485d7092441041bf8cea19740df8b4a8127024c04782ec837317bc049808f03720baa179ca7d0bca279417f871a82f3002c0bc4145828a12ca171c54314d905162a58144804f04ec013829a857f17dc49b42bb8b36109c2d841938326074634381d08537084c1e181db014e38b48b541939bfa084c8b5813b03b6075427d8c7f0852064c1138e3b10390a4e6f1879d0cb62d62148c9ff0a3e27b2133c9b50a8626c2131c9d50a86275a130c12522f5095e0a0813507b507ce0f98214846b3c0477442218bee377468f8efb1162187210ec0b3009d085e91c8e2a842b129452e41f38cde0aea0f5c42308ce0a8c13c41c98392152c2a28d3083930c1455041bf980e14bc56a41ab837e0fba040c0811521069e34d830e832f0eec1c041718eae069a0b3c1030f51058634186810235057625f911a828b15145c241158a56045208dc2ef05da0ccc16141158a3e278a089c4550aed043e0b39072821304245568543153104262a2854b1a8903a606683e30439027e10c91530226027a030c13b00c102fe60e854717f5005605f8015000e175423740d79b3a3532013c21301d100560138007002a035a03fc6850d0e0b9a00ac07f095245b400a807f000e12a4109813b01d305943db40d789b6308203fc07f004e001c5d88401017e274406b8b55185207cc60580e91799041e235848881af001c61740bf85c60052040c541152501fe01382be80f7008412b4043844e058201bc4f5052613ea013c0150042009c01b83bf0086050c0358425083a09841c54043800e009c021810f006f00540138043004219bc00385ef068200dc03b88570c620574131825502a2392405f4037802a009c0fb80430bde13542668037203a1a74938807b22664464027407b874a0eec03f4037804e0d0402185ef002a001c3378021006e0f0c04a81ab02b900de00a80270682010c2f780070cde00840bc807b0102098c12a822701ae1a0c01b81c909ee4594336811481af009c3378007002a17bc021834100f6020412a84d5017f05c406b408182ba0204242831705ca0a4400e87d880f7009c00a804309aa0d042f780070cde00840a2815d017e098c0f54043804e0d042f7807b10ae18c4083811b04c215cc08482350086065a08dc027002a01ec42b83410bde01dc003866f0042046c131825503d7089c0b083aa82a305441d741c9844e05840a38035083a005a0b0c16109ed01ee01385ef002a13540e48215002a009c33783410bde001c010807b0786025408d81ab84aa089c27b813504f6054620e83ce80f7001c013801509aa19bc010807b1d2205441798605035505860b0813c82a313541a085ef020e12e406b407b868217bc08d808105e60a140a8918b00f60eaa0e4c5ef0ae637242e692f30c4a348a0aec081090a0b9a04ac3c3014e0252087c3410bde0efc087857282370d14040410f890a) (ReplayFast.packedGroup 6 0x1640a340ad8d36163c26880ad01320dc41fc81fb070502b62f6814b056a026434d867d016a1d8424584cf034e09dc26885890c8624b40e5862f015a0cc4332823322320a8c1d4810d02be071c4b8807104c20adc1be8206829717b434d8ea311c6052c72241a78d36191433e40998bda1a6c5eb8099005e084c16840998bda069c1fd82e90682245c325809909a216341c1c845078902667a585ed0d360fdc72280990295069e0d385ed0d360fcc1fc845b10d5087e2f6869b099e0c520d3cf4b084e17b442281a7043d0df61be8461089643821bec4c91f550d8e1b1901b08963caa1b1c44908c23c8a1b0c2af02590d6615e8eff10490d465c68347802a378a14bc421052d0d162fb882e865f0f944dd8b8d002a1c5c3d98789135a009c19789b91c26092414d812c865f26ec2c385f504ae26aa0d8c1b10f6505ae7d5816b212d095e1e682568657162487d43198a12117208bc147022e13d2054c2ad0bee0ec405486a90c721f34621431784aa3b1a0a1c34707a5002600484c480d7050c0354315a14a1a2a122c24510890c0e6d785431acd0c0632f85f71de1098613083d085d70ba45c640db895e036a172c5ef0791031e19d808f018d0b8603184b70b29090612081ac85bf0994017420799f60b941758d03040e33fc67c8301058a0b842fa88d3119e340432d85d51de6449c522867505ee07bc3dc86b70c3a0c0c405420786020bac6818cf905c217d467e82e51a02196c00a82df224e19d412487b30f2e3f1c1548207193a0c0e1e68c4e85cb19841728ce686032f9457e82e916ee0bac67c8d0305e60e6c68042f3800e3892175cea717c90b962a384e319ed0b8e124802e85c30b8c68082e505be0b8467c42df99fa166c16f8d0285cb0b8c680801519fa09240178cf91a06196c6f18d01005e33e413f828b0cd2172c328923885c70e6c5f242e18b0e2f9216fc01511e90b2e00a8f9e858f2e0466c8c5c857f1c5c692426f84de097401a42b7a16e3e9c86e90e921d61c6486642b59cf609c420842af802a0a6a0cdc4f7033613ea14dc27f05163d6417486510b320ee427a841509ee04942d886a10f721e3c35286750c760dac3e7427f80ee009a0b7c16d02de3dba13cc3dd009d09ce333812083cf3a24228827303ce05cc7a0427388a20b1c798426186020caa0bac581142505a681a82cb02ea05a47a44257800e449a122c42304ae16ea09ec4f5084204f2116c6510ebe089a114c27b05c9088638180da841309cc7928eba80c30744030412b8caa0d841b1812b09ee05440a341e582820df427c41e18256054202acb03049e2e02006c0550019076e12183be83b307446fe41bf814e0762030cedd027645b4212806083631cbc39c80b282f710140df407785d2005403b40eb8d3a062206fc41b0bc902d6321868a816706b40ad88ee80ef01dc60085470166308c03bc0eb00ee14a41d28547139101de1f280df058a01dc0bd80b501d6151c5fe40b58cb61b2405a417b87ca037c16287170f721adc07580770f6244842a38847109608845c6407780ee2ffc2a380eb81662fdc03b80b302f603ac60f417b9b36354a075c7170f721adc3d987970cb6123205ac7170f6244843dc86b70f661e5c32d8f9f1ffe29f405d824d044202d40d840df81662e1c29782b6816701dc0a4869f0432384406f833d074a001407585930412009405984cb045a0c5471b857705c205ec3d740eb81be0cf403b814901d6001207bc48f055e0752075c0d907c6033426e802481bf052410c869f00ee16ac2f991330c9a13d407b81ec80ef052434e83a501d6062403b80df039903ae07581db16b103ae075865b068a389418186c915b903ae0a483a506961a7410c8005167603ac0c480950f4a020c0e640eb8292384407582de83b714bc571414985d200540ae8015029204b412481db0f661e247098b8c83b71c5c5c941b586aa2f320a4c54b002a05240aec2eb0259052652b865b025a092400a912f0b362982096c115005e041a08dc1010789014e029811a822b0ba4064c0c9025a2a7c2a28d4a819304b408a800701921c5c3de86ad0f661ce439787b10cb605242a282b5028a06d463041499532292c534859b0a6904b6174812c826f0d5c179412d828a0454003854305c604b408480471bc504b620a83550f5e0a6c13084fa822b032401340f985d22942064c393042902861748144801f003c1ac407d86320ffa017c1371d4e00ba030c21303b500be0e08279026e02840ae844300c217c41e18093005e0324223807d002a079433a87b122421ee435b844304523bec2fb832f126e10bc0968d368193108421484eb0cd6448c0f080f880c302840ae806108860ba400a80c903ca19d43dc86b7022a01f422381e50cea1ee435b8229085a052415f832e837f14dc0df42299ac6150c6d54115822a0c444cf827f062e187a064c1370142057403084430cd61ebc59b81ff1dca04d407c80c901a2020c1a88dd507060a9a07cc42107460c4a030c21322da04ec8b584ef09f610a407c830f230e01820edc30f03b504e609c822882bb028433785ed108a134434d82450c59045629581150a3e05721aec35d0b2d09fe23a8ca080a7014c13f42759b0609d2096cc67025a350a23ac51f198105265868c6717160524658415d942e268c0ae89fe83f307e4291851f13f9)) (q (ReplayFast.packedGroup 6 0xac00c8101003a08fc342835d067d014e8b6802909d6144c021c12d0cc60b42016d16d005204b420e8423000613ac59b817d034a04c4700836510ee017401640298006006401484eb030a014c11c804280a745b40298155026246543eb405380060064014841d04f500a620e842309d600ac0148e0110ee014c02e8819004d014e275805280bb198c4bc405387b60ba41b2401980061ebc772804f07ba0e9400187af1dca013c1ee80d909d613dc139911908a5000e275809300a60db400187af00ba107403f84f708da013c05882e904aa11140e3801900420a8203fc003015e024c02987af083a017433584eb0472102c43b815907ce08ec068807f22de006405a407f80a60db43d7805d05d2111459b4003872601fc0298093073602bc33584eb0f5e102c340867f011e0a7c00186370c5e09c486b408f8546073203fc0930935014e1cc8093015e19ac27580fd00a600b6015808f005a058432b405380a602b43d7841d09d6128459b8135006a0a0c2758e1d0cd613ac289805300fe0ccc18482a508d101fe2758053072602b459b87af083a03f42508135006a19ac78c83a304860dfc11482e500fe029402f831b0442070207ec053015a1ebc20e84eb09422cdc09a80fd046600d207ec0ad22de024c08080d101a606e405ac60d1c0502c63258e8c80a72cdc1668093015e19ac27581590f5e016c7db80b10812448a00ec01d00a502c6918804e812707fc05780b11c62168408085f104ca024c1c240b1815e13ac27a8ee509d6192c21b401d803a076a057c66b09d60dec289404b809603f404140ad85d20ae201cc38102de00e2036c0070cf100e67aa8177209900de013869f0076005403680ad005e02c41cf803904d60a8c1fc8037039a068a01cc0b10d3e09ac0578039006d02c610c8e11077a0e2412c81c8815b009c05680252662082a056c2e900da057c13f803b002a04b405882a3015a407c087834e815b1d8c05a406d874a009a01cc039203d00f60568678807700ec13f8399007600f42a1806d002a042c2918d39023610541a3865b1a79046e27d8c35024a2e0c62f8df11a79042e00a8a0913fe197433a8de30f66105439784fb186a049408d81ad04c500ee01e854300da00ec085825f1dba084c6f581d103b245ac09d8139044e0c64017825d00ad042e01e854300da0054085802f02e23bb45b98249024a047c1b786a50f7a1c5c33a865d1a79047e1368b82821700f42a1803b00da005469a8d5b0a4619745028675072e1ec46ae91210602358201ec03b00da005402386750f62448401e802704fe38441d281f302160bf4158410b8416153c1d2811f1df607e201ec03d00da005402386750f661e243d8839903e60aec1a38e1306a6042c33a87b30f12384c02484150f620aec2cd8797058e148c5ca8d31123214bc13742c78f12384c02484150b361e5c16382670fd22804137c63f06ae124c1ce41f39af2148c511403d807601b400a81f31dba084c6f581d922d613b4277803d005e09bc02b403d807601b400a81f3072e084c02386750f6244843dc86b71b4636946d485f71df600f430e41f383e60ac66ba8523143d07ce02386750f661cbc0178171049207cc5b9812506de2e54136c52304cd07ce01788d504b209ac0e4c3df079d01b603680150392197433a81098f661e24158810880db072428f81f30a8a152c036846b11ee0bf20f9c1f3101a2a1417e8aa883e7150c136810710120bf208fc31101320c1201dc0810076047c0f98efd0a4635cc2a1838c83e73bb476e8d9903e610541a38d4c84eb06b4631411f8a8e150428d8d3080770204337803b04ea10cc09d84fb065e149408f432f8cb610541a380151a9a00bc0b8832b84922e1c18ad0b518c5086e1748b8681cb0c0c072821a861f175418142d999b2318a164cb8d002a384a035c75700d50b1e70982e9049e099a160c2e907550ade04c8c62856b001c33a42b18336384a004c0150e2e17dc16587b90a92449c52282f70a961adc004861c816b0dd405a41338d2e04ca0dfc3c3037d0a5e2ea861c848b040c19542338b4e120202bc057061d047e28d820681e30de41cd843b000e03c421a836705be0e4c1198587005e17d4124811f03f642d43dc86b70489047e6538b03058e047c30f4233800e03c421a82bf0f661ee439786b7046609160038c3d15ce187c2fa858718a908ce1718cd8843f0b8c85a40f18736211404c825a801303c424e800883f7001c38b41cb8bda09120e3c4eb03c106a6275802f166e13d4098829682671a64099419b849204b20bcc3bd0335046e33789c1137e046c4d6814b872601da08dc32f137d045e2118b7300b3016408b4099823602641bb411b8236026459d411b823617b434d8b0b0395046e2f682e90d3609dc2b68845043e2f7c31784d702960cec18a81790726046a0bcc277108a0b442f6869b043e18bc5ef84d702960cec2fa8277108a05e43708ecb06b20ba42a78099005e0054013826b074a020c8ca8a4503f60b640e384550592274c0d4816f0581052e13b814a843f09dc422856d1c0a0ff20fdd01f21960e820e5d04b26620ac20e3c3a118ba0d8c80f41a78e2e02b63d9872f06de051204cc0990bda1a6c0568589053e18da0a5c8451c0902b62f68e45056a02b42f6869b0b1a087c0fa8b330c5d043601382d0816b) (q (ReplayFast.packedGroup 6 0x1ec489087b90d6e1ecc3cb87390e5e1e2403480151042094402a80d900ba00741e18293040e03740368393086a037c65180b318ad037e71585f71e6e0c0406f405d8876002406a80550cb609fc00a852f00b21ecc3c487b1160238ac2cd84150c7e017206cc01502b9015606a80151042092409680d504fe01643d98789002a34a471584150b360ba441080550e5e1ec400e8eef040e19743988c5c801310ec03480f1013210d41748843171a03645248009170103661748b8d013210d400a80d90d3e0ef410c844c81b30ba416f8ac9171a026421a8b6506460b2c5c0406980d2035421d837900b21ecc39780d9005e0b541af40d985d2103a034c43b002a096c14d806881670bc40f883cd0165034688691150a7e422a03ec30d00f9030602c87b30e5e066c66c40b784c20d32007c00f0bda1a5414f8bd6801f17b434a862f0132122c724800f217d02d616c8b86816302645c3405981621ebc20a8b37024a000c00382b50c7618e438b80b500b22cc42d8878f0d4a0ba4001836b159d01660038717016a0164174907d0a5e120a05ac0070e2e37d402c80b50a8633d205ac0070cf21c5c29585450a862a7c8b68a0e8163001c01d867880bb2b9c1748c5b01aa31741798b5a8013017400440af80ba4742056c05d234502ae02e832c813b01748d2406d80da0d841748b7b013a01b434d824f025a2bfc2f7818906823a040278393055502760038821000e0ba45c081fb013a1eca036c00705d20924036809d0f660afa036c24902c6001c174809d0f6601b401d829b057102763c4872f0592384c66c8c56811f08b409e84f680c7018c2e6408d974a2c8c2978da48117005433a87b30e5e3364043ca6d0a963182041c5d502b901fe554854b1a8101d65c2854b149d00667688019010636f202cc019073636f200cc059002a01d468780191b52011c33a87b30e5e00bc4948b728033006459380150a5d006600a807f00ea343c4108019045619d43d987970f121ec412882c512aa352c6db803b0f1a0aec20b849306aa04da03ac0750732306203fc2df1b5101d61748ba900fe36f45148075008e021c55981290113066c6e2408780fe36f41748075008e19dc3d9872f1752021c6d4802f04923364643408780fe36f42ec829b1b6101fe03f8083a0d636c203fced91b3d01d603a8a290a56149c2908dbd1b3e09dc6bf407580ea0ea46de407580ea36a44ad851f035235fa03ac4390b5601d4514852b0a4236f41298d7e80eb0e641d4827f1b7901661748ba8807b020404c82a300b216e403a803c80b30dd402c4075852a01d201ec37505461e84124812505a200540d3803d00fe00e44e9403d802a0ae401d803c80ff0b04060829080eb190c32581cd03fa00542e5815308fd017602e89090a86252202ec05d002a01d453e87990da238ac20a83ad0cf21ebc01d407580ba01d41f2802700fe0224045898303f61ecc39c83b5113101fe02e807507ca009c03f8799075a07ec48a854312b101fe02e807507ca009c481807f015a2b940cc896e80ff017403a83e5004e240c044808b00fe020c4b781fb0f661ce41da88928107017403a83e5004e167c7a5820500ba0054046808b23863acc864407f80ba01d41f28027130e07ec3d9873900fd01d602e8083010e017432d808f00ea017432d88a080eb017432d865d00ea393c49a4087802a19d402e40838106021c3d982e9016224fc2a188fc810f021c15b889c810f0ba43d987390f022e3c04c87b30e721e045c34083815602bc3d980870106017403b896b00ba0b7c04340838776017403b8797011a022c2f4896f01061a7c04e4083810639c2043c817010e0ba405a40878f661b340458087059e092439c878100ba01dc0178892816b017403b87b30d9a021c0458853032600bc02e40af81561ecc057838f01631e5c53e8739016a2e32057c2e90f6602bc0588b8d0f661ce405ac781113102c63cb8ae50332240a057c73905d21f4442940ab80ba218c05587b303f62322056c05d011a022c41981fa81571ce4174883f0f02222a047c2e910bd01fe044808b113a0ed4460405d80fe023c02e409d813a259202ec7d500b902762a3891481070234043808b0ba6027470580831c2902762e986e32396027489682c319c6013a04ec5d3235202340458e431d7a1c1417d8ec2812702ac83a408fa0d6240a041c791230d01fe4a88543121d01d639d878080bb24ec2a188f88087010c75f804300ba0abc194405d80860abc6e0404380860abc0e04053823215ec73e404382920bcc07c402b84ea2e1a014c01d0006043200ec4eb09ee45b40148003058200ac27584f5020200648b6801d03ca00b409a80290006065c0218421013a15a426e84d9056602da021c4eb020200740f28135103200d427a80191c761422015d16d005600a400180eb058100b60c5808301e6075a015d16d000613ac3218120805345b459b800309d6198c090401d966e04d48c340198006006424c802b00060074014802d00ee0b42015c01d000600a4016807700563552016c7af0846000c612402b80522cdc3d7841d0032117c7088025026a0cf413d81c7046e0a041534029803a006400182c0803b09dc0e040198f5e00a420e84eb030a00b40158019027e01d200cd16d010200b4014916d00a6010c59b916d005213ac0c2915f0302) (ReplayFast.packedGroup 6 0xbdc353927124f24ca423b8497096a06ec055861908fd015633f8681058a0ef41f283f3066e0fc414a80f70286029416b8413017a4a0491b8b41018e11ec02a86131d0202ac251847280ab02f41f28773004b125c04e401d84321a7c00e859326620092023c71318c50036092802a8003085402382df004e0e9400482e9001a0054013800100aa2e34133852b0cf21ee435b805d043a18745d985f5097501761748ddd1a3e0c742038b8680ab00240068027002a092402e812500aa08d202ec36f1cbe1a9429587bd0e2e274a02ac3bd04320e2434f915324020b6c074400180020ba4006801504922e3c5d886750f661cbc66c8bcc807b150c00c400d805e011a000c04705be009c02380990cde21141d2843f05d200fc070824900de003404c866f170e21440e28a311aae2cac094809b007a0002023c02700ee11ba01fc541003300fc8238019007e303c8358c12807f0e6c00cc01900aa011c013804700da00fc1798086807f017401f80690132073c0e5406980da01a403a82ad008e001c02a8cc705d237cc5d0407580ba184c03a406d80ba184c041806d00eb01d4631406d810600fc03683c3008e01643d987390e5e001c02a808719b2092401780b3198d021e04182e900ba02c45d0408385d201a402380590f661e24003805d1c5610540418087170a38a40048321170d021e034804700b21ecc3c480071c5610542cd87b10cb618fa041c069008e01643d98789000e38ac20a805d18c238a4004832118c501b6575805515ee011c00382f100b21ef43568b5301da209c3d891211cfa078c02e861304ae0be403485fd015901a6041806d008e01a4175408380ba00fc4a581ca80db01b46d18047007e0abc6d5406d85be011a02ec04700ba0b7c036808305d22e82041c0470032196c02a806d004e01643dc86b70f661e5c00a808305d22e942468b8481070bac036c03f00ba0f0c162804700aa009c02c87b30f2e1ce439787890f62005400c865b00da33344a68db31b4a20842cd8e2b04a210546a38eef0166105c24981370a2101b60368c8100aa011c00c806d188200547cf832718fa0174023801500323e7c32d8055004e01643d8912118861ee435b8f371df607bc24e82c50f661e5c410824d091a02ec479807880db011c00c865b00aa00fc02e83c3004e01643dc86b70f661e5c39c872f002a02cc6638ccb091a32aa02ec04700aa009c036808700ba020c57b8b21003217dc12b8aea8107011c02a8023198e020c6d1405d81120064036804700aa009c02c87b30e5e021c66c8c81002a3e7c0238055004e01643d9872f010e33641b3806d15d60c8c02e408985c6011a043c06d008e01541748b6b171a2b34041c32305960062036c06d05d22e92036c047002a0d9c04682e300aa011c01380590f661cbc036407f8e2e1ef435687b122421ecc39c823d1be60bc473e8b5304ae07a417f80ed0956048a036ccd91905017602a8b6b19b2310202ac05500ba035c036833d00aa017463e82e91742011c00c803f077a08640028015078e06c438b406d80aa017463e82e91742011c00c803f077a2c7403f8d95043201b203fc05500ba3672036c01500da368a02ec14b008d015602e8047002a00fc16f85ab05d200641de8055013208645d28b231b6601d4036c7170f661ce46f8815b076d01760238019002a0ba402e832b005d01760238015003200fc17483bd0d3e08643b58b8d043e320202ac047002a00640178249062a086a023cc17073200640368009190a0c0c6a480551b4e10641748ba706aa011c124805c808f011c0368d4900aa369c00484190fee36e42eb84bf029a36d2036c03f008e00746be865f037e0ba45d38c8506aa355402a8da712a605440958db50b3601b439681ad024a22f427d84e50c8e193432884150e4e09f414185cf01c901b602a8da7008e00fc0df89531aaa05446da859b003a35f432f82e9174e32141aa868d0e62139445e81ad0e661a8415d81f71b7202ec18782a9062d011e60b807f0032355400482e9174e01546d38b25049e32140368415064236e41c9804680db0ba45d3805500da369a03fcd4900aa369c20c82e9174e01b6592824f190a0d5402ec9451b69015602a800b0605015659280551b72321400c8db505d22e9c1aa80a9079a305c1c98cce80ab02646aa4047974e333c1918458807f01b417480c905d2051401f8aa914be3a9c555403f88d600fc096825d0a96011c50088f7011d00fe01f809900ba04b412484a500b21ecc3de872f0d5a0dbc041854b05da06ac655404785d2058c023800900da01fc0968249022e01545548ba10ba2016203fc0a101b201b604382d0808f021c168806d014204a4023852b011101b60438ab1002a2aac0438ab1008e0ba429586770f66293c21c8a5f1d4e2aa408e8a4300fe011c03687f6810f00fc835839b1825020e2a58d4680ff020c55740759906026463e406d8492022a02ec05d074e0b4400c8215000e04b412490b5010d01a659082f31b4501761748074807f044401f4055829201fa024c72d0e5e44843a583e90d210026147800920d610c41cd800988760ba403480150012035413f80590f661e2402a82c917022e341248e2b009201643d987891c5610543d891210f721adc3cb87af040e037c21a806d01ba0e5c09640558876002406a827f00b2)))) (q (q (ReplayFast.packedGroup 6 0x19400f800f08060a2c045400f801e007c00d85cd0c4e055a00dc00f00a2007c01281ff0042050400d828900be191c32885c909620b0410780e2804b02540a08178801f008400782e9003e026c144828b050a089c01286430cce01fc5138209057a017c1a583a502be01b411b809700d1017e8b582c0804b007c04d828b00be0ba4010809d004a10342e44025896209c40de827905ba07d40128a2703d90276007842a8137007c1ec808b803e173425886050c4a188c9449133003e00841dc916b1eb20b0202fc01f0042109403d806502a245ac61b82850466190c2e686250c4644cc160401f80be007c02c405f803e0e6c05f40498ab6006200fc01f084601241cd84d101c90126268804900020c3c006404989a20ba42718659019604941d38c2f18622f745a88071009206b45e4401f80ce0ea403380cb04ee138c33286430d2e1dbc1d382e90042017c04c801f160a14240c381d3139a02641a6808b16a2309456d824f07ba01c4856405f80ce09dc271866522c230c44e6834d011630bc0448c2509862fec513827100be30b42fb910f092a4082014c54b005101ce21c807280a710e4029404f8872013a004c441001102462258008811f115c004408d887a0022045c521001102262eb8008810f007405c40858122036a007c00f0395020e06982e080ff09f402c4079a1d6140c833407788ca021400440758ad20022023c047170d01be00580668003000420f406d80022832035c001172101a60008ae080cf0004181406580020b4202ec00122cd0106000804080b300046aa40578002244202ac00110b9014e000852c809f0004299404b800214c2021c001162100ee0008d3a806f000465b402f800235ba014c0011589009e0008b56804700046b84017800231b200ac001179d0046000889e801b000461c40079ad6000600c80070a8600bc124800d00023a9c02c87b30e5e0ba4025400d8022001e00c800d004e01643d891210f661ce400382e90a8632bc6328b8900ba3582008c02f08460892006c3930002206400682fd0d3e00440038015166e07fc0838093108100560068011006d003640c800105d2008c0178423002a09641358df5045e00ec33987b3002e1cbc0064023800e035a008c00707260b7c008801d1da6001c60d4011800e0b7c0834007807a052c02785d5000e05240848058800f09fc02785d500b21ecc3c480070caa0d4c1ad8011042e2e32008c0590f661cbc4c240078022013c2ea805900860ba42bc87b30f2e1e2401183c3036619bc014803b000e38ac2fb8345085a179424e817a80871ec489087b30f2e008c3378029009e175401d80530bee010c216405380a632ca008c01100460f0c1748006802301643d98789009e1754709824900222e4c02785d500b21ecc3c48e2b082a31bc02c87b30e5e0b4a027c04f0046045402a82af196200940754055809e052c65a404f80aa013c6374055809e005402a80570182052202bc29b1ad1015602782e91725013e1f280150e2e1ec489087b30f1219bc0118029009e014c2cd8e2b1c261054124812d00d6318c32d863f170d014e69c8d5101f631a2027c3e5004e005438b87bd0d5a1ec4890866f004600a4162804f120e34e46348e7d22162d4c12b85630ac203b402a404f802a1c5c3d891210f661ce43978789004638ac7098415049204b4035804f04fa0a6c32684f9024a319c0d68b8a809f31ac02e8b8e800f01643d987390e5e001c6348b8d196602cc6b6404b98ce33645c540438bca14dc00c40238296012c0218023000e14bc02b40238096010c02980231876013c025804300a6008c12781b506d21cb459a9121089e017611e8e7d0a720062027c04f00a7010c02b404f8096010c01183068097012c01e8af48097010c02b827f00b21ef435687b90d6e001c0218053167e012c19383ed01de1882025c04304fe01643d987390f7a1ab40298af306aa019c02581150e5e06b402780070f1201744108251049a20e459f80650f721adc0578069052e12f4589406980862cfc2fc8b3c80cf0f2c1f581dd0765019618f823080bb04942ce8a110b61013e093804f1351014e021827f000e208412680590f6244843dc86b70f661e5c39c872f009604540298af110362bbc32d8f9f20323cdc62180bb064e07bc24e807880a70bc40598e7d03e21a1c8a8404b84fe01643d891210f661cbc003804305d20174134865b18c60f340298c43170e20ac02580b480bb2ca459f805315e1010e08a82af0086019c00c404384fe001c0328043023a0172033c543161901963d9805904fd017617482af20fa01945c5805d167607c45b08b51000e0bc202ec65b001210641a84057822a0ba483e8057171e019402e803d16b9019601e8b6680bb196c02c87b122420f346218b8c80af10045c78b590cb62b1c5a183911689015617c80ac809f45b41098edd00ae37aa025c24d00fd00961de86810cfe015419e82e7004a08441ca89df07fd009602a8681077a0cf417780a7003a0094025805d0cfe1a041f9804f1dca3a0419a405d877a0cf433f83ff07261d04229402580aa1a041de833d05ce372417780a70cfe0b141f2841307ae019417a802502860ffc5a0923711360272012c3e507e603d4027834324f24ca43538af9004901561d282a307ca0154192804f067a11c403382c50826) (q (ReplayFast.packedGroup 5 0x186888816d20dd00060998000801300247d6405f8012028a02ec009078101660d7800080af002403840558012053a028c0090e0d013e0048166809b00244b1404995960002021c4e30001010600490ba807b1dbc000403ba2c2000201bc48b000100d633e800080671a5c00040318cf60002017c665000100b6330800080531a540004027801232b2012c00907b9008e00483e080430024111401f80122f8200ec0cb0001005e1d48000802b01cc2fd804e80230024089400f87360002004c3a70001001e00380091f46023c86e4009811a00247d34007a1b63e8404890d8800b14742a8909e800300140378000800b001400e8019001e150c0218543002e150c000800300b200ec04c802f06460052000c001001e0062000c005003a006401083cd003e00441aa80010006001c2cd85430076197c273892e803f000c00f8018804300f400b401d807a00da00dc65f00921a4a00ac04903050046174806a800700540088003058200160028058802b45b403280118752198c24380038736000c008814100c90046001801108522eea001c4eb09ee000c09a80648007000c008801500360ba40a380590f5e1084010801d0625008633f8683230e024c71a802d08da0a1a00ec05d00ad006e8b68064802b37d4008c2e907362cdc032813500621ebc0a08003082a00440e38283036e019a008c0010042004402080c300a900161d382e9003a0e4c032801b000a0f1c3d28087032a009c3898014803f156c2a1803a803b007414c83fb10321a7c1a480830b9900761d3806680370e9c0328393074a049410c83bd03aa00748a9913f074e01b440e81e6801f150c011400d9f9e0ce47b3400b8016006c0068025003e008400784b106163742007c01b001a009400f80210616002c00d800d004a007c330800f09c600842e485cf005245d41d7841d09b100a6019823f264a1c8c8a34025803e002c33080210419006e005801f0cc2138c040400f875208da006c00b084a007c33084e322ea1362005c01f001e002c21284290002022400d828b0019006e010806302ad002e00d801f0b3e1084010800b0cd20e1c1c98403009a129c32b400b8036007c0058a27084201640108029020a03fc012825907dd00a6007801b0846007c0058a270842016401084dd096217341428025806a0a34160809f00c9006e012800100360224032841d00b2134c00f8021075e018411982850b9a0b0410c83bd0d3e021c105807d01090096000801b004a022200dc01b001e007c017807b005200840f082330019009600f807b00b2008403281e122d6007411982c08037007c0078021160a0fd4746800c801f) (ReplayFast.packedGroup 4 0x439c3e4872f016a00ac0228173025e031200bd0850ab6308a004c049000206540238125007a13da002c0030ae10006001800f004600140008018800b003c011803b002e00c4004800302be00cc0148019004a15c42c1805500be0174002855100c2080c260801e8003009401980290002318c2b8806b0a8600bc6a98d33004e060c876861b21cd008e01d8031002e0024001800f02be00cc014903b049608dc00580230072015413090ed212e05d48754031800600cc27a85710ca2003c00b815f007600c4233829d0b9e018a01dc0330052136401d8017053a000c007815f006600a403b83d5019a033c7d985af00c500ee019802900c900de00b8009804200240268468805f01047fd4021803a004620e818d024a1094010846305460a7400782e90032004409a802f00b20132017c003006e15c42bb803b008608ec324824705521fd4017824116a100be2a1805c8043003420e81eb0c6a0634036802f009e000c01b817f00c5003602d82e90042062c00c8075048a09c40064021831a070c72d4011800600840088058801b002c068800d012201a2020c553071500de00b802d006a00cc010804100a20ee401b8f1080db00d4019800880d7150481c4069a1fa442429f908680cf000c0b2406589b201d2031c02500ae02da02ec05d1801))) (q (ReplayFast.packedGroup 3 0x1ddc8fb800d0122437c8308201206500367d48f4904023cca003c00d000d002e0048025002a004400e8007031e002c7d590eb0122438200ac0490023000c0028c048013000c0028011001201240094009800200dc0044011800a00940008003006a191c27b84f50f260044005846302d643ac8338fab212e014c07381df0eee00548fb87ec800b00140128001000600d432384f509ee002c870879300f1002601e84f4800f063c0034005800a002400dc01d00ee00840064009804a019c004401783220f52004c0030ae20982002c04904360124631802506ce001400c8009002e06740cf81a100d6156c00d90e9212a) (q (ReplayFast.packedGroup 1 0x401a802d00ad000e0128003000a0024005801300ce006c0818589000e006427d84f704e20dcc008801702d20032008d0e321d214fc841400d8096) (ReplayFast.packedGroup 0 0x7803f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35670 : (runProg 6 (evenMask 217) (s35670,get4 s35670 0) p35670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h51 h64 h79 h84 h92 h93 h99 h102 h106 h108 h109 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s35670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4062 u27 27),(R Z6928 u108 108),(R u1 Z4 1)⟩,⟨Z775,(R (R Z4851 u102 102) u109 109),Z775,Z775⟩,⟨Z1659,(R (R (R Z5463 u27 27) u102 102) u127 127),Z1659,Z1659⟩,⟨(R Z2850 u51 51),Z6036,(R Z2850 u51 51),(R Z2850 u51 51)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4355 u27 27) u117 117),Z7332,(R u84 Z187 84)⟩,⟨(R u84 Z944 84),(R Z4991 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1895,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1895,Z1895⟩,⟨(R u126 Z3197 126),Z6328,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4534 u51 51) u102 102),(R (R Z7825 u99 99) u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5254 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z5678,Z2196,Z2196⟩,⟨Z3470,(R Z6668 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z574,(R Z4716 u117 117),Z574,Z574⟩,⟨(R u92 Z1374 92),(R Z5362 u127 127),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2461,Z5796,Z2461,Z2461⟩,⟨Z3755,Z6806,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4210 u102 102),(R Z7033 u108 108),(R u65 Z24 65)⟩,⟨(R Z806 u79 79),(R (R Z4878 u51 51) u109 109),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u106 Z1746 106),(R Z5491 u27 27),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6104,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4419 u93 93) u127 127),(R (R Z7484 u108 108) u116 116),Z270⟩,⟨(R u84 Z1008 84),(R Z5021 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z5593 u51 51),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3317,Z6404,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),Z4595,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R (R Z5288 u109 109) u117 117),Z1196,Z1196⟩,⟨Z2251,(R Z5699 u51 51),Z2251,Z2251⟩,⟨Z3545,Z6720,Z3545,Z3545⟩⟩,⟨⟨Z618,(R Z4773 u102 102),Z618,Z618⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5391 u109 109),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u121 Z2541 121),(R (R Z5823 u51 51) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3823,Z6848,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4264,(R (R Z7168 u108 108) u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4926 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R (R Z5513 u93 93) u109 109),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6184,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4459,(R Z7639 u108 108),(R u7 Z314 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5047 u51 51) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2044,(R Z5620 u51 51),Z2044,Z2044⟩,⟨Z3353,(R Z6480 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u106 Z484 106),(R Z4628 u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u84 Z1221 84),(R Z5312 u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5726 u102 102) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3609,Z6749,Z3609,Z3609⟩⟩,⟨⟨(R u46 Z667 46),(R Z4798 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u126 Z1545 126),(R (R Z5422 u27 27) u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2611 u122 122),(R (R Z5846 u51 51) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3868,Z6871,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4316 u27 27) u93 93),(R Z7258 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4962 u27 27) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1838,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1838,Z1838⟩,⟨(R u121 Z3046 121),Z6260,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4494 u51 51),(R (R Z7780 u99 99) u116 116),(R u7 Z336 7)⟩,⟨Z1119,(R Z5220 u27 27),Z1119,Z1119⟩,⟨Z2081,(R Z5644 u51 51),Z2081,Z2081⟩,⟨Z3412,Z6584,Z3412,Z3412⟩⟩,⟨⟨(R Z545 u79 79),Z4666,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u121 Z1276 121),(R (R Z5335 u51 51) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2418,(R (R Z5742 u102 102) u127 127),Z2418,Z2418⟩,⟨Z3661,Z6774,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R Z4823 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5440 u27 27),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2732,Z5964,Z2732,Z2732⟩,⟨Z4004,Z6892,Z4004,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4080 u102 102),(R Z6955 u108 108),(R u1 Z12 1)⟩,⟨Z782,(R (R Z4855 u102 102) u117 117),Z782,Z782⟩,⟨(R u65 Z1692 65),(R (R Z5477 u27 27) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6052,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4368 u27 27) u127 127),(R Z7392 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z950 84),(R Z4997 u51 51),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5566 u93 93),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3208 126),(R Z6344 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R (R Z4539 u102 102) u117 117),(R (R Z7830 u99 99) u116 116),Z387⟩,⟨(R u71 Z1161 71),(R Z5261 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2212,(R (R Z5682 u51 51) u109 109),Z2212,Z2212⟩,⟨Z3489,(R Z6684 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u92 Z580 92),(R Z4732 u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1384,(R Z5367 u102 102),Z1384,Z1384⟩,⟨Z2489,(R Z5802 u51 51),Z2489,Z2489⟩,⟨Z3776,(R Z6814 u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4224 u109 109),(R Z7049 u108 108),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4882 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1758 106),(R Z5496 u27 27),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2920,Z6120,Z2920,Z2920⟩⟩,⟨⟨Z294,(R Z4428 u102 102),Z7516,Z294⟩,⟨Z1023,(R Z5030 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5599 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,Z6428,Z3321,Z3321⟩⟩,⟨⟨Z452,(R Z4603 u51 51),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5295,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2261,(R (R Z5704 u117 117) u127 127),Z2261,Z2261⟩,⟨Z3550,Z6728,Z3550,Z3550⟩⟩,⟨⟨Z625,(R Z4783 u127 127),Z625,Z625⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5396 u109 109) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2556 u117 117),(R (R Z5827 u109 109) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3833,Z6853,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4270 u102 102),(R Z7198 u108 108),(R u1 Z45 1)⟩,⟨Z864,Z4940,Z864,Z864⟩,⟨Z1826,(R Z5518 u93 93),Z1826,Z1826⟩,⟨(R u121 Z2957 121),(R Z6208 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4467 u127 127),(R Z7676 u116 116),(R u71 Z318 71)⟩,⟨Z1079,Z5196,Z1079,Z1079⟩,⟨Z2055,(R (R Z5627 u51 51) u109 109),Z2055,Z2055⟩,⟨Z3372,Z6500,Z3372,Z3372⟩⟩,⟨⟨Z493,(R (R Z4635 u109 109) u117 117),Z493,Z493⟩,⟨(R u84 Z1225 84),(R (R Z5316 u27 27) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5730 u102 102) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3614,Z6755,Z3614,Z3614⟩⟩,⟨⟨Z683,(R (R Z4802 u27 27) u102 102),Z683,Z683⟩,⟨Z1555,(R (R (R Z5426 u27 27) u51 51) u93 93),Z1555,Z1555⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z5859 u117 117) u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3882,(R Z6878 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4326 u27 27) u102 102),(R (R Z7274 u99 99) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z4968 u93 93) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z3059 121),Z6276,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4506,(R Z7791 u108 108),(R u7 Z340 7)⟩,⟨Z1125,(R (R Z5224 u93 93) u102 102),Z1125,Z1125⟩,⟨(R u57 Z2097 57),(R (R Z5655 u102 102) u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3424,Z6600,Z3424,Z3424⟩⟩,⟨⟨Z550,(R Z4676 u51 51),Z550,Z550⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5343,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2426,(R (R (R Z5746 u51 51) u102 102) u127 127),Z2426,Z2426⟩,⟨Z3668,(R Z6786 u99 99),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R Z4833 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5447 u27 27),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5980,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4017 u109 109),Z6896,(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4102 u51 51),(R Z6988 u108 108),(R u1 Z16 1)⟩,⟨Z796,(R Z4868 u109 109),Z796,Z796⟩,⟨(R u65 Z1704 65),(R (R Z5482 u27 27) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6072,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4392 u93 93) u109 109),Z7456,(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,(R (R Z5004 u102 102) u109 109),Z969,Z969⟩,⟨Z1928,(R (R (R Z5577 u51 51) u93 93) u117 117),Z1928,Z1928⟩,⟨(R (R Z3233 u61 61) u64 64),Z6360,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4548 u102 102),(R Z7843 u108 108),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5266 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2238 u108 108),(R Z5688 u51 51),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩,⟨⟨(R u92 Z589 92),Z4739,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5371 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z5810 u51 51) u127 127),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3799,(R Z6822 u99 99),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4236 u51 51),(R Z7078 u108 108),(R u65 Z32 65)⟩,⟨(R u1 Z825 1),(R Z4888 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1788 u51 51),(R (R (R Z5502 u27 27) u51 51) u127 127),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R Z2927 u116 116),(R Z6144 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4442,(R (R Z7550 u99 99) u116 116),(R Z298 u102 102)⟩,⟨Z1041,(R Z5034 u109 109),Z1041,Z1041⟩,⟨(R u71 Z2013 71),(R (R Z5603 u51 51) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3326,(R Z6444 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z470 106),Z4616,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1208 u20 20),(R Z5302 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2265 u42 42),(R (R Z5717 u102 102) u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3566,Z6733,Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4788 u102 102),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5409 u51 51),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R (R Z5831 u51 51) u109 109) u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3858,Z6860,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4286,Z7204,(R u65 Z65 65)⟩,⟨Z884,Z4945,Z884,Z884⟩,⟨Z1830,(R Z5525 u93 93),Z1830,Z1830⟩,⟨(R u121 Z2961 121),Z6224,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4478,(R (R Z7714 u99 99) u108 108),(R u71 Z325 71)⟩,⟨Z1103,(R Z5210 u27 27),Z1103,Z1103⟩,⟨Z2073,(R (R Z5631 u109 109) u127 127),Z2073,Z2073⟩,⟨Z3378,Z6516,Z3378,Z3378⟩⟩,⟨⟨(R Z519 u27 27),(R Z4643 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1232,(R (R Z5322 u27 27) u51 51),Z1232,Z1232⟩,⟨Z2402,(R (R Z5734 u102 102) u117 117),Z2402,Z2402⟩,⟨Z3620,(R Z6760 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z692,(R Z4810 u27 27),Z692,Z692⟩,⟨Z1568,(R Z5431 u27 27),Z1568,Z1568⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R (R Z5865 u51 51) u117 117) u127 127),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3939,(R Z6883 u116 116),Z3939,Z3939⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4338 u27 27) u109 109),(R Z7287 u108 108),(R Z162 u20 20)⟩,⟨Z910,(R Z4976 u93 93),Z910,Z910⟩,⟨Z1874,(R (R Z5551 u93 93) u109 109),Z1874,Z1874⟩,⟨Z3079,Z6292,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z344 7),(R Z4520 u102 102),(R (R Z7799 u99 99) u108 108),(R u7 Z344 7)⟩,⟨Z1129,(R Z5232 u93 93),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R Z5660 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3430,(R Z6632 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z557,(R (R Z4695 u51 51) u117 117),Z557,Z557⟩,⟨(R u92 Z1325 92),(R Z5347 u51 51),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5752 u102 102) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3691,Z6794,Z3691,Z3691⟩⟩,⟨⟨Z758,(R Z4841 u109 109),Z758,Z758⟩,⟨(R u92 Z1637 92),(R Z5452 u27 27),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u126 Z2816 126),(R Z6004 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4028,Z6900,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u27 27),(R Z7019 u99 99),(R u65 Z20 65)⟩,⟨Z800,Z4874,Z800,Z800⟩,⟨Z1724,(R (R (R Z5487 u27 27) u109 109) u127 127),Z1724,Z1724⟩,⟨Z2888,(R Z6088 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z261,(R (R Z4407 u93 93) u117 117),(R (R Z7470 u99 99) u108 108),Z261⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R Z5008 u102 102) u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1981 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3303 126),Z6384,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4589 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5280 u51 51),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R Z5693 u51 51),Z2247,Z2247⟩,⟨Z3519,Z6715,Z3519,Z3519⟩⟩,⟨⟨Z603,(R Z4747 u117 117),Z603,Z603⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5384,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2507,(R (R Z5819 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3805,(R Z6832 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4249 u127 127),(R (R Z7154 u99 99) u108 108),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4895 u51 51),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5506 u27 27),Z1818,Z1818⟩,⟨(R u57 Z2939 57),Z6168,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4452 u51 51),(R (R Z7614 u99 99) u108 108),(R u7 Z305 7)⟩,⟨Z1049,Z5040,Z1049,Z1049⟩,⟨(R Z2024 u99 99),(R (R Z5607 u102 102) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3337,Z6464,Z3337,Z3337⟩⟩,⟨⟨Z477,(R Z4621 u109 109),Z477,Z477⟩,⟨(R u84 Z1215 84),(R Z5307 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u46 Z2299 46),(R (R Z5721 u102 102) u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3591,(R Z6744 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z657,Z4793,Z657,Z657⟩,⟨(R u126 Z1539 126),(R Z5416 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2605,(R Z5835 u109 109),Z2605,Z2605⟩,⟨Z3862,(R (R Z6865 u99 99) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4296 u51 51),(R Z7234 u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),(R (R Z4952 u27 27) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R Z5529 u93 93),Z1834,Z1834⟩,⟨Z3018,Z6240,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),Z4485,(R Z7769 u99 99),(R u71 Z332 71)⟩,⟨Z1109,(R Z5216 u27 27),Z1109,Z1109⟩,⟨(R Z2077 u102 102),(R Z5639 u117 117),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z3385,Z6532,Z3385,Z3385⟩⟩,⟨⟨Z535,(R (R Z4647 u109 109) u127 127),Z535,Z535⟩,⟨(R u57 Z1254 57),(R (R Z5326 u27 27) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2412,(R (R Z5738 u51 51) u102 102),Z2412,Z2412⟩,⟨Z3645,Z6764,Z3645,Z3645⟩⟩,⟨⟨(R Z703 u110 110),(R Z4819 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1584,(R Z5436 u27 27),Z1584,Z1584⟩,⟨Z2680,(R (R Z5870 u117 117) u127 127),Z2680,Z2680⟩,⟨(R Z3990 u27 27),Z6887,(R Z3990 u27 27),(R Z3990 u27 27)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4348 u27 27),(R Z7303 u108 108),(R Z166 u20 20)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z4983 u109 109),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1885,(R Z5556 u93 93),Z1885,Z1885⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6308,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4527 u102 102),(R (R Z7813 u108 108) u116 116),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z5243 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5674,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3445,(R Z6652 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R Z567 u28 28),(R Z4704 u51 51),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u92 Z1369 92),Z5356,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2454,(R (R Z5792 u109 109) u117 117),Z2454,Z2454⟩,⟨Z3727,(R Z6802 u108 108),Z3727,Z3727⟩⟩,⟨⟨Z771,Z4846,Z771,Z771⟩,⟨(R u92 Z1644 92),(R (R Z5458 u27 27) u102 102),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2828,Z6020,Z2828,Z2828⟩,⟨Z4042,(R Z6910 u99 99),Z4042,Z4042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4064 u27 27),(R Z6939 u99 99),(R u1 Z5 1)⟩,⟨Z777,(R Z4852 u102 102),Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R Z5473 u27 27) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2857,Z6040,Z2857,Z2857⟩⟩,⟨⟨Z189,(R (R Z4356 u27 27) u117 117),(R Z7366 u108 108),Z189⟩,⟨(R u84 Z945 84),Z4993,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,(R (R Z5563 u93 93) u109 109),Z1897,Z1897⟩,⟨(R u126 Z3199 126),Z6332,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4535 u51 51) u102 102),(R (R Z7827 u99 99) u108 108),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R Z5257 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,(R Z5679 u127 127),Z2198,Z2198⟩,⟨Z3471,Z6672,Z3471,Z3471⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4719 u117 117) u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1375 92),(R Z5364 u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2463,(R Z5798 u117 117),Z2463,Z2463⟩,⟨Z3756,Z6807,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4212 u102 102),Z7037,(R u65 Z25 65)⟩,⟨(R Z807 u79 79),(R (R Z4879 u109 109) u117 117),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u106 Z1752 106),(R (R Z5493 u27 27) u127 127),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2907,Z6108,Z2907,Z2907⟩⟩,⟨⟨Z272,Z4422,Z7503,Z272⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5022,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1992 7),(R Z5594 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,Z6408,Z3318,Z3318⟩⟩,⟨⟨Z436,Z4596,Z436,Z436⟩,⟨Z1197,(R Z5289 u109 109),Z1197,Z1197⟩,⟨Z2252,(R Z5700 u51 51),Z2252,Z2252⟩,⟨Z3546,(R Z6724 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z620,Z4775,Z620,Z620⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5393 u109 109) u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u121 Z2542 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3827,(R Z6849 u99 99),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4265,Z7179,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4929 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,(R Z5514 u93 93),Z1823,Z1823⟩,⟨(R u121 Z2954 121),Z6188,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R Z7658 u116 116),(R u7 Z315 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5048 u51 51),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2048,Z5622,Z2048,Z2048⟩,⟨Z3355,Z6484,Z3355,Z3355⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4630 u51 51) u109 109),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1222,(R (R Z5313 u27 27) u93 93),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5727 u51 51) u102 102) u109 109),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3610,Z6750,Z3610,Z3610⟩⟩,⟨⟨Z679,(R (R Z4799 u27 27) u93 93),Z679,Z679⟩,⟨(R u126 Z1546 126),(R (R (R Z5423 u27 27) u93 93) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5854 u51 51),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3875,(R Z6872 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4319 u27 27),(R Z7261 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z4963 u27 27),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1857,(R (R Z5535 u93 93) u102 102),Z1857,Z1857⟩,⟨(R u121 Z3047 121),Z6264,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4496 u51 51),(R Z7783 u108 108),(R u7 Z337 7)⟩,⟨Z1121,(R (R Z5221 u27 27) u127 127),Z1121,Z1121⟩,⟨(R Z2082 u102 102),(R Z5647 u117 117),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3413,(R Z6588 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z546,(R Z4670 u127 127),Z546,Z546⟩,⟨(R u121 Z1277 121),(R (R Z5336 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2420,(R (R (R Z5743 u51 51) u102 102) u117 117),Z2420,Z2420⟩,⟨Z3663,(R Z6775 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),Z4829,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5443 u27 27) u102 102),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2735,Z5968,Z2735,Z2735⟩,⟨(R Z4006 u102 102),Z6893,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4086,Z6976,(R u1 Z13 1)⟩,⟨Z783,(R Z4856 u102 102),Z783,Z783⟩,⟨(R u65 Z1694 65),(R Z5478 u27 27),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2874 u117 117),Z6056,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4371 u93 93),(R (R Z7393 u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z952 84),Z5000,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5572 u51 51) u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6348,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4544 u102 102),(R (R Z7832 u99 99) u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5262 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,(R Z5684 u109 109),Z2228,Z2228⟩,⟨Z3498,Z6688,Z3498,Z3498⟩⟩,⟨⟨Z583,Z4734,Z583,Z583⟩,⟨Z1385,(R (R Z5368 u51 51) u102 102),Z1385,Z1385⟩,⟨Z2490,Z5804,Z2490,Z2490⟩,⟨Z3778,(R Z6816 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4225,Z7050,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4883,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u102 102),(R (R Z5498 u27 27) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2924,Z6124,Z2924,Z2924⟩⟩,⟨⟨(R Z295 u102 102),Z4434,(R Z7518 u108 108),(R Z295 u102 102)⟩,⟨Z1025,(R (R Z5031 u51 51) u109 109),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R (R Z5600 u102 102) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3322,Z6432,Z3322,Z3322⟩⟩,⟨⟨Z454,(R Z4604 u51 51),Z454,Z454⟩,⟨(R Z1205 u20 20),(R Z5297 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2262,Z5705,Z2262,Z2262⟩,⟨Z3551,(R Z6729 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4785 u93 93),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u92 Z1443 92),(R Z5402 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2560,(R (R (R Z5828 u51 51) u109 109) u117 117),Z2560,Z2560⟩,⟨Z3835,(R Z6854 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4271 u102 102),Z7199,(R u65 Z62 65)⟩,⟨Z869,(R Z4941 u102 102),Z869,Z869⟩,⟨Z1827,(R (R Z5520 u93 93) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2958 121),Z6212,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4470 u102 102),(R (R Z7683 u108 108) u116 116),(R u71 Z319 71)⟩,⟨Z1082,(R Z5197 u102 102),Z1082,Z1082⟩,⟨Z2061,(R (R Z5628 u109 109) u117 117),Z2061,Z2061⟩,⟨Z3373,Z6504,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4636 u109 109) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1226 84),(R Z5318 u27 27),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3615,(R Z6757 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z684,(R Z4807 u27 27),Z684,Z684⟩,⟨Z1556,(R (R (R Z5427 u27 27) u93 93) u117 117),Z1556,Z1556⟩,⟨(R Z2661 u116 116),(R Z5861 u127 127),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3883,(R (R Z6879 u108 108) u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4328 u27 27) u102 102),(R Z7275 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z4970 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5539 u93 93) u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z3060 121),(R Z6280 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4510 u127 127),(R (R Z7792 u108 108) u116 116),(R u7 Z341 7)⟩,⟨Z1126,(R (R Z5227 u93 93) u109 109),Z1126,Z1126⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5656 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3425,(R Z6604 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z551,(R Z4679 u117 117),Z551,Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5344 u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2427,(R (R Z5748 u102 102) u117 117),Z2427,Z2427⟩,⟨Z3670,(R Z6789 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R Z4837 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5448 u27 27),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5984,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4020 u109 109),(R Z6897 u108 108),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4114,(R Z7007 u116 116),(R u1 Z17 1)⟩,⟨Z797,Z4869,Z797,Z797⟩,⟨(R Z1706 u99 99),(R (R (R Z5483 u27 27) u51 51) u109 109),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2878,(R Z6076 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4399 u93 93),(R Z7457 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R Z5005 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 Z1929 46),(R (R Z5578 u51 51) u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6368,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4550 u102 102) u127 127),(R (R Z7844 u108 108) u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5267 u102 102) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5689 u117 117),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3505,(R Z6712 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z594 u108 108),Z4742,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5372 u102 102) u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5815 u127 127),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3800,(R Z6825 u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u117 117),(R Z7138 u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z4889 u51 51),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1789 u51 51),(R (R Z5503 u27 27) u117 117),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨Z2928,Z6148,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z302 7),Z4446,(R Z7553 u108 108),(R u7 Z302 7)⟩,⟨Z1044,(R (R Z5035 u109 109) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2018 71),(R (R Z5604 u102 102) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3328,Z6448,Z3328,Z3328⟩⟩,⟨⟨Z472,(R Z4618 u127 127),Z472,Z472⟩,⟨(R u84 Z1209 84),(R (R Z5303 u51 51) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2266 u42 42),(R Z5718 u102 102),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3568,Z6739,Z3568,Z3568⟩⟩,⟨⟨Z652,Z4790,Z652,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5411 u51 51) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z5832 u109 109) u117 117),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3859,(R Z6861 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4291,(R Z7211 u108 108),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z4947 u51 51),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1831,(R Z5526 u93 93),Z1831,Z1831⟩,⟨(R u121 Z2962 121),(R Z6228 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4479,(R (R Z7716 u99 99) u116 116),(R u71 Z326 71)⟩,⟨Z1104,(R (R Z5211 u27 27) u102 102),Z1104,Z1104⟩,⟨Z2074,Z5632,Z2074,Z2074⟩,⟨Z3380,(R Z6520 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z522,(R Z4644 u109 109),Z522,Z522⟩,⟨Z1235,(R (R Z5323 u27 27) u117 117),Z1235,Z1235⟩,⟨Z2404,(R Z5735 u102 102),Z2404,Z2404⟩,⟨Z3635,Z6761,Z3635,Z3635⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4812 u27 27) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1569,(R (R Z5432 u27 27) u102 102),Z1569,Z1569⟩,⟨(R Z2665 u99 99),(R Z5866 u51 51),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3947,Z6884,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4340 u27 27) u109 109),(R (R Z7288 u108 108) u116 116),Z163⟩,⟨Z915,(R (R Z4978 u93 93) u127 127),Z915,Z915⟩,⟨Z1876,(R Z5552 u93 93),Z1876,Z1876⟩,⟨(R (R Z3092 u58 58) u64 64),Z6296,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4521 u102 102) u109 109),(R (R Z7801 u99 99) u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2171 106),(R Z5661 u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3434,(R Z6636 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z559,(R Z4698 u51 51),Z559,Z559⟩,⟨(R u92 Z1326 92),(R Z5348 u117 117),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z5789 u109 109),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3696,Z6795,Z3696,Z3696⟩⟩,⟨⟨Z764,Z4842,Z764,Z764⟩,⟨(R u92 Z1638 92),(R (R Z5453 u27 27) u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6008,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨(R Z4030 u51 51),Z6903,(R Z4030 u51 51),(R Z4030 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4197 u93 93),(R (R Z7020 u99 99) u116 116),(R u65 Z21 65)⟩,⟨Z803,(R Z4875 u127 127),Z803,Z803⟩,⟨(R Z1734 u42 42),(R Z5488 u27 27),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2897,Z6092,Z2897,Z2897⟩⟩,⟨⟨Z267,(R (R Z4408 u93 93) u117 117),(R (R Z7472 u99 99) u116 116),Z267⟩,⟨(R u84 Z1002 84),(R Z5009 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3304 126),Z6392,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4590 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,(R Z5285 u109 109),Z1177,Z1177⟩,⟨Z2248,Z5696,Z2248,Z2248⟩,⟨Z3521,Z6716,Z3521,Z3521⟩⟩,⟨⟨Z606,Z4748,Z606,Z606⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5385 u51 51),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u57 Z2512 57),(R Z5820 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3806,Z6833,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4252 u127 127),(R Z7155 u99 99),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z4897 u51 51) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R Z5507 u27 27) u127 127),Z1819,Z1819⟩,⟨(R u57 Z2941 57),Z6172,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4455 u117 117),(R (R Z7616 u99 99) u116 116),(R u7 Z306 7)⟩,⟨(R Z1070 u93 93),(R Z5041 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2030,(R Z5617 u109 109),Z2030,Z2030⟩,⟨Z3341,(R Z6468 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z479 106),(R Z4623 u109 109),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1217,(R Z5308 u117 117),Z1217,Z1217⟩,⟨(R u46 Z2304 46),(R Z5723 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3593,Z6745,Z3593,Z3593⟩⟩,⟨⟨(R u46 Z661 46),(R Z4794 u51 51),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1541 126),(R (R Z5418 u27 27) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z5836 u109 109) u127 127),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3863,(R Z6866 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4300 u117 117),(R Z7236 u116 116),(R u65 Z70 65)⟩,⟨Z895,(R Z4954 u27 27),Z895,Z895⟩,⟨Z1835,(R Z5530 u93 93),Z1835,Z1835⟩,⟨(R u57 Z3019 57),Z6244,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4486,(R Z7772 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨Z1114,(R (R Z5217 u27 27) u51 51),Z1114,Z1114⟩,⟨(R Z2078 u102 102),Z5640,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3386,Z6572,Z3386,Z3386⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4648 u109 109) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1265 121),(R Z5328 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2413,(R (R Z5739 u102 102) u117 117),Z2413,Z2413⟩,⟨Z3647,Z6768,Z3647,Z3647⟩⟩,⟨⟨(R Z704 u110 110),(R Z4820 u93 93),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5437 u27 27),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2683,(R (R Z5871 u117 117) u127 127),Z2683,Z2683⟩,⟨(R Z3992 u27 27),Z6888,(R Z3992 u27 27),(R Z3992 u27 27)⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4350 u27 27) u51 51),(R Z7305 u116 116),Z182⟩,⟨(R (R (R Z941 u20 20) u27 27) u51 51),Z4984,(R (R (R Z941 u20 20) u27 27) u51 51),(R (R (R Z941 u20 20) u27 27) u51 51)⟩,⟨Z1888,(R (R Z5559 u93 93) u109 109),Z1888,Z1888⟩,⟨(R u92 Z3104 92),Z6316,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4528 u102 102),(R (R Z7819 u99 99) u108 108),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5247 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5675 u51 51),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3446,Z6656,Z3446,Z3446⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4706 u51 51) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u92 Z1370 92),(R Z5358 u51 51),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u46 Z2455 46),(R Z5793 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3732,Z6803,Z3732,Z3732⟩⟩,⟨⟨Z772,Z4847,Z772,Z772⟩,⟨(R u92 Z1649 92),(R (R (R Z5459 u27 27) u51 51) u102 102),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2833,(R Z6024 u116 116),Z2833,Z2833⟩,⟨(R Z4046 u127 127),Z6918,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4069,(R Z6942 u108 108),(R u1 Z6 1)⟩,⟨Z779,(R Z4853 u102 102),Z779,Z779⟩,⟨(R u1 Z1666 1),(R Z5474 u27 27),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2858,Z6044,Z2858,Z2858⟩⟩,⟨⟨Z194,(R Z4360 u27 27),Z7367,Z194⟩,⟨(R u84 Z947 84),(R Z4994 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5564 u93 93) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u126 Z3201 126),(R Z6336 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4536 u51 51) u102 102),(R (R (R Z7828 u99 99) u108 108) u116 116),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),(R Z5259 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z5680 u109 109),Z2204,Z2204⟩,⟨Z3472,(R Z6676 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z577,(R (R Z4720 u117 117) u127 127),Z577,Z577⟩,⟨(R u92 Z1376 92),(R (R Z5365 u102 102) u109 109),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2472,Z5800,Z2472,Z2472⟩,⟨Z3757,Z6809,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4218,Z7038,(R u65 Z26 65)⟩,⟨(R Z809 u79 79),(R Z4880 u109 109),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u106 Z1753 106),(R (R Z5494 u27 27) u51 51),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2912,Z6112,Z2912,Z2912⟩⟩,⟨⟨Z287,Z4424,Z7506,Z287⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5026,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1993 7),Z5595,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,Z6416,Z3319,Z3319⟩⟩,⟨⟨Z440,Z4600,Z440,Z440⟩,⟨Z1198,(R Z5290 u109 109),Z1198,Z1198⟩,⟨Z2259,(R (R Z5701 u51 51) u127 127),Z2259,Z2259⟩,⟨Z3547,Z6726,Z3547,Z3547⟩⟩,⟨⟨Z621,Z4778,Z621,Z621⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5394 u109 109),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u121 Z2547 121),(R Z5825 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3829,Z6850,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4268,(R Z7184 u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z856 65),(R Z4932 u51 51),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R (R Z5516 u51 51) u93 93),Z1824,Z1824⟩,⟨(R u121 Z2955 121),Z6192,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4464,(R (R Z7669 u99 99) u108 108),(R u7 Z316 7)⟩,⟨Z1076,Z5054,Z1076,Z1076⟩,⟨Z2052,(R Z5625 u109 109),Z2052,Z2052⟩,⟨Z3357,(R Z6488 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4631 u51 51) u109 109),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1223,(R Z5314 u27 27),Z1223,Z1223⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3611,Z6752,Z3611,Z3611⟩⟩,⟨⟨Z680,(R Z4800 u27 27),Z680,Z680⟩,⟨(R Z1547 u93 93),(R (R Z5424 u27 27) u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2652,(R Z5855 u51 51),Z2652,Z2652⟩,⟨Z3880,(R Z6874 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4320 u27 27),Z7262,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),(R Z4964 u27 27),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R Z5536 u93 93) u102 102),(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z3048 121),(R Z6268 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4501,(R Z7787 u108 108),(R u7 Z338 7)⟩,⟨Z1123,(R Z5222 u93 93),Z1123,Z1123⟩,⟨Z2083,(R (R Z5649 u117 117) u127 127),Z2083,Z2083⟩,⟨Z3415,Z6592,Z3415,Z3415⟩⟩,⟨⟨Z547,(R Z4671 u127 127),Z547,Z547⟩,⟨(R Z1282 u93 93),Z5340,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2423,(R (R Z5744 u51 51) u102 102),Z2423,Z2423⟩,⟨Z3665,Z6776,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R Z4830 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5445 u27 27),Z1606,Z1606⟩,⟨(R (R Z2740 u54 54) u61 61),Z5972,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4008 u102 102),(R Z6894 u99 99),(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4092 u109 109),(R Z6978 u108 108),(R u1 Z14 1)⟩,⟨Z784,(R Z4857 u102 102),Z784,Z784⟩,⟨(R u65 Z1695 65),(R (R Z5480 u27 27) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6060,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4380 u93 93) u102 102),(R Z7419 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R Z5001 u127 127),Z958,Z958⟩,⟨Z1925,(R (R Z5573 u93 93) u117 117),Z1925,Z1925⟩,⟨Z3231,Z6352,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R Z4546 u102 102),(R (R Z7838 u108 108) u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R (R Z5263 u51 51) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5685 u109 109),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3500,(R Z6700 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u92 Z584 92),Z4735,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1393,(R (R Z5369 u102 102) u117 117),Z1393,Z1393⟩,⟨Z2500,(R (R Z5807 u51 51) u117 117),Z2500,Z2500⟩,⟨Z3780,Z6818,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4232,(R Z7061 u99 99),(R u65 Z30 65)⟩,⟨(R u1 Z819 1),(R Z4885 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1770,(R (R (R Z5499 u27 27) u51 51) u117 117),Z1770,Z1770⟩,⟨(R Z2925 u116 116),Z6128,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4437 u109 109),(R Z7535 u108 108),(R Z296 u102 102)⟩,⟨Z1032,(R (R Z5032 u109 109) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2007 71),(R Z5601 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3324,(R Z6436 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z461,Z4610,Z461,Z461⟩,⟨Z1206,(R Z5298 u51 51),Z1206,Z1206⟩,⟨(R Z2263 u42 42),(R Z5706 u127 127),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3563,Z6731,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4786,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1458,(R Z5403 u51 51),Z1458,Z1458⟩,⟨Z2564,(R (R Z5829 u51 51) u109 109),Z2564,Z2564⟩,⟨Z3837,(R Z6856 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4272 u102 102),(R Z7200 u116 116),(R u65 Z63 65)⟩,⟨Z873,Z4943,Z873,Z873⟩,⟨Z1828,(R (R Z5521 u93 93) u102 102),Z1828,Z1828⟩,⟨(R u121 Z2959 121),Z6216,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4472 u102 102),(R Z7701 u108 108),(R u71 Z321 71)⟩,⟨Z1088,(R Z5200 u109 109),Z1088,Z1088⟩,⟨Z2062,(R Z5629 u109 109),Z2062,Z2062⟩,⟨Z3375,(R Z6508 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z515,(R Z4637 u109 109),Z515,Z515⟩,⟨(R u84 Z1227 84),(R (R Z5319 u27 27) u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5732 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3616,Z6758,Z3616,Z3616⟩⟩,⟨⟨Z689,(R (R Z4808 u27 27) u51 51),Z689,Z689⟩,⟨Z1557,(R (R Z5428 u27 27) u93 93),Z1557,Z1557⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z5863 u51 51) u117 117),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3886,(R Z6880 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4334 u27 27),(R (R Z7276 u99 99) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R (R Z4971 u93 93) u109 109),Z907,Z907⟩,⟨Z1871,(R (R Z5540 u93 93) u102 102),Z1871,Z1871⟩,⟨(R Z3069 u127 127),Z6284,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4512 u127 127),(R Z7794 u116 116),(R u7 Z342 7)⟩,⟨Z1127,(R (R Z5230 u51 51) u93 93),Z1127,Z1127⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5657 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3427,(R Z6616 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z553,Z4688,Z553,Z553⟩,⟨(R (R Z1312 u28 28) u58 58),Z5345,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2432,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2432,Z2432⟩,⟨Z3689,Z6790,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z723 7),(R Z4838 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5450 u27 27) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),Z5988,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4022,Z6898,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R Z7009 u99 99),(R u1 Z18 1)⟩,⟨Z798,Z4870,Z798,Z798⟩,⟨Z1712,(R (R (R Z5484 u27 27) u109 109) u117 117),Z1712,Z1712⟩,⟨Z2884,Z6080,Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4404 u51 51) u93 93),Z7458,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5006 u102 102),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u46 Z1933 46),(R (R (R Z5580 u51 51) u93 93) u127 127),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3301 126),(R Z6376 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4551 u102 102) u127 127),(R (R Z7849 u108 108) u116 116),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z5278,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5691,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3506,Z6713,Z3506,Z3506⟩⟩,⟨⟨Z599,Z4744,Z599,Z599⟩,⟨(R u92 Z1426 92),(R Z5382 u109 109),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2504 u110 110),(R Z5817 u109 109),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3801,Z6826,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4244,(R Z7141 u108 108),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4891,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u51 51),(R (R Z5504 u27 27) u117 117),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R Z2929 u116 116),Z6152,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4448,(R (R Z7562 u108 108) u116 116),(R u7 Z303 7)⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z5605 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3333,Z6452,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z473 106),(R Z4619 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1212,(R Z5304 u51 51),Z1212,Z1212⟩,⟨(R Z2268 u42 42),(R Z5719 u102 102),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3570,(R Z6741 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z653,(R Z4791 u109 109),Z653,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5414 u117 117) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5833 u109 109) u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3860,(R Z6863 u99 99),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4292,(R Z7223 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z4949,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R (R Z5527 u51 51) u93 93),Z1832,Z1832⟩,⟨(R u121 Z2963 121),Z6232,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4480,(R Z7719 u108 108),(R u71 Z328 71)⟩,⟨Z1105,(R Z5213 u27 27),Z1105,Z1105⟩,⟨Z2075,(R Z5637 u127 127),Z2075,Z2075⟩,⟨Z3382,Z6524,Z3382,Z3382⟩⟩,⟨⟨Z523,(R (R Z4645 u109 109) u127 127),Z523,Z523⟩,⟨(R u57 Z1242 57),(R Z5324 u27 27),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2407,(R Z5736 u102 102),Z2407,Z2407⟩,⟨Z3642,(R Z6762 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4815 u93 93) u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1574 u27 27),(R Z5434 u27 27),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2677,(R (R Z5867 u51 51) u127 127),Z2677,Z2677⟩,⟨Z3974,Z6885,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4342 u27 27),(R Z7290 u116 116),(R Z164 u20 20)⟩,⟨Z917,(R Z4980 u102 102),Z917,Z917⟩,⟨Z1879,(R Z5553 u93 93),Z1879,Z1879⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6300,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4523 u102 102) u109 109),(R Z7808 u108 108),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R Z5236 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z5662 u102 102) u127 127),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3437,(R (R Z6640 u99 99) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z561,(R Z4699 u51 51),Z561,Z561⟩,⟨(R u92 Z1328 92),(R Z5352 u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5790 u109 109),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3716,(R Z6799 u99 99),Z3716,Z3716⟩⟩,⟨⟨Z769,Z4843,Z769,Z769⟩,⟨Z1640,(R (R (R Z5456 u27 27) u102 102) u109 109),Z1640,Z1640⟩,⟨Z2825,Z6012,Z2825,Z2825⟩,⟨(R Z4032 u51 51),Z6905,(R Z4032 u51 51),(R Z4032 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4200 u93 93),(R Z7023 u108 108),(R u65 Z22 65)⟩,⟨Z804,(R Z4876 u109 109),Z804,Z804⟩,⟨(R u106 Z1740 106),(R (R Z5489 u27 27) u51 51),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6096 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z268,(R Z4411 u93 93),(R Z7475 u108 108),Z268⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5010 u102 102),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1986 7),Z5589,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3305 126),(R Z6396 u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4592 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5286 u109 109),Z1182,Z1182⟩,⟨Z2249,(R Z5697 u127 127),Z2249,Z2249⟩,⟨Z3524,Z6717,Z3524,Z3524⟩⟩,⟨⟨Z609,Z4749,Z609,Z609⟩,⟨(R u92 Z1430 92),Z5387,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u57 Z2515 57),(R Z5821 u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3818,(R Z6835 u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4256 u27 27),(R (R Z7156 u99 99) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4902 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,(R Z5509 u93 93),Z1820,Z1820⟩,⟨(R u57 Z2946 57),Z6176,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4456 u117 117),(R Z7627 u108 108),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),(R Z5042 u51 51),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2033,Z5618,Z2033,Z2033⟩,⟨Z3351,Z6472,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z481 106),(R Z4624 u109 109),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1219 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2308,(R (R Z5724 u102 102) u127 127),Z2308,Z2308⟩,⟨Z3594,(R Z6746 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z663,Z4796,Z663,Z663⟩,⟨(R u126 Z1542 126),(R (R Z5419 u27 27) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5837 u109 109) u127 127),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3864,(R (R Z6867 u99 99) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R Z7241 u99 99),(R u65 Z71 65)⟩,⟨Z897,(R (R Z4955 u27 27) u102 102),Z897,Z897⟩,⟨Z1836,(R (R Z5531 u93 93) u127 127),Z1836,Z1836⟩,⟨(R u57 Z3021 57),Z6248,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4487,(R (R Z7778 u99 99) u108 108),Z334⟩,⟨Z1115,(R (R Z5218 u27 27) u117 117),Z1115,Z1115⟩,⟨(R Z2079 u102 102),(R Z5642 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3388,(R Z6576 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z541 u79 79),(R Z4654 u51 51),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5329 u93 93) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2415,(R Z5740 u102 102),Z2415,Z2415⟩,⟨Z3649,Z6770,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4821 u51 51) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5438 u27 27) u51 51),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2689 u20 20) u51 51),Z5956,(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,⟨Z3998,Z6889,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4352 u27 27) u51 51),Z7308,(R u84 Z183 84)⟩,⟨(R (R (R Z942 u20 20) u27 27) u51 51),(R Z4987 u117 117),(R (R (R Z942 u20 20) u27 27) u51 51),(R (R (R Z942 u20 20) u27 27) u51 51)⟩,⟨Z1893,(R (R Z5560 u93 93) u109 109),Z1893,Z1893⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6320,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4531 u102 102),(R (R Z7821 u99 99) u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5249,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z5676 u117 117),Z2189,Z2189⟩,⟨Z3447,(R Z6660 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4707 u51 51) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u92 Z1372 92),Z5360,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u46 Z2458 46),(R Z5794 u109 109),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3742,(R Z6804 u116 116),Z3742,Z3742⟩⟩,⟨⟨Z773,(R Z4848 u127 127),Z773,Z773⟩,⟨(R u92 Z1650 92),(R (R (R Z5460 u27 27) u102 102) u117 117),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2839,Z6028,Z2839,Z2839⟩,⟨(R Z4048 u127 127),Z6921,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4070,Z6953,(R u1 Z7 1)⟩,⟨Z780,(R (R Z4854 u51 51) u102 102),Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5475 u27 27),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6048,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4364 u27 27),(R (R Z7381 u99 99) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),Z4995,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u126 Z3203 126),Z6340,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z386,(R (R Z4537 u102 102) u117 117),(R (R Z7829 u99 99) u108 108),Z386⟩,⟨(R u71 Z1158 71),(R (R Z5260 u102 102) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z5681 u109 109),Z2207,Z2207⟩,⟨Z3473,Z6680,Z3473,Z3473⟩⟩,⟨⟨(R u92 Z578 92),(R Z4727 u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1378,(R Z5366 u102 102),Z1378,Z1378⟩,⟨Z2488,(R Z5801 u127 127),Z2488,Z2488⟩,⟨Z3775,(R Z6811 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4221 u109 109),Z7044,(R u65 Z27 65)⟩,⟨Z811,(R Z4881 u109 109),Z811,Z811⟩,⟨Z1754,(R (R Z5495 u27 27) u117 117),Z1754,Z1754⟩,⟨Z2914,Z6116,Z2914,Z2914⟩⟩,⟨⟨Z290,(R Z4426 u102 102),(R Z7508 u108 108),Z290⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5029 u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z5597 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,(R Z6424 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z443,(R Z4602 u51 51),Z443,Z443⟩,⟨Z1202,(R (R Z5291 u109 109) u127 127),Z1202,Z1202⟩,⟨Z2260,(R Z5702 u117 117),Z2260,Z2260⟩,⟨Z3548,(R Z6727 u108 108),Z3548,Z3548⟩⟩,⟨⟨Z623,(R Z4779 u51 51),Z623,Z623⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5395 u109 109),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u121 Z2548 121),(R Z5826 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,(R Z6852 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4269 u102 102),Z7185,(R u1 Z44 1)⟩,⟨Z859,(R Z4937 u27 27),Z859,Z859⟩,⟨Z1825,(R (R Z5517 u93 93) u117 117),Z1825,Z1825⟩,⟨(R u121 Z2956 121),Z6200,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4466 u127 127),(R Z7674 u108 108),(R u7 Z317 7)⟩,⟨Z1077,(R Z5193 u27 27),Z1077,Z1077⟩,⟨Z2053,(R Z5626 u109 109),Z2053,Z2053⟩,⟨Z3359,Z6492,Z3359,Z3359⟩⟩,⟨⟨Z487,(R (R Z4632 u51 51) u109 109),Z487,Z487⟩,⟨Z1224,(R Z5315 u27 27),Z1224,Z1224⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5729 u102 102) u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3613,Z6753,Z3613,Z3613⟩⟩,⟨⟨Z681,(R Z4801 u27 27),Z681,Z681⟩,⟨Z1553,(R (R Z5425 u27 27) u93 93),Z1553,Z1553⟩,⟨Z2657,(R (R Z5856 u51 51) u127 127),Z2657,Z2657⟩,⟨Z3881,(R Z6876 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4322 u27 27),(R Z7263 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),(R (R Z4965 u27 27) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z5537 u51 51) u93 93) u102 102),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨(R u121 Z3058 121),Z6272,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4503,Z7788,(R u7 Z339 7)⟩,⟨Z1124,(R Z5223 u93 93),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z5654 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R Z6596 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4674 u51 51),Z548,Z548⟩,⟨Z1288,(R Z5341 u102 102),Z1288,Z1288⟩,⟨Z2425,(R (R Z5745 u51 51) u102 102),Z2425,Z2425⟩,⟨Z3666,(R Z6777 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),Z4831,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R (R Z5446 u27 27) u109 109),Z1614,Z1614⟩,⟨(R (R Z2741 u54 54) u61 61),Z5976,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4014,Z6895,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4094,Z6984,(R u1 Z15 1)⟩,⟨Z795,(R (R Z4858 u102 102) u127 127),Z795,Z795⟩,⟨(R u65 Z1703 65),(R (R Z5481 u27 27) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2876 u127 127),Z6068,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4390 u93 93) u109 109),(R Z7440 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,(R Z5003 u102 102),Z961,Z961⟩,⟨(R u46 Z1926 46),(R Z5574 u93 93),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6356,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4547 u102 102),(R Z7839 u108 108),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),(R Z5265 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5686 u109 109) u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3501,(R Z6704 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u92 Z586 92),(R Z4737 u93 93),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 Z1421 92),(R Z5370 u102 102),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5808 u51 51),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3783,Z6820,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4234 u51 51),(R Z7064 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4887,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,(R (R Z5500 u27 27) u51 51),Z1787,Z1787⟩,⟨(R Z2926 u116 116),Z6136,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4440 u109 109),(R (R Z7548 u99 99) u108 108),(R Z297 u102 102)⟩,⟨Z1038,(R Z5033 u109 109),Z1038,Z1038⟩,⟨(R u71 Z2012 71),(R Z5602 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3325,Z6440,Z3325,Z3325⟩⟩,⟨⟨(R Z462 u42 42),Z4614,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1207 u20 20),(R Z5299 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2264 u42 42),(R Z5707 u127 127),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3564,Z6732,Z3564,Z3564⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4787,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1461,(R Z5407 u127 127),Z1461,Z1461⟩,⟨Z2576,(R (R Z5830 u51 51) u109 109),Z2576,Z2576⟩,⟨Z3854,(R Z6859 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4284 u109 109),Z7203,(R u65 Z64 65)⟩,⟨Z882,(R Z4944 u109 109),Z882,Z882⟩,⟨Z1829,(R Z5523 u93 93),Z1829,Z1829⟩,⟨(R u121 Z2960 121),(R Z6220 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4477,(R Z7703 u116 116),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5207 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2064,(R Z5630 u109 109),Z2064,Z2064⟩,⟨Z3376,Z6512,Z3376,Z3376⟩⟩,⟨⟨(R Z517 u27 27),(R Z4640 u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1228,(R Z5320 u27 27),Z1228,Z1228⟩,⟨Z2401,(R (R Z5733 u51 51) u102 102),Z2401,Z2401⟩,⟨Z3619,Z6759,Z3619,Z3619⟩⟩,⟨⟨Z690,(R (R Z4809 u27 27) u117 117),Z690,Z690⟩,⟨Z1562,(R (R Z5429 u27 27) u93 93),Z1562,Z1562⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5864 u51 51) u117 117),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3895,(R Z6881 u116 116),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z141,(R Z4336 u27 27),Z7284,Z141⟩,⟨Z909,(R Z4972 u93 93),Z909,Z909⟩,⟨Z1873,(R (R (R Z5541 u93 93) u102 102) u127 127),Z1873,Z1873⟩,⟨Z3071,(R Z6288 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z343 7),(R Z4518 u102 102),(R Z7798 u99 99),(R u7 Z343 7)⟩,⟨Z1128,(R (R Z5231 u93 93) u117 117),Z1128,Z1128⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5658 u51 51) u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3428,Z6620,Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z4691 u127 127),Z555,Z555⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5346,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5750 u102 102),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3690,(R Z6791 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z725 7),Z4840,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1633 92),(R Z5451 u27 27),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u126 Z2813 126),Z5996,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4026,(R Z6899 u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4195 u27 27),(R (R Z7018 u99 99) u108 108),(R u65 Z19 65)⟩,⟨Z799,Z4873,Z799,Z799⟩,⟨Z1718,(R (R Z5486 u27 27) u109 109),Z1718,Z1718⟩,⟨Z2885,Z6084,Z2885,Z2885⟩⟩,⟨⟨Z247,(R (R Z4405 u93 93) u117 117),(R Z7459 u116 116),Z247⟩,⟨(R u84 Z999 84),(R (R Z5007 u51 51) u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,(R (R Z5581 u93 93) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3302 126),Z6380,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4552 u102 102) u127 127),(R (R Z7851 u108 108) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5279,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2241 u99 99),(R Z5692 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3517,Z6714,Z3517,Z3517⟩⟩,⟨⟨Z602,Z4745,Z602,Z602⟩,⟨(R u92 Z1427 92),Z5383,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z5818 u51 51) u109 109),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3803,(R Z6827 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z35,Z4248,(R Z7152 u99 99),Z35⟩,⟨(R u65 Z843 65),(R (R Z4894 u51 51) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1791 u51 51),(R (R (R Z5505 u27 27) u117 117) u127 127),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R Z2930 u116 116),Z6160,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4450 u51 51),(R Z7601 u108 108),(R u7 Z304 7)⟩,⟨Z1047,(R Z5037 u51 51),Z1047,Z1047⟩,⟨(R u71 Z2023 71),(R Z5606 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z6460,Z3335,Z3335⟩⟩,⟨⟨(R u106 Z476 106),(R Z4620 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1213 84),(R (R Z5306 u51 51) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u46 Z2297 46),(R (R Z5720 u51 51) u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3589,Z6743,Z3589,Z3589⟩⟩,⟨⟨Z654,Z4792,Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),Z5415,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3861,(R Z6864 u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4294 u51 51),Z7227,(R u65 Z68 65)⟩,⟨(R u84 Z892 84),(R Z4951 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,(R (R Z5528 u93 93) u117 117),Z1833,Z1833⟩,⟨(R (R u121 Z2964 121) u122 122),Z6236,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4484 u109 109),(R (R Z7728 u108 108) u116 116),(R u71 Z329 71)⟩,⟨Z1108,(R (R Z5214 u27 27) u109 109),Z1108,Z1108⟩,⟨Z2076,(R Z5638 u51 51),Z2076,Z2076⟩,⟨Z3384,(R Z6528 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z529,(R (R Z4646 u109 109) u127 127),Z529,Z529⟩,⟨(R u57 Z1245 57),(R Z5325 u27 27),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2409,(R (R Z5737 u102 102) u127 127),Z2409,Z2409⟩,⟨Z3644,Z6763,Z3644,Z3644⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4818 u93 93) u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1579 u27 27),(R (R Z5435 u27 27) u109 109),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2678,(R (R Z5868 u51 51) u127 127),Z2678,Z2678⟩,⟨Z3988,Z6886,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4344 u27 27),(R Z7300 u99 99),(R Z165 u20 20)⟩,⟨(R (R Z938 u20 20) u27 27),Z4982,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1883,(R (R Z5554 u51 51) u93 93),Z1883,Z1883⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6304,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4524 u102 102) u109 109),(R Z7810 u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5239 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5673,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3443,(R Z6644 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z564,(R Z4702 u51 51),Z564,Z564⟩,⟨(R Z1339 u122 122),Z5354,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z5791 u51 51) u109 109),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3725,Z6800,Z3725,Z3725⟩⟩,⟨⟨Z770,(R Z4844 u51 51),Z770,Z770⟩,⟨(R u92 Z1643 92),(R (R Z5457 u27 27) u102 102),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2827,(R Z6016 u108 108),Z2827,Z2827⟩,⟨Z4038,Z6906,Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R (R Z7032 u108 108) u116 116),(R u65 Z23 65)⟩,⟨(R Z805 u79 79),(R Z4877 u109 109),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1741,(R (R Z5490 u27 27) u117 117),Z1741,Z1741⟩,⟨(R (R Z2900 u54 54) u64 64),Z6100,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z269,(R Z4416 u93 93),(R Z7483 u108 108),Z269⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5011 u102 102) u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1987 7),Z5591,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3306 126),Z6400,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4594,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,(R (R Z5287 u51 51) u109 109),Z1191,Z1191⟩,⟨Z2250,(R (R Z5698 u51 51) u117 117),Z2250,Z2250⟩,⟨Z3528,Z6719,Z3528,Z3528⟩⟩,⟨⟨Z615,Z4772,Z615,Z615⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5390 u109 109),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2535 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3821,(R Z6837 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4263,(R Z7167 u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z4923 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R (R Z5510 u93 93) u102 102),Z1821,Z1821⟩,⟨(R u57 Z2947 57),Z6180,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4458,(R (R Z7628 u108 108) u116 116),(R u7 Z311 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5046 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2042,Z5619,Z2042,Z2042⟩,⟨Z3352,Z6476,Z3352,Z3352⟩⟩,⟨⟨(R u106 Z482 106),(R Z4627 u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1220 84),(R Z5311 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2310,(R (R Z5725 u102 102) u109 109),Z2310,Z2310⟩,⟨Z3596,Z6748,Z3596,Z3596⟩⟩,⟨⟨(R u46 Z665 46),Z4797,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1544 126),(R (R (R Z5420 u27 27) u93 93) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5842 u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3866,(R Z6870 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4311 u127 127),(R Z7244 u108 108),Z88⟩,⟨Z899,(R (R Z4958 u27 27) u109 109),Z899,Z899⟩,⟨Z1837,(R (R Z5533 u93 93) u102 102),Z1837,Z1837⟩,⟨(R u57 Z3030 57),Z6252,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4493 u51 51),(R Z7779 u99 99),(R u7 Z335 7)⟩,⟨Z1116,(R Z5219 u27 27),Z1116,Z1116⟩,⟨(R Z2080 u102 102),(R (R Z5643 u51 51) u117 117),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3390,Z6580,Z3390,Z3390⟩⟩,⟨⟨(R Z544 u79 79),(R Z4656 u51 51),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 Z1271 121),(R Z5334 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2417,(R Z5741 u102 102),Z2417,Z2417⟩,⟨Z3651,(R Z6772 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4822 u93 93) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5439 u27 27) u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2691 u20 20) u51 51),Z5960,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,⟨Z4002,Z6890,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4354 u27 27) u117 117),Z7309,(R u84 Z186 84)⟩,⟨(R (R Z943 u27 27) u51 51),(R Z4990 u127 127),(R (R Z943 u27 27) u51 51),(R (R Z943 u27 27) u51 51)⟩,⟨Z1894,(R (R (R Z5561 u51 51) u93 93) u109 109),Z1894,Z1894⟩,⟨(R u126 Z3195 126),(R Z6324 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4532 u102 102),(R (R Z7823 u99 99) u108 108),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),(R Z5253 u51 51),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5677,Z2194,Z2194⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩,⟨⟨Z573,(R (R Z4708 u51 51) u127 127),Z573,Z573⟩,⟨(R u92 Z1373 92),Z5361,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2459,(R (R Z5795 u109 109) u127 127),Z2459,Z2459⟩,⟨Z3754,Z6805,Z3754,Z3754⟩⟩,⟨⟨Z774,(R Z4850 u102 102),Z774,Z774⟩,⟨Z1656,(R (R Z5461 u27 27) u102 102),Z1656,Z1656⟩,⟨(R Z2848 u51 51),Z6032,(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨Z4056,(R Z6925 u99 99),Z4056,Z4056⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35670 ok35670)
