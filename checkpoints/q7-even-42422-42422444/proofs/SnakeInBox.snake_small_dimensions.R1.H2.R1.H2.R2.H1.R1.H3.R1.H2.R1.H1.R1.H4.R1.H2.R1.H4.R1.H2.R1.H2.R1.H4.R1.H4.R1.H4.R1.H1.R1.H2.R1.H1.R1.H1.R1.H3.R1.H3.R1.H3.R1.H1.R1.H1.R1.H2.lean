import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32980 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810731499300257799) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 7895981168451274506268) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1080969471202115648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16108085478) (lf 7453376393276635529224) (lf 16108085478) (lf 16108085478))) (node (node (lf 106507) (lf 12080734260) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 94565114003500) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623812) (lf 1117010363385987158) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147497) (lf 7010456384819777716246) (lf 8121147497) (lf 8121147497))) (node (node (lf 12013723795) (lf 1116998270033264704) (lf 12013723795) (lf 12013723795)) (node (lf 12148162724) (lf 9150449850652492824628) (lf 12148162724) (lf 12148162724)) (node (lf 50033349713947) (lf 1130500273425743892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 7453340383171314171946) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 9150539923744552026166) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 1130507971886301232) (lf 131407277777095) (lf 131407277777095)) (lf 3424599))) (node (node (node (lf 1335429) (lf 83572212580376) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 9150404801462079504412) (lf 11611185285) (lf 11611185285)) (node (lf 12249124497688531337228) (lf 14227947604) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074449) (lf 7453151215494289850380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81000834017446539126980612) (lf 864791193073483830) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 11543593004) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 1080990361923174502) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986864191) (lf 8191246163922941165590) (lf 7986864191) (lf 7986864191))) (node (node (lf 117110136283283) (lf 16644137080) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 963869282344288308) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1130517865746268182) (lf 6510338135) (lf 6510338135)) (node (lf 3522861) (lf 8560289153779092930622) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 7896017195049270280216) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953567408) (lf 954868679756480570) (lf 12953567408) (lf 12953567408)) (node (lf 197919610052710) (lf 1130512371275055172) (lf 197919610052710) (lf 197919610052710)) (lf 3228009))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 2483101701) (lf 2483101701)) (node (lf 11879637129) (lf 8855401011470265925660) (lf 11879637129) (lf 11879637129)) (node (lf 7449747535) (lf 136354475212896) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7010528436916257636364) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 1116992772475125814) (lf 647215) (lf 647215)) (node (lf 11216124826914795126800) (lf 1080958476085968940) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061472918) (lf 1130485978969063432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3482023) (lf 7969849208440028119066) (lf 3482023) (lf 3482023))) (node (node (lf 30238650343447) (lf 1117009265149542484) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120705049) (lf 100062672142390) (lf 8120705049) (lf 8120705049)) (node (lf 15101321437) (lf 1130525562596212762) (lf 15101321437) (lf 15101321437)) (lf 3473723)) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1080980466318344250) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801099) (lf 1130531063778312272) (lf 61030076801099) (lf 61030076801099)) (lf 3482023))) (node (node (node (lf 319495) (lf 954857688062918700) (lf 319495) (lf 319495)) (node (lf 32438747488291) (lf 8855247897879028072492) (lf 32438747488291) (lf 32438747488291)) (node (lf 132506252353681) (lf 1035944469642133588) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7453178241490100633620) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 7114014731) (lf 1187977) (lf 1187977)) (node (lf 3959873587) (lf 12080070708) (lf 3959873587) (lf 3959873587)) (node (lf 136903762043093) (lf 1130488178260787212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260687) (lf 8781415882289246978086) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 9060565082) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124077) (lf 12214550582) (lf 4094124077) (lf 4094124077)) (node (lf 129757943185604) (lf 1130514568285077542) (lf 129757943185604) (lf 129757943185604)) (lf 3195211)) (node (node (lf 1335331) (lf 9150503878454858579992) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 12885770304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 7305604282303086018568) (lf 16175177901) (lf 16175177901)) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 819738704125280280) (lf 286727) (lf 286727)) (node (lf 1315075282931302404) (lf 6715425576528734748700) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112163810721930) (lf 1080969471202246720) (lf 112163810721930) (lf 112163810721930)) (node (lf 1974385) (lf 8191327221019652587528) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 963869285364187188) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651620) (lf 7527136367765052981292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510330671253) (lf 1080987063388209242) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712122600) (lf 7453232285785140805654) (lf 16712122600) (lf 16712122600))) (node (node (lf 7748434236364146507923) (lf 14362001415) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 12080332852) (lf 1499191) (lf 1499191)) (node (lf 1558295504352788506) (lf 1130514567077117972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 8781541985277836836906) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 94568200896536) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886466742) (lf 100062672404534) (lf 12886466742) (lf 12886466742)) (node (lf 131407143526567) (lf 1130522265537675312) (lf 131407143526567) (lf 131407143526567)) (lf 3391835))) (node (node (node (lf 1335431) (lf 83572212711448) (lf 1335431) (lf 1335431)) (node (lf 10847144907794593103878) (lf 7822284264148849655836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057660081) (lf 8559955859918876213260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6346382602072256233604) (lf 918834388870463542) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 918828889097732140) (lf 4228243499) (lf 4228243499)) (node (lf 119311441649815) (lf 137998105485324) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652350) (lf 6272640667264605274138) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117108257235077) (lf 112159515033676) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 1116991671688183860) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087583) (lf 1130493676758532122) (lf 6376087583) (lf 6376087583)) (node (lf 3309873) (lf 8191291226307494019142) (lf 3309873) (lf 3309873))) (node (node (lf 1279055281468375052) (lf 9150395792063801491480) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 5033746499) (lf 1116998268757737530) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 1130514570432561222) (lf 16712016103) (lf 16712016103)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 85771235835932) (lf 9463472261) (lf 9463472261)) (node (lf 15637815461) (lf 1116978477548781596) (lf 15637815461) (lf 15637815461)) (node (lf 6375989319) (lf 16107044970) (lf 6375989319) (lf 6375989319)) (node (lf 2056419) (lf 7969849200743446724620) (lf 2056419) (lf 2056419))) (node (node (lf 9664807046) (lf 1138746) (lf 9664807046) (lf 9664807046)) (node (lf 16174686381) (lf 7084369478396991160372) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 1130496974085505032) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 8781559990880253329434) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 1008923973604081750) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399019) (lf 7527136373262611120182) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305049) (lf 1130496975964553252) (lf 15101305049) (lf 15101305049)) (lf 3309887)) (node (node (lf 12953297041) (lf 117657945423896) (lf 12953297041) (lf 12953297041)) (node (lf 13758931139) (lf 131948912263226) (lf 13758931139) (lf 13758931139)) (node (lf 13355938164705535475754) (lf 1130531064717836382) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506547))) (node (node (node (lf 1368199) (lf 94567328858156) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 100067101294636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430928) (lf 1117009263874359380) (lf 131956429430928) (lf 131956429430928)) (node (lf 974935) (lf 7969759133148945661972) (lf 974935) (lf 974935))) (node (node (lf 1712273) (lf 12886007872) (lf 1712273) (lf 1712273)) (node (lf 12148170915) (lf 1035926877187293236) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043033) (lf 1130500272888872972) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162391) (lf 8781505954281794551846) (lf 3162391) (lf 3162391))) (node (node (lf 5972893719) (lf 1117015861950873696) (lf 5972893719) (lf 5972893719)) (node (lf 4362575901) (lf 131953610063926) (lf 4362575901) (lf 4362575901)) (node (lf 129757942939812) (lf 1130531060959739942) (lf 129757942939812) (lf 129757942939812)) (lf 3457357)) (node (node (lf 3422871587) (lf 83569997987864) (lf 3422871587) (lf 3422871587)) (node (lf 126458200121478) (lf 918839884214009920) (lf 126458200121478) (lf 126458200121478)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 864774700667502616) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 8855247889082935050268) (lf 12148056227) (lf 12148056227)) (node (lf 59928820162635) (lf 117661435084876) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856716849) (lf 5682263784414951669772) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 24740152582149) (lf 1008905281906409524) (lf 24740152582149) (lf 24740152582149)) (node (lf 95119232770189) (lf 8855301941074556616748) (lf 95119232770189) (lf 95119232770189)) (node (lf 990909030104334484) (lf 1117019159478976602) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958525) (lf 7010528442413815775254) (lf 958525) (lf 958525))) (node (node (lf 46732801155093) (lf 15033491552) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691307031) (lf 131953475846196) (lf 3691307031) (lf 3691307031)) (node (lf 14832804045) (lf 1130488178931875862) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 8781623050071129653290) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 774702705905336344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564854) (lf 1008906379203444790) (lf 1564854) (lf 1564854)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 123155772080156) (lf 12282290339) (lf 12282290339)) (node (lf 121509793800333) (lf 136353804124246) (lf 121509793800333) (lf 121509793800333)) (node (lf 1085498367919390896) (lf 7453160222693544607756) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7527046286980775231620) (lf 963870385144250422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8855401020266358947884) (lf 7449600047) (lf 7449600047)) (node (lf 135804653068487) (lf 138000521404464) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 8560036932408750424090) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 963886877818667092) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691421721) (lf 1116991671688314932) (lf 3691421721) (lf 3691421721)) (node (lf 15034212566) (lf 1130500273828397082) (lf 15034212566) (lf 15034212566)) (node (lf 3522869) (lf 8191327257303536304202) (lf 3522869) (lf 3522869))) (node (node (lf 10537312397) (lf 8264961083723387158552) (lf 10537312397) (lf 10537312397)) (node (lf 13356277955) (lf 15033172026) (lf 13356277955) (lf 13356277955)) (node (lf 16712016103) (lf 1130534361642156102) (lf 16712016103) (lf 16712016103)) (lf 3244399))) (node (node (node (lf 10000375941) (lf 810742500255236140) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342116) (lf 98967589650476) (lf 127555161342116) (lf 127555161342116)) (node (lf 62128917192781) (lf 9150539935839179931724) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859763) (lf 8781623033578455236620) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 117656804573242) (lf 5435957261) (lf 5435957261)) (node (lf 12953460881) (lf 7896026217641687826484) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882073) (lf 1130514566271811592) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 117657073172566) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638576050203) (lf 8265006136212335362102) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 1130514568150859812) (lf 1859683) (lf 1859683)) (lf 3178821)) (node (node (lf 15100747921) (lf 10201415704) (lf 15100747921) (lf 15100747921)) (node (lf 13758931077) (lf 131948912394298) (lf 13758931077) (lf 13758931077)) (node (lf 7584194667) (lf 7010393326728413020168) (lf 7584194667) (lf 7584194667)) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 1116987274916986924) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11544125578) (lf 8855256905078282829868) (lf 11544125578) (lf 11544125578)) (node (lf 6107619411) (lf 1117010363385856086) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7969885233938512265236) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 963875882433953856) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 105565196386356) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930329) (lf 1130514566540247052) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293463) (lf 8191291208715307974694) (lf 3293463) (lf 3293463))) (node (node (lf 5972893705) (lf 1080990363735162982) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 918834386655871030) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 1130507971483648042) (lf 57731273252903) (lf 57731273252903)) (lf 3244369)) (node (node (lf 11208532131) (lf 1080947480969691160) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 8855392024062220468288) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 7010528434717234380808) (lf 7584211023) (lf 7584211023)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954846693215076376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1482917) (lf 100066027552796) (lf 1482917) (lf 1482917)) (node (lf 44535388872717) (lf 136353133035596) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 6493920523659648335884) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 42333143932933) (lf 1116991672695062580) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 117659287601196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106488855) (lf 1035951066711900256) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056413) (lf 7453340372176197894166) (lf 2056413) (lf 2056413))) (node (node (lf 86321931657363) (lf 1138794) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015642841255) (lf 9150503893848021368884) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1130500273559961622) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7969903271426765963326) (lf 3244331) (lf 3244331))) (node (node (lf 10470252682) (lf 7084360455804573614104) (lf 10470252682) (lf 10470252682)) (node (lf 4362592305) (lf 1080963973644107830) (lf 4362592305) (lf 4362592305)) (node (lf 9076843046387410583718) (lf 1130522266477199422) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 8855392004271011168284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898083468) (lf 16643981402) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 8781343810401557757964) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 1035927979182309430) (lf 647185) (lf 647185)) (node (lf 62125695672337) (lf 1080958476085837868) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 138003608412254) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 7969759136447480545306) (lf 3260675) (lf 3260675))) (node (node (lf 7822230218758660702340) (lf 116557561544788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120623129) (lf 954863182198292534) (lf 8120623129) (lf 8120623129)) (node (lf 1585320401457315920) (lf 1130512368456482842) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309881) (lf 8781650092559614853200) (lf 3309881) (lf 3309881))) (node (node (lf 4228112411) (lf 10201022488) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 16643981370) (lf 13624729795) (lf 13624729795)) (node (lf 16712081641) (lf 1130531063375659082) (lf 16712081641) (lf 16712081641)) (lf 3375473))) (node (node (node (lf 13221666949) (lf 864785690750451719) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 810742496966901804) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1117004865827848268) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 958549) (lf 7969669061156398088212) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 126452897726522) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564863632) (lf 819754095341912116) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769369) (lf 1130534357481406472) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 8781623046772594769956) (lf 3293453) (lf 3293453))) (node (node (lf 963853893275631750) (lf 123154631229530) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11584834534455803985946) (lf 9150449851752004452406) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1859747) (lf 1130496976098770982) (lf 1859747) (lf 1859747)) (lf 3260743)) (node (node (lf 123155772539024) (lf 7896125281440327368728) (lf 123155772539024) (lf 123155772539024)) (node (lf 12027664488512300269574) (lf 117660629778496) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584194605) (lf 7453160220494521352200) (lf 7584194605) (lf 7584194605)) (lf 3187075))) (node (node (node (lf 10268778629) (lf 98965375107124) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 918828887084318764) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 9150593984532266614870) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 8191327227616722354196) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1035933476740448320) (lf 10134659219) (lf 10134659219)) (node (lf 4094074901) (lf 8265006135112823734324) (lf 4094074901) (lf 4094074901)) (node (lf 1117015867454570648) (lf 1130485979774369812) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3277083) (lf 7010555475006696325162) (lf 3277083) (lf 3277083))) (node (node (lf 10268876937) (lf 136348770959466) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 8265096208204882935862) (lf 4362592311) (lf 4362592311)) (node (lf 65428391780391) (lf 1130522265135022122) (lf 65428391780391) (lf 65428391780391)) (lf 3424597)) (node (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 8486466149786613104704) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960495) (lf 7453340364479616499720) (lf 7449960495) (lf 7449960495)) (lf 105562444922887))))) (node (node (node (node (node (lf 155653) (lf 810731504870522904) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8486276978811053899804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13691871426) (lf 1116998268757950528) (lf 13691871426) (lf 13691871426)) (node (lf 1966319) (lf 8191246156226359771144) (lf 1966319) (lf 1966319))) (node (node (lf 221195) (lf 918833289358835764) (lf 221195) (lf 221195)) (node (lf 59926403964941) (lf 1080958476085575724) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308436063486623764) (lf 9150666042126304673878) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121147481) (lf 7969687076654419230742) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161207443) (lf 13691347020) (lf 14161207443) (lf 14161207443)) (node (lf 12148162708) (lf 112162266251316) (lf 12148162708) (lf 12148162708)) (node (lf 1558297154224275530) (lf 855765300913094676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 7969849217236121141290) (lf 3522845) (lf 3522845))) (node (node (lf 32437673631771) (lf 8855139800492854706200) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 963870381855916086) (lf 4228341807) (lf 4228341807)) (node (lf 131407277777063) (lf 1130512369932877872) (lf 131407277777063) (lf 131407277777063)) (lf 3490135))) (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 10469457948) (lf 12148056197) (lf 12148056197)) (node (lf 114912724082885) (lf 131955623329876) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 7674512144379207122956) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81000834017453136398098442) (lf 864791193341919286) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 131952938975276) (lf 4228259887) (lf 4228259887)) (node (lf 122610110881991) (lf 1117019159479009382) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986733119) (lf 8191291199919214952470) (lf 7986733119) (lf 7986733119))) (node (node (lf 99516339658901) (lf 954875280517398604) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 8486466143189543338036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001951) (lf 1130522263792844822) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178801) (lf 8781650082664010203198) (lf 3178801) (lf 3178801))) (node (node (lf 1279055281468424212) (lf 810731501850624024) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1597507) (lf 105559156588602) (lf 1597507) (lf 1597507)) (node (lf 1621361844068098150) (lf 1130517868833275972) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 4630585349) (lf 4630585349)) (node (lf 15637815463) (lf 1035913683316555804) (lf 15637815463) (lf 15637815463)) (node (lf 5302214727) (lf 15435907174) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 7453250294686092181516) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 105557411708935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 1116987273641803820) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798001593970114710) (lf 1130488177992351752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 8191210137324945391642) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 117656804606038) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271735988248) (lf 1080963973643714614) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 123710025179345) (lf 1130531060154433562) (lf 123710025179345) (lf 123710025179345)) (lf 3506491)) (node (node (lf 10537345169) (lf 9150449835259330035736) (lf 10537345169) (lf 10537345169)) (node (lf 1613893) (lf 1117010363385823290) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 1071971068376105040) (lf 61030076604459) (lf 61030076604459)) (lf 3359091))) (node (node (node (lf 581639) (lf 954857688331354156) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 9150395803058917769260) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429430988) (lf 8855473099850629562452) (lf 131956429430988) (lf 131956429430988)) (node (lf 8121147479) (lf 7969687075554907602964) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456905) (lf 9329000506) (lf 11879456905) (lf 11879456905)) (node (lf 3959840803) (lf 918833285130829876) (lf 3959840803) (lf 3959840803)) (node (lf 119311441764505) (lf 1130493675819008012) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293455) (lf 7453340380972290916390) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 9329000538) (lf 1677910037) (lf 1677910037)) (node (lf 4094124061) (lf 123157516910646) (lf 4094124061) (lf 4094124061)) (node (lf 129757943185572) (lf 1130517866820010022) (lf 129757943185572) (lf 129757943185572)) (lf 3244363)) (node (node (lf 2617548835) (lf 8855392002071987912728) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 131954281152576) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941709) (lf 7969687068957837836296) (lf 1941709) (lf 1941709)) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 819738704393715736) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 810733698726395932) (lf 11611185315) (lf 11611185315)) (node (lf 13624688778) (lf 1116998268758081600) (lf 13624688778) (lf 13624688778)) (node (lf 62129856946225) (lf 8781623031379431981064) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269899) (lf 963869285632622644) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 7822284272944942678060) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217476) (lf 1117015860944044122) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712122584) (lf 8191102048734865047574) (lf 16712122584) (lf 16712122584))) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 4228309043) (lf 123157382692916) (lf 4228309043) (lf 4228309043)) (node (lf 15101305045) (lf 1130517865612050452) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 7969903260431649685546) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 7527046284777389129752) (lf 50031738707987) (lf 50031738707987)) (node (lf 12886466742) (lf 1080963973643976758) (lf 12886466742) (lf 12886466742)) (node (lf 127008828350631) (lf 1130525564072607792) (lf 127008828350631) (lf 127008828350631)) (lf 3440987))) (node (node (node (lf 1597575) (lf 1080947482781679640) (lf 1597575) (lf 1597575)) (node (lf 10847144912192639614982) (lf 9150449837458353291292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301381) (lf 126458199326806) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789224625) (lf 8781316788803793485836) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7526974222789667537028) (lf 954863185621057590) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8855355984270085161004) (lf 7449468971) (lf 7449468971)) (node (lf 122609976631495) (lf 137999045009434) (lf 122609976631495) (lf 122609976631495)) (node (lf 210014640521278) (lf 7010510430214329516058) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 117110136316053) (lf 1080976070084001868) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220062870) (lf 8855446060660679245876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15034212566) (lf 1130494776270176282) (lf 15034212566) (lf 15034212566)) (node (lf 3326257) (lf 8191327255104513048646) (lf 3326257) (lf 3326257))) (node (node (lf 10537361557) (lf 7084369463003828371480) (lf 10537361557) (lf 10537361557)) (node (lf 5570617411) (lf 14227767354) (lf 5570617411) (lf 5570617411)) (node (lf 1908967) (lf 1130517868967493702) (lf 1908967) (lf 1908967)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 85771235967004) (lf 10000343173) (lf 10000343173)) (node (lf 15637717129) (lf 6715425585324827770924) (lf 15637717129) (lf 15637717129)) (node (lf 7449731143) (lf 16643981418) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 8191210129628363997196) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 112159514787898) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 100067638165556) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603545) (lf 1130500272620437512) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 8191327230915257237530) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 1035945571099918422) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638710399003) (lf 7822284278442500816950) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305041) (lf 1130500274499485732) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 15100780689) (lf 10201284632) (lf 15100780689) (lf 15100780689)) (node (lf 14295802051) (lf 136347495645242) (lf 14295802051) (lf 14295802051)) (node (lf 13355938164705535279146) (lf 1130534363252768862) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3252619))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 1630343) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 7527091331768779194412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 1035945568885227606) (lf 1728595) (lf 1728595)) (node (lf 974903) (lf 7969786154746709934100) (lf 974903) (lf 974903))) (node (node (lf 14027202705) (lf 12886040640) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 98963160514612) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 855760902866583564) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543))) (node (node (lf 1677893641) (lf 1117015862219309152) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 136351656640566) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 6644097059) (lf 1080947480969560088) (lf 6644097059) (lf 6644097059)) (node (lf 1035945575395639430) (lf 8855355995265201438784) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929895) (lf 7453232278088559411208) (lf 62129856929895) (lf 62129856929895)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 9150395794262824747036) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921869) (lf 126457528238156) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722695761) (lf 6051198665889813790732) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957921293) (lf 1035926879670681652) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 9150449846254446313516) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573102740) (lf 131948912394330) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 892989) (lf 7453250300183650320406) (lf 892989) (lf 892989))) (node (node (lf 46731190509573) (lf 15033524320) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 136351522422836) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1130493676490096662) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 8191327243009885143088) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957988797898440714) (lf 9150359763266782461976) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 9150593966940080570422) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 1130512370872401982) (lf 135805189808295) (lf 135805189808295)) (lf 3375457))) (node (node (node (lf 1335443) (lf 810733703893778460) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 126454307012636) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 15033172058) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1085497268139327664) (lf 6272586616372495335436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 139271) (lf 100064886997046) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 138001460928574) (lf 122609976533143) (lf 122609976533143)) (node (lf 3219847) (lf 6494019610548032061466) (lf 3219847) (lf 3219847))) (node (node (lf 6641530511650192507012) (lf 1008922873824018516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120623157) (lf 9150666023434607001652) (lf 8120623157) (lf 8120623157)) (node (lf 1827030) (lf 855768599447978010) (lf 1827030) (lf 1827030)) (node (lf 3424567) (lf 8781623067663315697738) (lf 3424567) (lf 3424567))) (node (node (lf 14832345237) (lf 819738702179123224) (lf 14832345237) (lf 14832345237)) (node (lf 13624713411) (lf 15435874362) (lf 13624713411) (lf 13624713411)) (node (lf 16712081641) (lf 1130517869235929162) (lf 16712081641) (lf 16712081641)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 11074117765) (lf 11074117765)) (node (lf 127554490237064) (lf 7527082324569524437036) (lf 127554490237064) (lf 127554490237064)) (node (lf 12396644407632502292496) (lf 8855401037858544992332) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1728691) (lf 5682272796012252938260) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 117657073008698) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 819754094268170292) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1130517864806744072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7969849213937586257956) (lf 3195149) (lf 3195149))) (node (node (lf 118209782161559) (lf 1080981567373705302) (lf 118209782161559) (lf 118209782161559)) (node (lf 32439015923739) (lf 8486367065097252634678) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1130517866685792292) (lf 7181492323) (lf 7181492323)) (lf 3195205)) (node (node (lf 15101075609) (lf 131951596797976) (lf 15101075609) (lf 15101075609)) (node (lf 14295801989) (lf 136347495776314) (lf 14295801989) (lf 14295801989)) (node (lf 7315742797) (lf 5534689829625983565832) (lf 7315742797) (lf 7315742797)) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 819754097288069172) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 94569476931722) (lf 9150404810258172526636) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430150867) (lf 8486511197877514797142) (lf 14430150867) (lf 14430150867)) (node (lf 16712130791) (lf 8191246162823429537812) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 963875882702389312) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 1130517865075179532) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326231) (lf 8191327237512327004198) (lf 3326231) (lf 3326231))) (node (node (lf 10268893333) (lf 1117019160754192486) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244535) (lf 8855355989767643299894) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365607) (lf 1130512369530224682) (lf 61029808365607) (lf 61029808365607)) (lf 3342673)) (node (node (lf 11476967587) (lf 1116976278525526040) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 9150539929242110165056) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584210991) (lf 7305676339897124077576) (lf 7584210991) (lf 7584210991)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 963853892201398296) (lf 1106053) (lf 1106053)) (node (lf 1351813) (lf 7822239228152575868956) (lf 1351813) (lf 1351813)) (node (lf 12249124497688531386436) (lf 117661971955796) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 7010429357724455305228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 42334217805837) (lf 1116991672963498036) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 11543461932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 9150621011627589025888) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941725) (lf 8191210135125922136086) (lf 1941725) (lf 1941725))) (node (node (lf 99516071190675) (lf 16107233392) (lf 99516071190675) (lf 99516071190675)) (node (lf 100617327796375) (lf 8486457135990288580660) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 1130507970141470742) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 8560199081786545356862) (lf 3260715) (lf 3260715))) (node (node (lf 85772310036618) (lf 98966247473176) (lf 85772310036618) (lf 85772310036618)) (node (lf 4362575921) (lf 1116992771199942710) (lf 4362575921) (lf 4362575921)) (node (lf 9076870067985174806694) (lf 1130525565012131902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795))) (node (node (node (lf 1089541) (lf 85771235573788) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 9150539909450900865052) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 126458870415456) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 7010501415318493364236) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 100064887128118) (lf 385035) (lf 385035)) (node (lf 62126769446929) (lf 1116987273641672748) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 138004682154094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3285391) (lf 8781415875692177211418) (lf 3285391) (lf 3285391))) (node (node (lf 7822230220957683957892) (lf 1080980467862077524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362510361) (lf 100061598400566) (lf 4362510361) (lf 4362510361)) (node (lf 193520556818520) (lf 1130514567479771162) (lf 193520556818520) (lf 193520556818520)) (node (lf 3359035) (lf 8781695132953935151192) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 83568923983896) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 112156226453562) (lf 14161600707) (lf 14161600707)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (lf 3408241))) (node (node (node (lf 13221798021) (lf 864785695783780396) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 8264952087519248678956) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353741) (lf 9150666036628746534988) (lf 132506252353741) (lf 132506252353741)) (node (lf 958517) (lf 8191029990041315360788) (lf 958517) (lf 958517))) (node (node (lf 1187981) (lf 126453166161978) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 8855256909476329340980) (lf 1466419) (lf 1466419)) (node (lf 12691792317210438565912) (lf 666609718516678668) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3162383) (lf 7010528451209908797478) (lf 3162383) (lf 3162383))) (node (node (lf 963870386017198214) (lf 126452897726554) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11584825526706189451290) (lf 112162400469046) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15504007363) (lf 1130500274633703462) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 123158188490904) (lf 8486421091800106762264) (lf 123158188490904) (lf 123158188490904)) (node (lf 12027736546106338197510) (lf 12885639232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315497005) (lf 7969669054559328321544) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 10268844169) (lf 864790093561856052) (lf 10268844169) (lf 10268844169)) (node (lf 33538393350187) (lf 94564040261676) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 8855473100950141190230) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 8781623037976501747732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 105562445267008) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 8486367063997741006900) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454554264) (lf 1130488178797658132) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293467) (lf 7453277332776530870314) (lf 3293467) (lf 3293467))) (node (node (lf 14563877013) (lf 1117024658312331376) (lf 14563877013) (lf 14563877013)) (node (lf 4362592287) (lf 8486457137089800208438) (lf 4362592287) (lf 4362592287)) (node (lf 61029808136231) (lf 1130525563669954602) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 12013854883) (lf 7084324429206577840156) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 963875880487796800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7969849198544423469064) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136348770959367))))) (node (node (node (node (node (lf 286725) (lf 810731499300257803) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 9150593972437638709312) (lf 112163810721930) (lf 112163810721930)) (node (lf 16108085478) (lf 8781541966586139164680) (lf 16108085478) (lf 16108085478))) (node (node (lf 352267) (lf 954862086109429812) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1116987273641410604) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 1035951066443415642) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121032793) (lf 8191048005539336503318) (lf 8121032793) (lf 8121032793))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 99517749035156) (lf 116560312827956) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224275482) (lf 1130507970007253012) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 8560145027595900534826) (lf 3195173) (lf 3195173))) (node (node (lf 50029725442067) (lf 9150287705672744402968) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 8486466144289054965814) (lf 4228341791) (lf 4228341791)) (node (lf 128108608413863) (lf 1130514568956166192) (lf 128108608413863) (lf 128108608413863)) (lf 3277145))) (node (node (node (lf 1138823) (lf 1008889888743620632) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 954848888547131420) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 136353669906516) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 7969660049559096819724) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112711552835717) (lf 12214919222) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 135804653084887) (lf 9150666050922397696102) (lf 135804653084887) (lf 135804653084887)) (node (lf 7449862207) (lf 8191327228716233981974) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525703317) (lf 112159514902604) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 8855401024664405458996) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 1130525562327777302) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 8781695118660283990078) (lf 3211569) (lf 3211569))) (node (node (lf 1279055281468424204) (lf 810731502924365848) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4765294659) (lf 105560230330426) (lf 4765294659) (lf 4765294659)) (node (lf 197920146980969) (lf 1130525565414785092) (lf 197920146980969) (lf 197920146980969)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 1409392645) (lf 1409392645)) (node (lf 15637733513) (lf 8855473069064303984668) (lf 15637733513) (lf 15637733513)) (node (lf 6375989323) (lf 131956831289446) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 7010555458514021908492) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 105562444922938) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 9150666019036560490540) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1777753) (lf 1130493675550572552) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7969885237237047148570) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 117657073041494) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1405189058732671000) (lf 1116992771199549494) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 15101321433) (lf 1130534358689366042) (lf 15101321433) (lf 15101321433)) (lf 3522875)) (node (node (lf 12953297049) (lf 112160387203096) (lf 12953297049) (lf 12953297049)) (node (lf 1459208065340948484) (lf 126450683035706) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 58830516477995) (lf 1130534362313244752) (lf 58830516477995) (lf 58830516477995)) (lf 3391859))) (node (node (node (lf 1122439) (lf 963864887317676076) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 819749694074175532) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159329734800) (lf 9150621005030519259220) (lf 123159329734800) (lf 123159329734800)) (node (lf 8121147447) (lf 8781343814799604269076) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940553) (lf 131950724382778) (lf 14026940553) (lf 14026940553)) (node (lf 3959840787) (lf 98962086772788) (lf 3959840787) (lf 3959840787)) (node (lf 136904298930391) (lf 1130494775330652172) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326223) (lf 8191210143922015158310) (lf 3326223) (lf 3326223))) (node (node (lf 1677910025) (lf 131950724382810) (lf 1677910025) (lf 1677910025)) (node (lf 4362575925) (lf 126456051843126) (lf 4362575925) (lf 4362575925)) (node (lf 127558517031076) (lf 1130522264866586662) (lf 127558517031076) (lf 127558517031076)) (lf 3260747)) (node (node (lf 2885984291) (lf 9150539907251877609496) (lf 2885984291) (lf 2885984291)) (node (lf 117661100425350) (lf 136352327729216) (lf 117661100425350) (lf 117661100425350)) (node (lf 1941677) (lf 8781343808202534502408) (lf 1941677) (lf 1941677)) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 83571943882776) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 7084360458003596869660) (lf 1351843) (lf 1351843)) (node (lf 1679437) (lf 9150666030031676768320) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 8560289124092278980616) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1400971) (lf 98965106933812) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 864785692495446060) (lf 97318390292645) (lf 97318390292645)) (node (lf 990910679573217428) (lf 126450951569498) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905708339416) (lf 8560036930209727168534) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 29139004497941) (lf 14362001419) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309031) (lf 126455917625396) (lf 4228309031) (lf 4228309031)) (node (lf 15101305037) (lf 1130525562193559572) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 8781587021274110623786) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 7822194189957278826520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1573055) (lf 1116992771199811638) (lf 1573055) (lf 1573055)) (node (lf 135805726941383) (lf 1130531061630828592) (lf 135805726941383) (lf 135805726941383)) (lf 3473755))) (node (node (node (lf 1204363) (lf 1116976279532273688) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 116558702215196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130306155323589) (lf 14362165334) (lf 130306155323589) (lf 130306155323589)) (node (lf 1085498367919587536) (lf 5682272791614206427148) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7527046280383705464964) (lf 954863185889493046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 954857686116761644) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631447) (lf 137999716098084) (lf 122609976631447) (lf 122609976631447)) (node (lf 210014103650366) (lf 7969741122048971030554) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117108525670533) (lf 1117004867103031372) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034212566) (lf 765696606900404250) (lf 15034212566) (lf 15034212566)) (node (lf 3391797) (lf 8560289158177139441734) (lf 3391797) (lf 3391797))) (node (node (lf 10537361549) (lf 100065759117336) (lf 10537361549) (lf 10537361549)) (node (lf 5570650179) (lf 14362001466) (lf 5570650179) (lf 5570650179)) (node (lf 136905372803303) (lf 1130525565549002822) (lf 136905372803303) (lf 136905372803303)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 1080949681804935196) (lf 11074084997) (lf 11074084997)) (node (lf 15637815433) (lf 810742494819418156) (lf 15637815433) (lf 15637815433)) (node (lf 7449862223) (lf 136355548954736) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 7969903243938975268876) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 116557292929082) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 7527091336166825705524) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 1130507969201946632) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 8781623041275036631066) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 1035945568885194763) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33539064422427) (lf 7896071254737473241142) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272273) (lf 1130507971080994852) (lf 15101272273) (lf 15101272273)) (lf 3522881)) (node (node (lf 15101075613) (lf 123155503644696) (lf 15101075613) (lf 15101075613)) (node (lf 14295867589) (lf 126450951569466) (lf 14295867589) (lf 14295867589)) (node (lf 13355929156955920744490) (lf 1130534363923857512) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375481))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 7822239236948668891180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5839167571) (lf 117654858448982) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7453340371076686266388) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 918839886428602432) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1080962874132086836) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 1130507969470382092) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227927) (lf 8191246172719034187814) (lf 3227927) (lf 3227927))) (node (node (lf 48929945329673) (lf 126450951569415) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 918834385582129206) (lf 4094074909) (lf 4094074909)) (node (lf 61029942616135) (lf 1130500274902138922) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 3422904355) (lf 1116976278525394968) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 8191102041038283653128) (lf 7584211051) (lf 7584211051)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 10201686040) (lf 548883) (lf 548883)) (node (lf 1417381) (lf 819740897981153308) (lf 1417381) (lf 1417381)) (node (lf 42336231399437) (lf 13691076684) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 6124985642184786214924) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217707533) (lf 98965375500340) (lf 42334217707533) (lf 42334217707533)) (node (lf 792728653582860428) (lf 112161729380396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 208914994790460) (lf 7969759134248457289750) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 918833287144243252) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 1130494776001740822) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 8781623053369664536624) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897410068490) (lf 6715425574329711493144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592317) (lf 1035927976967716918) (lf 4362592317) (lf 4362592317)) (node (lf 9076870068535266394310) (lf 1130514569895690302) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225))) (node (node (node (lf 1597587) (lf 810733704162213916) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 131951865233436) (lf 15503646887) (lf 15503646887)) (node (lf 8707854109071898132620) (lf 15435874394) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 7010456379322219577356) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 1008906381418037302) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 1035922479141044268) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804653068439) (lf 138001997799494) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227907) (lf 7010528444612839030810) (lf 3227907) (lf 3227907))) (node (node (lf 7822122132367603810436) (lf 1008922874092453972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362526745) (lf 864791188308705334) (lf 4362526745) (lf 4362526745)) (node (lf 1843297) (lf 1130507970409906202) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 8191327260602071187536) (lf 3178809) (lf 3178809))) (node (node (lf 990878240020267148) (lf 9150404799263056248856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 868410) (lf 14161584323) (lf 14161584323)) (node (lf 1974505) (lf 1130522267282505802) (lf 1974505) (lf 1974505)) (lf 3309935))) (node (node (node (lf 13221601413) (lf 94561892663303) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342088) (lf 7822230229749414133804) (lf 127555161342088) (lf 127555161342088)) (node (lf 12396716465226540220432) (lf 1035940071595622476) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1126035161941164210) (lf 6272568606372032331796) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 5435957257) (lf 9060433978) (lf 5435957257) (lf 5435957257)) (node (lf 16174686353) (lf 8264961099116549947444) (lf 16174686353) (lf 16174686353)) (node (lf 53332287332377) (lf 1130522262853320712) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244301) (lf 8781541981979301953572) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 1117010364392734806) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455804051498) (lf 864791191127326774) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1892579) (lf 1130525563267301412) (lf 1892579) (lf 1892579)) (lf 3162439)) (node (node (lf 15101075601) (lf 136349643374616) (lf 15101075601) (lf 15101075601)) (node (lf 954875284410613892) (lf 112163071557696) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742765) (lf 7969660047360073564168) (lf 7315742765) (lf 7315742765)) (lf 3473785))) (node (node (node (lf 1188963496369373188) (lf 819754097556504628) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11476942986) (lf 864785690750566444) (lf 11476942986) (lf 11476942986)) (node (lf 14295916739) (lf 1008923971389489238) (lf 14295916739) (lf 14295916739)) (node (lf 16712130775) (lf 7674755343157132083220) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 105562445135936) (lf 3422773267) (lf 3422773267)) (node (lf 3557187621) (lf 7822284277342989189172) (lf 3557187621) (lf 3557187621)) (node (lf 1008925627905638552) (lf 1130525561656688652) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3195163) (lf 8560289140584953397286) (lf 3195163) (lf 3195163))) (node (node (lf 10268893321) (lf 131948912394247) (lf 10268893321) (lf 10268893321)) (node (lf 35738356244527) (lf 9150503894947532996662) (lf 35738356244527) (lf 35738356244527)) (node (lf 56631493189671) (lf 1130514568553513002) (lf 56631493189671) (lf 56631493189671)) (lf 3375445)) (node (node (lf 12013838499) (lf 9150666008041444212760) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 963875879414054976) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 7010555456314998652936) (lf 7449960551) (lf 7449960551)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 963853892469833752) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 819740901202378780) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531386380) (lf 123159530176596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507192107241) (lf 7231790286609372577804) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 80999653353768227677749252) (lf 100059450884103) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 123156845821996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 1080987063388291168) (lf 52232641372183) (lf 52232641372183)) (node (lf 16779149532) (lf 8560145016600784257046) (lf 16779149532) (lf 16779149532))) (node (node (lf 117108257235091) (lf 16107266160) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642742935) (lf 8855392017465150701620) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338139) (lf 1130512368188047382) (lf 6510338139) (lf 6510338139)) (node (lf 3309867) (lf 8191327250706466537534) (lf 3309867) (lf 3309867))) (node (node (lf 10403070090) (lf 7527082313574408159256) (lf 10403070090) (lf 10403070090)) (node (lf 1441187619047702576) (lf 9150666024534118629430) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 1130531062570352702) (lf 1908841) (lf 1908841)) (lf 3408231))) (node (node (node (lf 872488965) (lf 864776899690758172) (lf 872488965) (lf 872488965)) (node (lf 11208532105) (lf 8265105201110486532124) (lf 11208532105) (lf 11208532105)) (node (lf 5436465223) (lf 15033253984) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 8781388846397831544844) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 1080963975456096310) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 1035922479409578028) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9076798002144061571222) (lf 1130480481410842632) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3318163) (lf 7305766421785276301338) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309060) (lf 1080980468130512980) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120705077) (lf 1008906378532044854) (lf 8120705077) (lf 8120705077)) (node (lf 193520556818512) (lf 1130517866014703642) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391803) (lf 8781695136252470034526) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 83569997725720) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 112157300195386) (lf 15235342531) (lf 15235342531)) (node (lf 61030211084331) (lf 1130522267685158992) (lf 61030211084331) (lf 61030211084331)) (lf 3441009))) (node (node (node (lf 73735) (lf 11543830572) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 8486313016404165951532) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085556881) (lf 8855401042256591503444) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 6272586620770541846548) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 7114014727) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 9150404814656219037748) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601495457816) (lf 1130484879725854732) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3211535) (lf 7305676356389798494246) (lf 3211535) (lf 3211535))) (node (node (lf 963870385950048390) (lf 126453166162010) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575931) (lf 116560447045686) (lf 4362575931) (lf 4362575931)) (node (lf 15235326117) (lf 1130507971215212582) (lf 15235326117) (lf 15235326117)) (lf 3342663)) (node (node (lf 123158188490896) (lf 918817893981454360) (lf 123158188490896) (lf 123158188490896)) (node (lf 12027736550504384708614) (lf 123158187999296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974509) (lf 8191029983444245594120) (lf 1974509) (lf 1974509)) (lf 3375485))) (node (node (node (lf 684626317392527492) (lf 864790093830291508) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 1008900880973905964) (lf 26941055131661) (lf 26941055131661)) (node (lf 963886882651390098) (lf 9150621006130030886998) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577650871) (lf 6125012669280108625942) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 1080969473014235200) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 864790091615698996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909905995) (lf 1130494775867523092) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391773) (lf 8781442906086034505770) (lf 3391773) (lf 3391773))) (node (node (lf 14563877001) (lf 6346382606463792283672) (lf 14563877001) (lf 14563877001)) (node (lf 34638576148527) (lf 954863183674900534) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798918) (lf 1130531061228175402) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539285)) (node (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8855401031261475225664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16108085478) (lf 8191210127429340741640) (lf 16108085478) (lf 16108085478)) (lf 702645114081869848))))) (node (node (node (node (node (lf 548869) (lf 810731505138958360) (lf 548869) (lf 548869)) (node (lf 10773132750418740527108) (lf 8855211860285916020764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13691871370) (lf 8855473088855513284672) (lf 13691871370) (lf 13691871370)) (node (lf 1958118) (lf 8191291192222633558024) (lf 1958118) (lf 1958118))) (node (node (lf 614411) (lf 954862086377865268) (lf 614411) (lf 614411)) (node (lf 59926672416805) (lf 105564659515436) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486509076) (lf 123152416637018) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 13872496543863466164312) (lf 8781388851895389683734) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161240211) (lf 14228217940) (lf 14161240211) (lf 14161240211)) (node (lf 12148048020) (lf 117659824472116) (lf 12148048020) (lf 12148048020)) (node (lf 1558297154224209946) (lf 1130512368053829652) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 8781505956480817807402) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 6641602569237720039448) (lf 50031738724379) (lf 50031738724379)) (node (lf 96111964126363120197550110) (lf 9150548930943806783542) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526599) (lf 1130517867491098672) (lf 131407143526599) (lf 131407143526599)) (lf 3359067))) (node (node (node (lf 1204359) (lf 1035911486507892760) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 105563585773596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 14362034262) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057856721) (lf 8191020978444014092300) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 112711552966797) (lf 12214951990) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 7822338316140471222316) (lf 3154468903) (lf 3154468903)) (node (lf 122610110881943) (lf 1117024657037197418) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652382) (lf 8560289131788860375062) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516071190661) (lf 1035940073810214988) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974220161174) (lf 98963160776756) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376087639) (lf 1130534358420930582) (lf 6376087639) (lf 6376087639)) (node (lf 3244337) (lf 8781560015069509140550) (lf 3244337) (lf 3244337))) (node (node (lf 10478020865789331144716) (lf 8855247886883911794712) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033730115) (lf 1080969471201902650) (lf 5033730115) (lf 5033730115)) (node (lf 16175145191) (lf 1130534361507938372) (lf 16175145191) (lf 16175145191)) (lf 3359083))) (node (node (node (lf 2483134469) (lf 963856091224653852) (lf 2483134469) (lf 2483134469)) (node (lf 11879620745) (lf 9150620974244193681436) (lf 11879620745) (lf 11879620745)) (node (lf 7449731147) (lf 136354877866086) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 7453340366678639755276) (lf 2023603) (lf 2023603))) (node (node (lf 1187975) (lf 1105978) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 819754092120686644) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 1130494775062216712) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 7969903251635556663322) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 1008923973335646294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1405189058732654616) (lf 105565330604086) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 15101321425) (lf 1130494776941264932) (lf 15101321425) (lf 15101321425)) (lf 3211583)) (node (node (lf 15100780697) (lf 116558433779736) (lf 15100780697) (lf 15100780697)) (node (lf 117111747289283) (lf 7114276922) (lf 117111747289283) (lf 117111747289283)) (node (lf 13355938164705535475786) (lf 1130534362850115672) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424627))) (node (node (node (lf 1237127) (lf 963864887586111532) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 7084369473998944649260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131955422757008) (lf 1080980466318524500) (lf 131955422757008) (lf 131955422757008)) (node (lf 974951) (lf 8781397857995132813332) (lf 974951) (lf 974951))) (node (node (lf 1450129) (lf 136348770959418) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 1008905279020417076) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509721) (lf 1130496974353940492) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195157) (lf 8560145025396877279270) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 136348770959450) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 12214681654) (lf 4362575917) (lf 4362575917)) (node (lf 129757540286628) (lf 1130525563401519142) (lf 129757540286628) (lf 129757540286628)) (lf 3342667)) (node (node (lf 2886000675) (lf 963853890255241240) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 7822338327135587500096) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906480301) (lf 6272640657369000624136) (lf 15906480301) (lf 15906480301)) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 83572212318232) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 98966515908636) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 116561923440716) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 5534689831825006821388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1663115) (lf 98965375369268) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 864785693569187884) (lf 97318390292621) (lf 97318390292621)) (node (lf 972894631594852500) (lf 1080990361923141722) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712007896) (lf 6494019608349008805910) (lf 16712007896) (lf 16712007896))) (node (node (lf 46731190542357) (lf 1138778) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309015) (lf 12080463924) (lf 4228309015) (lf 4228309015)) (node (lf 15101304989) (lf 1130534358286712852) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 8191327239711350259754) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 774702704831594520) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886466742) (lf 8486511180285328752694) (lf 12886466742) (lf 12886466742)) (node (lf 135805726941351) (lf 1130534360165761072) (lf 135805726941351) (lf 135805726941351)) (lf 3490139))) (node (node (node (lf 1335435) (lf 1116976279800709144) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 117658213859356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724033677) (lf 131955757547606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1085498367919587504) (lf 6272568601973985820684) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7527046286980976582794) (lf 963870384875814966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8855392013067104190508) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 137999850315814) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 8191102050933888303130) (lf 3187075) (lf 3187075))) (node (node (lf 117110136348821) (lf 963886877550231636) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362526773) (lf 8855473082258443518004) (lf 4362526773) (lf 4362526773)) (node (lf 1835231) (lf 1130496975293464602) (lf 1835231) (lf 1835231)) (node (lf 3424565) (lf 8781650087062056714310) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 7822239225953552613400) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644392003) (lf 737338) (lf 6644392003) (lf 6644392003)) (node (lf 16175145191) (lf 1130531063107223622) (lf 16175145191) (lf 16175145191)) (lf 3539307))) (node (node (node (lf 13221568645) (lf 1116978478823964700) (lf 13221568645) (lf 13221568645)) (node (lf 96768164659336) (lf 7084360466799689891884) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712209) (lf 8855392030659290234956) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 8191327223218675843084) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 116557561364538) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 7822239241346715402292) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348761) (lf 1130512367248523272) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 7010528450110397169700) (lf 3326217) (lf 3326217))) (node (node (lf 100615582834835) (lf 1035945571368353878) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576115739) (lf 864791190053584950) (lf 34638576115739) (lf 34638576115739)) (node (lf 1013431976714764496) (lf 1130512369127571492) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567)) (node (node (lf 12953264273) (lf 126454038577176) (lf 12953264273) (lf 12953264273)) (node (lf 117111747289221) (lf 1080990361923141690) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 5460866824533992112136) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 9739988966106397196292) (lf 1080958477897957420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94569476931722) (lf 819749697295401004) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 1080981565830021206) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7969849205141493235732) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 954868683447631936) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1116991671687921716) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 1130512367516958732) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277079) (lf 8781559997477323096102) (lf 3277079) (lf 3277079))) (node (node (lf 5972893717) (lf 126453166194790) (lf 5972893717) (lf 5972893717)) (node (lf 4094009373) (lf 8265060179407863906358) (lf 4094009373) (lf 4094009373)) (node (lf 61029942616103) (lf 855777395541000234) (lf 61029942616103) (lf 61029942616103)) (lf 3211601)) (node (node (lf 6644129827) (lf 8855473066865280729112) (lf 6644129827) (lf 6644129827)) (node (lf 50033081294923) (lf 8486457142587358347328) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 8781397851398063046664) (lf 7584211047) (lf 7584211047)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 918817896196046872) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 7084369465202851627036) (lf 12148056197) (lf 12148056197)) (node (lf 59928551710733) (lf 131955086458956) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577312605488510992464) (lf 6272559594774731063308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 24740957888517) (lf 1080962875944468532) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062946280693907620) (lf 116559775957036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 1117024657037197402) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056429) (lf 8781415873493153955862) (lf 2056429) (lf 2056429))) (node (node (lf 83417800140907063963435012) (lf 15436177510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730988573316399126) (lf 8855355988668131672116) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826911) (lf 1130496975025029142) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 8191246185913173721150) (lf 3195179) (lf 3195179))) (node (node (lf 85772310036618) (lf 810731499703140376) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356260913) (lf 9150620988537844842550) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394278) (lf 1130517868430622782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 136349911810076) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 16107044954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 7969687071156861091852) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 1035927978913873974) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 94565114265644) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 138002266234954) (lf 135804116066455) (lf 135804116066455)) (node (lf 3252619) (lf 7453250302382673575962) (lf 3252619) (lf 3252619))) (node (node (lf 7822230220957885309074) (lf 1035944471856726100) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705079) (lf 12214288438) (lf 8120705079) (lf 8120705079)) (node (lf 53332690018385) (lf 1130511268944838682) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277113) (lf 8781623070961850581072) (lf 3277113) (lf 3277113))) (node (node (lf 2080595991) (lf 864774695634288664) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 16107044922) (lf 15235326147) (lf 15235326147)) (node (lf 2040041) (lf 1130525565817438282) (lf 2040041) (lf 2040041)) (lf 3342703))) (node (node (node (lf 11074183301) (lf 94567328596012) (lf 11074183301) (lf 11074183301)) (node (lf 127555161325704) (lf 7896017206044386557996) (lf 127555161325704) (lf 127555161325704)) (node (lf 101553901350691461298487312) (lf 1080976068272013388) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 991349) (lf 7453160227091591118868) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 9328869434) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 8486322028001467220020) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 1130525561388253192) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260685) (lf 8191327236412815376420) (lf 3260685) (lf 3260685))) (node (node (lf 819738705199775878) (lf 1117010364661170262) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11584834534455804051482) (lf 8855301946572114755638) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1859779) (lf 1130534359360454692) (lf 1859779) (lf 1859779)) (lf 3227975)) (node (node (lf 105563586494608) (lf 7822338305145354944536) (lf 105563586494608) (lf 105563586494608)) (node (lf 1630279) (lf 116561118134336) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 7010438362724686807048) (lf 7584194637) (lf 7584194637)) (lf 3506553))) (node (node (node (lf 1188963496839159814) (lf 98965106671668) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1417261) (lf 11543199788) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8855446079352376918102) (lf 14295916691) (lf 14295916691)) (node (lf 16712130743) (lf 7969903248337021779988) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 1008911878976176192) (lf 5570256915) (lf 5570256915)) (node (lf 3557187605) (lf 864790090541957172) (lf 3557187605) (lf 3557187605)) (node (lf 1117012018962530456) (lf 1130534357749841932) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3244315) (lf 8781650069469870669862) (lf 3244315) (lf 3244315))) (node (node (lf 14563877015) (lf 131950724382826) (lf 14563877015) (lf 14563877015)) (node (lf 4362592315) (lf 954863182601158710) (lf 4362592315) (lf 4362592315)) (node (lf 65428391780423) (lf 1130517867088445482) (lf 65428391780423) (lf 65428391780423)) (lf 3391829)) (node (node (lf 15235063971) (lf 6641602571436743295004) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 8265105220901695832128) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 7305766411889671651336) (lf 7449960527) (lf 7449960527)) (lf 100064886702087)))) (node (node (node (node (lf 1204357) (lf 83571944144920) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 8855256896282189807644) (lf 12148121765) (lf 12148121765)) (node (lf 12249124496039062568972) (lf 126458065109076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192107185) (lf 7305577262904345001996) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 81000833945388945089052676) (lf 100064886734902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 1117015860944126048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986864223) (lf 8781505945485701529622) (lf 7986864223) (lf 7986864223))) (node (node (lf 117108525670547) (lf 16644104312) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322663) (lf 9150539922645040398388) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034719) (lf 1130514567211335702) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457325) (lf 8781623061066245931070) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 7822230218754297856024) (lf 1286173) (lf 1286173)) (node (lf 12953575601) (lf 12885426234) (lf 12953575601) (lf 12953575601)) (node (lf 66528037642343) (lf 1130534361105285182) (lf 66528037642343) (lf 66528037642343)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 963856089278496796) (lf 15637733541) (lf 15637733541)) (node (lf 6376005711) (lf 131956428636256) (lf 6376005711) (lf 6376005711)) (node (lf 13651122103079349665842) (lf 6494019602851450667020) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 1116992772206690358) (lf 647199) (lf 647199)) (node (lf 11216124835161333678124) (lf 8855473077860397006892) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9076770979996205891734) (lf 1130484879457419272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 8120606745) (lf 1035927976698921014) (lf 8120606745) (lf 8120606745)) (node (lf 193520556769360) (lf 1130522264061280282) (lf 193520556769360) (lf 193520556769360)) (lf 3440955)) (node (node (lf 6375596055) (lf 1116976278525132824) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1035944469373550650) (lf 14161633475) (lf 14161633475)) (node (lf 59930564976683) (lf 1130525566220091472) (lf 59930564976683) (lf 59930564976683)) (lf 3457393))) (node (node (node (lf 188423) (lf 11543863340) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 810742498040643628) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178579089) (lf 8855446078252865290324) (lf 132505178579089) (lf 132505178579089)) (node (lf 991351) (lf 7010456383720266088468) (lf 991351) (lf 991351))) (node (node (lf 14026940557) (lf 9060565050) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 864790088797077556) (lf 3959857203) (lf 3959857203)) (node (lf 123709622509781) (lf 1130485979237498892) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 7453250308979743342630) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 7114276871) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 117659958689846) (lf 4094124085) (lf 4094124085)) (node (lf 15637979301) (lf 1130512369261789222) (lf 15637979301) (lf 15637979301)) (lf 3162443)) (node (node (lf 123158188458128) (lf 8855355973274968883224) (lf 123158188458128) (lf 123158188458128)) (node (lf 12027736550504854511622) (lf 126456722931776) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177933) (lf 7010456377123196321800) (lf 16175177933) (lf 16175177933)) (lf 3391869))) (node (node (node (lf 1138699) (lf 12080701492) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 1035922479140782124) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 1080981565830152278) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 6272586621870053474326) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 8855301945472603127860) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 7305766430581369323562) (lf 3440925) (lf 3440925))) (node (node (lf 972861642219094152) (lf 6641530511643681980440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148511) (lf 8855392018564662329398) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563847118798886) (lf 1130534359763107882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063)) (node (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 105560230543424) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16108085478) (lf 8781505937789120135176) (lf 16108085478) (lf 16108085478)) (lf 774702708119928856))))))
set_option maxRecDepth 524288 in
private def p32980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c63a50219f320af280ec27500520322805c4b902b13fbe150806101863fac36f83930d6e0e2c3868309044d3f8680587089f7b3f847f58dc51fb23fca165c1b70289002e00580890596406a7cbc1ad20313dfe032807c98eb0af47cc82268dd71f64384400b871a002c16380b38d2e0a6414e808d01650b2e0058697018a0e3416580db05321b0e14e80b383e609d2005d0091afe1b0c51f8d8f04fa33dc06d90091afe28fc6c786c304fa33dc04482791aae014c80b80a90362343c0d68d450166067c00540b380a6057c0b5807d19b1002e36190091afe28fc6c7827d19ee022413c8d5700a602a40d88d0f015a0a7c04280f10166002c693805f036e407c0a286eb0dda1acc35b86f50dbe063c06189e71fb236ec4f5cdcb13d310ec800400b81661b0c8048d7f147e363c13e8cf7011209e46ab8053015202b4206829f010a002c4f38dbb09fe372c7b78dc513d212544f584b31b6127ae21d83a900c60f643aa86af0d8a1db422a861500ee37341258cd893d314b40e6838c93cf10347cd8429084a36c46d38dc500c610f41d281931b9614bc2998535092a3dfa3b2c7d90ea9064e21e80630376030c36d86df0d5e1adc3b6875708a614641ec400b9b1e09f467b81b11a1e03c414f8085001636ec7cd84251b623714031843d0326372c0dd818f01861bd435dc7db0db9064e29781c71395002e6c7827d19ee06c468780f1081a0a7c04480850d2e279c6e286310876002c7f78dcb13d61d9435d86f90326097c4f48c93038a0adc5ff49eb810a0ffc1fd825f075226ec6d881c71f2d002e0c786f50df21acc35d86dd0eca030c00583fa93cf10347b7842f1b96369c7ec81bb203902ce51f8d8f0d8640246bf89e71b76035c6e28f6f1b9602cc27f89eb1a4d28fe1cf838c93d71a5c6c782790572034c6ab8cd9049605d431789ea93cf023c80d40b38a2e02d405986c3201235fc042864b0c8204fc7de901f028a1bac35986f5031a063c12f84ff1b763e6c6d884c3093a28fc4f381c70a3a31d280fc309072140761d3818f07f61be43d987649ff7030c7fd86e2a037405c06450198116066280bc64d0c82019c034901586520e42809c0f902ad404637787b30e1d403e0a2806f201b1ba4805c7d90d8940260468270a00f0124802c17500f9400e21284069f7b03b40798fbca0033dbc6e24fff811e102a7fec6f103ce3fee1138ff98d7a1c427fbc7ef0f531f843d44ff58e22030c35e86e29fe73dbc6e54fed81163fb27f8c1e7044d3fbe0df81bb1a4e35147f6c0ff03393fae15e8fe981863f9e3918fe38fb21b6a7f0c0d7057a1c8c35786db018610ec21e8faa8d871b0c1c8405180a202a27ecc449088a3eae6d88f9b1b751b0e36186411ee316dc34447bf8c321b0636087be8d871b0c552859d1ee213141b88f4f8cbe1aa454dcf4f0d0d1b0e7b884c50d2e19241b88561154a3eac551862d089e3da454d8aa11b76197c1fa86a9152a1fac22d86c3153a1e4c28e85389f57373432486410b3e2a7c7d585969ee33f647b88aa49f7b3f746a24f719ee23f8c6e386990c9a192c7f08989029e3f746a28a99153629dc2648187152e3ef44fe4fe38c9a054c7f14fe5889e10ca7f1c9891fc30cfc5288fdf84320c027eec08b03393dc67ed831d1b8e1a146e680690d2e192411a823f0ace3dc46938dc70c96190425f8db109322a627edc64d0c820ca27ecc6410d153f5e34b8fd585a63f4e303862e9fa3144424541fd89c21a2a0fdc1fb03fa19527e7c1530651068e0c381a29f9b197c355472d8fc21cb27e5c1231f930b9c1814fc39f8614ea0fac1f500713f1e33a84e90d153f1633586aa9f871ddc3f087949f8311cc2718fbf8a263ef6092848c9f7704ac1814fb988de120a3e3c7c70c7d1bfe37f87798fa61de22d6c5ad1f6f19cc3444fb58eea3ece3f687869f631dd43bfc7ed0efd1cbe3e9872e85af0b5c0644faf828612827d6c6491ec53eae2cf8235153d3ea628885e3079a10ca3cbc7d10fa61e5a7d3c5610d36122a7d2c01f006a0f527d1c4b3095604227d0c50b03b13e7e28681d89f3b0ee42024f9b811e0ee42054f998e121f643914f97896614aa1f2c06b07ce19e41f2417980ca03840bc807c9f2b1d640fbc7b30ddd07d60fa81f70ca93e4e03583e49f0b01940748f849f2303840ba81d69ce7143421a4e5b9cf2396c24c8e729f1f19cc3464f8d8876115a7c5c035076a0edc09d82ff0ca914f628e853c9f1303840ba81d89f0f03840328f8582fa01f27c1cf6f1ef13e0628684389eff0f642298f7d8eaa13063ec876c880b023c20244bb8982191425d4f7b8a961a727bcccd109fe335a7bbc2190ad13dd625e84bb0cf23dca7b4c08f07663da27b9c06b1ee30ec41f34f6f8a8e14ba7b6c06507cd3dae03280e500f93da621184049ecf11e423d86531ecb0c04111c223042200e27b1c5150d393d861fa85d31ebf140c34a87871ebb1fb43ee426f83f209ba7adc5d307ea172a7acc6950e3e1f043f24f578a1a1a727aac6530c8a08d41944f5387ea14227a8c5911e8d3d3e3e68f4d8fda1faa0cbc107032d3d2e7a58c5f099231da7a5c4cd09a631727a4c47508ee00e2791c2e106e60d741aa4f179e463c5c2bd8ee49e8f07e411c4f458a3211c42814f438bae106a7a0cbd9099a2f7279fcb5f099a2d8a343c6570d0d) (ReplayFast.packedGroup 6 0x35027edc089010a41d436e86df0d661adc3b0870d20d2357c6b08d4707520ff40299034956b021483a8d631b5634f4834844b211e1c32501cfdb19411cd634b8a4504b242547c48a45010a002432086490b363fb4023800b0d2e2ad453f8abd0e6a09942e185f70c62037c8018d611a7606240c38fef1406034c84c8f829f13011c0058f8920e61104226844b1b563dbc6d64f899fda019c32586410196035c06980cf19e632f47b78175213201f47c4801f0a9a402a839c0b3148a002432086490b363fb4023800b211641ca39acabd0bda1cd2845d0751fda0a947b7908304fa2a7a841c08519ca338467a908b20d1291600490750016011c1528a45210a35646b98cc90896034c841909319cd428636d87d90da1420e5229082a13f1a5c84ac215052d42160468271210a02ca522c067148a02341388275016600846bec0d92009291600490750c8219242cd8fed0016011c1528697207e35646978d730896425407290991afa2914317824b052e35240f182290e121abc391909d19ce033c14282c0a13b022402480a89afb0a9434b860f1afa092c14b8d4903c608a438686b70dbe426c84e85ed148542760c1818701860ae455a509b8bda2f32522cc8f179e061c522509980ce401484bc6990092012c0da50958016002432086490b36011c34b86311aee18446225093807a1af403982290d8a005c357875507b54246223844b1b51423e35b8189210d41063ae80c30d7e1b9235ec7090e221abc35e86c50eb64102841c009210a022483a86410c92166c7f6800b008e420c06f908d80ce0322845c70d0376422635b90878dbe030a841c6970c62420a842c08904e20a441275083a07a0a9481f8d2f1ae635dc664844b0c22323c5e781892103030c36d86df0d5e1adc362875720834104039507f81860f6c36f907d8f961d5a83dc29104e141e66be86851af141de38887910eb541ce04290750c8219242cd82a50d2e18c4839907720d21c2438686af0d6e1c8c36f90790c2236ac69e8dbf089606ec061507999422f3c12f82c0a0ef02141528d631a56359c2208611037632845e780c304be1b8c82382c0a0eb01840318d5ea0e702141529073088218446508c8f179e097c16087230d5e1b6c38480c320d2062469550739ac636ac834844b0e221af43ad83df20e31254299506f83c209d2834c1e7045140ee1d483daa06f0ea41f05035881a02b2801c089200540ce0af807c9fb7097c5e74f6d875212741f04047808e022480b903893df3f740198274858712cc2994047872200246ad80b3201235b40f38ce90102002c7b682af00c219243208309044e1c2c38686b30d6e1c5c36f80471b0e0b0c4f780c30b2e166c0668f9b1996361412585c31a960a0413449ef808e361c6ad80b3201235b40f382af00c20c24113870d0d6e1b7c3268641058627bc1944f6d888e112c4f8cd851f36360a4f7c06719d2020432586411ede03a46c5844d0186033466581750192007401680311f0a05647b684b885873f6c7f68d3103763dbc6c540479ab602cc8048d6d03ce0abc0308309044e1c3435b86df19d20204068844101863f6c7f68d310376362c38886bd0eb611040308533092a12cc6c1857b07bd0026005903b016640d4004838d07220c7411a80471a3240dc0df901920d2362a023c3930556021403482c304fa40cc83686970c621cd4308860f1a4237040db823f1a7a354c80c819f008d1cd655f85f515810b0e34b8cdf036e06fc6708cf5203206ac7b781c519ba18c467981630c2227bc2fa89f08013002c81a82ab010a40ec059900900d20e341c8839306120c7411a87350012337c161827919c608f465e905d088211346798f6f19e90b0e66f805f0556021481982c319e641b607480c880130e4c13e80090882113481980c901d207542978dbea06721b42fa886a8e6b0aac042869719d2346402f87351ede18c46c380d10882030c83686dd19961acc11e82450e2e352c6c6828103ca183413485f5157d1cd668c82ab010a362c226906d199608f48198d4b1fba40640d580ed0e6a3402836c05f007a0334835c165205940ce11e903302f3012c0bc4009810a09f40678008a0cf3e6c6d65035a07602cc804800b1ada339c81a80cf01020a94833838d07220e4c184831d1a2e002482e8285199208f46a45035a07602cc804838d07220c7468b9035037e40646bd9069839a14ba833c441089a35dc832cf6f1af5418e07680f31fba34ba830cd391f3634ea82fc0f32099417602f80d302ca030c82dc6db0dbe1abc35b86c50dda4166037800302890b0e06b84410585011e0678047013a0af436987db0e49415e04780c8a0ab2d0c538825f1731413682680c2a0a71f2c37650518dda413e3e586dea09b1b840fb8144a0970224824c06901910b0e06186110dc60b0c823c6bd0e5141168218d41037e3442821c1b703763492820c00707b5002615282bd1fd61c8c004805f00c61abc68b8d1d0e2a3e6c13485c31a3d40fe04180851a5d40f606b80d319a540ee04480692073036c06450379a6206dc68c50359a5e06dc68b50339a62352c68c8d0101e61cd2028c0890362014239ac05f05f6058c1a18145205e1cd2818c76107f940be3ec86e8a05b01bc815c0c31fc73f8c3625029893a0532813c5f701851be63d986f8a04b07e413a50238612)) (q (ReplayFast.packedGroup 6 0x33a2858cfed0c9a1904159804707220e3419482350bfe3e5c7eb823f0d6d42be170838106ad014606d8050a15b1f7434a50ab8c42180a3f5c7ed0fd63f32854cd2f0b8634ea7bccf791985429e34b8f6f0c66180a852c39120c60acc02390170c9a190419490930c0e160412a825101c2428e0ba804d00f9424e32486410c0e180c2d78598a11f0a7c1508d58a0c70acc0238391046a181a814c05f1af635cc83181bf2051338e224844519c541d606c909ca07b03ec7ee4daf828a03cc0778cfa8e2b1f6438a46b79b5e1adc67350359aea3e6c6b95031811a09c413a827703c23fba805c0611fe208b42bd8d72a00f030c5018ff09fb71f2c3864f8982c205126dcc0d3019e32f26d7c28504fa3522364c7cb0d91182e030860a9afb170c6b04d4f888e112c671cd611f36357a65ac05f018641440a64caf892a12742998d6698ff035c0614b958bda0b124afc7ed0e751d7e2b7857b1b5d1cd61888b94884b023c7cd840719de10946d546bf82c626ca35bc27919c5011e02380090571182e01f806e857319343209014808f00244af804684f735842bd8da8808f0ae47f6800b001240fc6be827b04fe182c6b085f5008d1ace3ed86d28d5f3fa416040478012011c359800b1f36357c2b68d690bde1aba359c0d7019e358c8018ce48d5f002c0048f9b1abe112c83a8047054a1a5c35982c10e461abc8058ab7192602cc80186308d671a5c13e8ce5200618c4624460b801600247f682b904f609fc6be903f008e0a94030856f0c163e6c16187351b7236dc13c844d037635441258cd101a6030c36d86df0d5e1adc391870d1fb63fc2305c00b0af6079c0308047054a36a430586bf04d21c5438b86af0d661c8c3858ff106120e2c1c982bf057a18440678dab200633ba35fc5f50015182e005857b0ade36bc02382a50d2e09e413e8d4f19de092c80186311b5640f422086110bea079c0308c9317a2423c0c486af01861c8c36f82c50d6e0e4c386838b0aef0c247f8427f9a5634ec2bd8f9b1a7109ee6be8fed207e0ae42b580470012002c34c8697088e170c13d8d2b00c215bc2bd8d431a720b0c6a0827f04ee09e413e8d2919c2092c0298cc301a617bc2bb86311926149c28e8c7f193a12a42a745778112019c06f8f7307ce02b469b83a3081a010c1fe876700e61afc367427f83ce0184818427b801635f42e184471fda40fc15c8047054a00241b88cb5200e359c16190751abe15b41d48d6904f609fc305857705821c8c357875f201610022bbc0d71ede358a13dcfed207e170c8038d670586357c2bb856d20ea35a465785c3088e0a9434b8f89211609ec1a6900b15021abc14b82130bde1c8c5758365057d402e36d871504d209ac0f281891a8e030c12580d3198d32d60058d7d1fda40fc15c804706e215e42bd900b206a09fc13d908b196a0b0c65c4f5d8c7e1a547ae87c2a11f1b6c38a80c3031209b2845d0830d55421632b8fcd21071a547ae87ea9f131a5c7c450739b560b0c6df504f99de0b0c67a503583ce01842e19031854a09a438a87170d5e1acc391870b1fe20c241c583930bde0afa805c2b9001635f42e190078d2e13fc7c4c5ef156a324a3f1c7e30d2935f67f6903f0572002c02382a50012356469780610af635cc7cd82c31afa35d46bd8447037613fc06186db0dba1b7c35786b30d6e1c8c3b0870d1f12089c7edc30907160e4c2f782c49f1315ec6b98f9b1aea111c00b85f50801369606f85f180a602a215ccfed0016011c15280090be23e6c16182b912be35646bd8d2f1aea1134643c0871afa01841618d7b0376321c0618feb0dbe0e4c35b838b0e1a0c241164d7d80ce032c06980cf1992401c6734c87858635ec0dd808700c23fb413b8c870186032c06980cf1992339c84c909c990f018436f86b70e1a407c116495f811a09c484280b300ce01246be42b98be20b0c7f6800b008e0a9400482b90e6a170c5938d2b12be359a593c08500c2079c83482690e1629163ed871692bf002c00480470be20ae439a85c3088e096404282a50d2e192432081bb09fe257c6468ab70b2e16c414b8213192a2c9c522833d1fd529164b1806712db032c0644735810a0b0c7cd8fed00ce34ec6b08db70376079c2268fef0196034c0678cd1200e33c215cc08505863e6c7f682a504ee09e413e87350c12184415b82b912da34ec6b08db703760184834844d1fe9280e827870c92db111c2e1896d148a0184501895e948b111c2e1896d010a420c0448c870d6e1c348348d631a56351c06f84ff00a611a45228bfe990f022436f80c3037614942948d291a7a321c5ff805301be29160e680a892db021467a8d551ace36fc044805300c2037c0569069081a10bc3858da50d660e9c818473585863fb41528735088e170c2fd87b10d6e1c344b68d6712eb0184834496d8d2e25d431785af12da2914646497592ea324c522d069140713fc695473584fa09e413b808505863e6c7f682a519e234ec6b08d511b6e01848348053089a06ec385870d0d661adc37a86df0f62030c2fd80d704be36cc0448f9b1fda34ec06f80a90586067c6db81bb031a03c40288d088be33fb4005804700121a5c32486410b3629147c487350be2280c55ac5b50c5d17c613c8277010a41d4152861121360ae412f8c8d156a17c406f90031fb6030c0c485291ede) (ReplayFast.packedGroup 6 0x341404080cf008a027436987db0e4a0af414f82751ae126967f689a515fa19343208326934b193432083270fbb0e4c3ee89a495fb0e844d94aeb8c222f4255eca8106ee2a3a470c73b04b6045c55e88e11a552af669a8991204a427c540837707422a3a4d9c7dd1749238612d873b044a0e8447049918d2e0234044829910d9238612d8d310e7634d47eb873b1a6a193432083250fb923760308ff1044e41bc697473b84b6045c39d90a51a611cee32686410d2e022c7f68391207a3f740cc838d00660ca413a8f97038a418c14c89911a32058c680425b822e1934320825b0e763fb41c8838d06520b1c1698235158217fc85a8abc8e77045c12d8391022e096c320873b058e0b4c8048ac11a5e237412182350d12350c55e859f1585237669582a7164e15ac470473b822e0e3412dc25b0c9a192432086970e7634d44d982c711ba1f724d9c73b1a6a096c32686490c821a5c1c08a6f11bb2bf419247dd87020ddc5aa473b9fda022c12d864d0c820c9c39d82c714de0e040ce81991a3603ec0e28d0502c6264239dc64d0c820c9c12d86490d2e1cec5aa83811a360c4457e8d5c8e77096c1bb864d0c820c9c12d8d1b0fba29bc10a8b8919660d7432686410602353456c82fb05ea0cf419d8357173626cc39d868b09de1fb42628b7d0eea3ee23eec64d0c820c4419783371aba08ec12183011661096e326864115020b1c5d2838d04b63fb41938b4106f2346c188832f1aba2bac11d830084b72f4c69a41178c9a190408b825b0fba23747f68391071a0ca4169823517a22f34470c5ff216923763ee82772012096c08b88e111ba34bc6d78d2b054e079c13683910e320c243e590338e1a3fc23eec25b022e42c43ee49a586f22d023eecd3511c609dc5e98ba504e234bc81987dd061a34a44d28d2aa06709dc47182711a5e19343208b41206608ec1924bd38c9a19041bc8b41064a08ec12183010d122bac19e8bd2a16319343208fed064e2d048588ba506f2346c197833706222bac5e98d5d060208fc34450b18c9a19047f683271682238c0ce819901f6071418189bd06622baa12dc11704b642c413b86e71fda193432083a1064e2e945a083791b0242e46b850b1822e096c69a8d3107423f5e1cc8ba499f70b1430485fc84b709dc804825b1a5e34c413c827d1a523384029838d11c6036c05481c519f626f212dc2772012238c7f6903d216206641c68d191a02058c0e289bc822f09dc3268641022e402412d8fed072242c4194838d046a36bc02390b31ada17fc1408fd7047e352a67dc05119f605ac0b78cc31f0e34fa4d2c6490d2e081413c8563048634c235fc6690a421aaa12dc117071a0e7c13b90091a5e405c698827d19c2022481c41178d7e34d47ee86bf022e34d47f68d1b00be09dc3738d7104b642f46ae8ff10e221e4437889a50e8a1d3c3fa80ed01f634140b18145029206fc33486aaa17b09dc3738d711b5e360485cc27d217136be324869715fb08ec5c841178d7e0c246d78fed0722346c57e90bd022d2bf618483911fda0c4468d47879b2a111c6cf46e781161e1a08bcfed06120e4468d805f011609dc3208d5d15fa353411e81f1047e08ec66682730d12360485d81651ae2034c13e806f19da1b1c0d787db1a0a1b9c0778117065e0ccc6054afd9fba1934102830106120e4404582770c8200cc07d82731a0a35c417d827915fa360419b824316631a2459850bd86120e44045827706220e846ae823b1f2e09c46a68ced050235c285ccf9719d936be18486bf072234d235fc3810d7d1e1e13980331fb91afe3c3837104ee193432083771b5e022c7f6832716aa06740cc827101f6071468b86bf19fd42de0f08272934b0d844d283710f0e0d6c17082df1b5e3fb4045864d0c820c9c56c830301f606726d7c277201234ba3c3c37104b61e1c1c0838506ee36ba82ac04300e536be819864d0c82415485b82470476092466183251a561a246a1805d1fe22e6c388833f0d0a1e444d98d3f0de205dc0bd8daf1a2142de1d08be0a0ab41541d0821915f94156326864104760c9410c8ad8a06709dc32686490c821a5c6948279050234c4670830120662b6417d805119f540ce1928b918486158a3eec371074208ec1868d2a8f0f0e041b8836106ee1e1c7f6808b0c9a19041938b5507420924344819d03322e6c07d81c5060626cc19f8ad88f0f3fb404582770d321934320864b064e0c0456c8b8916aa196c1d082d320aa06740cc85d901f607345c8851d0d2a1f743ef87ed0fc21e1c3ca85050a7611bc262848d16f926961b0835706b20b9417082df04b6096485c90bd216e330c4d2903319c20a0413e8d29048e34c24d2c0e104ee28fc698827d19c242743268051071a0c0c0e289a4a067012406c8065206542f613b8d35199a42f467680d9035a427285ec28104fa35341238d80a17342e469a808b1fda346c0ce8f9701f633b468280cd02c242ec02e806f0d8a1b1c3ec87db0e121b9c7f88d5d022e33b4140827d1a9a08ec6c04117811606bc6828117033e06620d7c08b035d42ee045803d007e33b468281af81f606bc0cd50b984b242dc1c6839f04ee34c413e827919c234a402980890c9a036c02880a919f60c0c0e2816b134942de326808b207a3fb40cc90b1071a0c0c51f81c51a0234640b189a4a16b17bc00550b39f2e))) (q (q (ReplayFast.packedGroup 6 0x12540af81589fdf13fc0dd80830316455c8a49034831736cc21f9112804b06240c58fef1a4a00946cd8391071a0c241c990d7147e2f4c6c58d7b01a6059414f90590f221ca4803c60304c31824162402586a209846bd8029004a09d27f7d0070c063fbc8a5c08f080e102c22f9147805603227f7d0070c0e15ac30186251fde13fc0c58189010636546c280d305722f4c85f8d751b520a7c2249080a00f1a5c803808f080e1a6488dc40b076610e401586030c0e0324882c0dd0b5d401e7f784ff0316062404191271b2a36cc1c8843f06120ae451f8bd31b0a35d414f905c9fdf13fc1a8914d0052009401582752209062e0c4805d00ce062c1308d9b07220e34184831d0726359c80386030c0e1824312856b1fde362a803c39106120e3402e86990d2e36fc06a9007228e36da803cdbf010610ec88d90071af5446e6df843b010602341389031058e362a130c0830d2e0d446bd808d204a09c48ab82751ace36dc0f081f3055a09848ad8dbe84c3017406a843b22a1062e033805d09fe45340c5911d07220e34184831d072609848b186030c0e3e6c30486250ad635846c28fef81a60a8486d426180ce453427f818901061a6434b8261228e1ad66d9843f22bd09860c58067229a13fc0c48fef223610fc8ab8db28317019c8a684ff0316061c0c4808300ba0f5c224914b22c2113c8b190f91b2a033401e808f080e102c20683a3013e1b5436987cb0fb61ad436e801904c2030a8b1c6490c8242ac1c88607063a16628b0c18909fe019c8a683d70892452c34b8083031213fc224915f011e101c34c840b076610e40339038a2bf01746ca8db301aa0e44184831d1ac2401e1539006a297019c8a58feea2bb023c203860322a7117c0644fef80ce1a6434b9147010635d46ca8db3011a4094138838d01aa09d46b0827703c23fbc1638d84a29b13fc0c480830d2e0d448a6911b011a4094138827503c207cc8ab915322b7180c064862522b3037c14e5157811a455613a80370815454e02e8db31ac2035421f82ad22a3181c8a7c56b1fe945361a884ff03120f5c8a4914b81d2451482b8d74a293112427f80830d321a5c8899147811e101c20583b3207210e2889c05d1aea36cc046902501aa444a8a2c6490c82023481286030c0e18842cc4193810603540c9511384ea35840f982ad1aa2030c0209112a27f2f4c89f51438c0642fc6c186251b5545066e5849d1a4d44fe6b8913da1c235ea89dccf5200636fa89cccf72006371289bcdbb0d4a36da87ccd9b1b2e33b427f90f8a26b35ec6738d7709fe400c6ba51339ada18946bb51319a4e367c079912f86a20652896cd1b1a3e44ae8808400a17b1a9485e51298dca030a885c3510b8613fc280910104d609b41fe8cb90d420dbc88551279a4a13fc68f51259b9613fc7d551239a4e111c68f511f97a635cc85f911ea243448415482ab1b2642fc6cf512197a635c46b990bf2171447e81a84471afd446685c9118a23b364c6cd8f9b09fe365288dd03509fe35ea88ccd710556367a883c40b220e0ecc6c851178d4a35ea88ac0c322271b6c3ec86c500e544462068406a21f0584038510d82c2051a885c1ef03da176c7ae5109822e42a46a244018b86100285cc2a92171441e36d87d90d8a017482a5105881635d2881c36f1eb944061548351002a005c0ca83f904d943fe3528d8aa103017484050fd9f3636da848d0911b62110c6dd50fb8db6030a87cd0031b2943de86082a31ae13f9e7f380c2a1eb40fc69790f383ce3fd2830c445089241827f3cfe7058943c66c685811b0543be22284491b2a3e6c6c950eda1da0abc1588d5ca1db35ac1568d9ea0cf419c6db50eb84ea078411450e98d4a35c2873c57b20d143962e18bc69feb3fd411450e38f221c4411450e18d4a35fa86fc165201d436e86d822ca1bb170c6b850db9f320b1286cc7e10f8b1f1431f50d78572366a859c379216543565a783811745434e1698602a18f017486350d186a20e1a867c6c90e4d43368158076a197017403b50c9892a14d429650c7808201ba862c56b0c0d430e6bf8b9b1aad238602e88e0a1830aa414f8d80a17f164430350bd8b8636da0d7c03d007e33940d78cfca1730ac46bf50b5861e3652807c05d20b21e44388822700260014807505980ba1b3437890589fb311347ec4a03940608b2859c377167542c66c083151a31414e07981b7010a0d4418a818d16aa414c37b50a18fba2e9235dc01901861aec358509f8dc6099c38ec7910e393f8e7f18d44973707cc5cd506f8eae0f62831c067094e05627f1c3511afd1d763a5875c851f022414782709faf42840614fb98dba030a6d7cd6d06a236025e9c08d20492e6e046828d04e52df602e80cd013a01c436486d496ab03cc0a24b3186a2099a593c08504cd05b60b6816719f12bf63f7873d8fc21cf2547c38d064d1b663268641064917c638e87910db10a4e04480dd052617c24d2ca3f1a61264634a87cf0fc21f7a470cfe300e11f4631286028f131f843c447838fa61f423bbc6e301851cee69a8fed1a3502ce51f80b284b71e0c3cd87f283331f843bb4117822e096c39d819911c11c962058d948b5f16bc3194199932226940cc8fed033a3e5c01980fb04ea1934320869705322a3c193830314de0cbc52f41999b020e4c0ce81991f2e00cc07d819f19da) (ReplayFast.packedGroup 6 0xabc0f083090726089c38487d90e460af47f74185804a10a46e58447010601740dc82b101861b743ed86f50e2e1d840c28bd31af6170c1a8910b04da004c0c64185804a10a46e58447010606e402e82b101861b743ed87171ace06146bd85c306a2079c13641858852359c0128dcb088e020c0dc805d0562030c28081851b160a1c30891051b7d0a1e04682b101861b7c3e5870d0db61f643918cb9058a1abc1cb827704e607840f98ff5044e35542bc857306260a1c7ae4185811a1b743ed86b10db61f64368842901060174147827104ea33d413b81e1007a456c04e83f3030a0062214c0252086279c21486e32112033406a916521f142264f38025208610a43718d9f0556023c7ec81bb0106017406186db0dbe1f643e586d10eda1d5c8a580091b02447484490e121f1452e0128fd9010606ec4f390430dc6367c155805d01861b7c3e587570db61f643b6914722d2327651f8d968dc706ec04186e3055232743528fd90552017406186df0f961d5c36d87d90eda1b447cd8db11b1e4224047913921c309f4888915a993b1a948a38fd900ba030c36f87cb0eae1b6c3ec876d1f3636c48448dc48dc7033406a86a5227110a682184290dc6034c06680d521f228fc87046e393ce00942148d9f0556410c7cd8fd90376020c02e80c30db61b7c3ec87cb0eda459c8b5870d0eae023c28e908922c2452c203840b00560e8c06486e308ba17d42f78c9ca2d7011c6c95167804a3f6404181bb13ce10a46cf82ab00ba030c36f87cb0e1a1d5c36d87d90eda410c7cd914722ce45a67cd9089147e364a8b3d1611b55451e0479146a2c30aac02e8d631b2e079c2bd8391061208ba214c0252086279c0dd808306a21a94214515f8766037421c44298852033406a9138885335ac0f382a9011e3f6402e80c30db61b7436f87d90fb61f2c362876d0e2e1d5c133915f1b1e369c13e83b319ee10a4204515f9f3636c40478fd9211237148a3c0eb226b451c205508980ba023c293851d07b2114c1d1840d0811279e01289e721122f4c8b28d70a11342248ab90429b3f002c6cf508993ce410c7cd80251fb206ec041805d1afe35646b882af203a422438682af07220c2480547518fb21d441e250e18e52400c6c34da780ba41546d349e7a086009480e89e717a6438280ec08f0196033406a901d2269279e012837121da410c7ec81bb0106017406186db0fb21b4435289e6a2b700f405049e7811e020c6bf827104ea09dc01b81f30812355c20689e70082028467b5043804a13fc6dd915f1aea0aac7ec81bb0106017482180c301a6361451f9160a087009427f8dbb22be35d415586df0f961c348218d9507220c248ad8d6122cb28fc004515f804a13fc6dd8fd90376020c8af80d3019a36141478cf0a2c31a946ca515f80ba023481282751ac200a401b81e1055e3fd42b583e704f5456e02e8ff0a0871a946dd418b861a3582012c18b004a023c7cd8407081636b420683a3208636fc88dc08f081600ac8ae5043887a035430186070c1215ac22a8f7d22b1009688d818b1b6e0094041806d0c0618943108d8b220a35ec8ad81b92086366c1c8831d04a9456e14f80d30c0e15ac02e91531b5a42fc6b381e720d23fd438683f70f961c64136515381a6110c840511b831636fc06a805d0c0618248a98d7b223602f40dc90431b360e441c68a3f06120c741c98d8b1ace3e661628f991fe1446e303856b031636dc21d80d5010601748ad8d9b223640ec6d690bf1ace0a9c879503b8876017481d515b8c0e15ac21d80d50106017415480c30dba1b7c3ed87cb0dea1c5c3ab870d220245646d690bf20d2359a8acc05d07b5454e30186070d2e023413882750052032416785aea23736dc21d80d5010601743ab87cb0dbe030c14f8fef947e362a394c0d3019a33a2371c05d0eae0f6a35ac0c30db61f640c9c76d08a9062e27f81bb010601740c581930c06181c30486250ad644148a58d951aea36141c680d3053e0e4c16287270e521f2c3c8870d0dc641a40618d61089242fc6d441938d321a5c30186070326023c2038fef0815064e30386030316064c27f81bb0106365435a8a3f0d2e18cc2c182b8a02f405c16b419389fe06ec04186970c06181c88d808f080e455c205840d1aee35c481a802b07460e3416b81930c6635b42c1908ea23736546d98d75071a035421f808d204a09c46b082cd206236120c5c4ff004a062c22786030c0e18942b591052236452c8a6c6030c4a4414074914d019201a40359092a29b361434b915aa23713fc0dd8083206a44d48998449019a0a8c8405105811a09d4014915883171a6434b818b011e446c2034fef80560ecc88280c88317062c154914d09fe06ec041805d224e36cc06a843f01861b6c36f87d90f961db43ab870d0c06181c304856b229236a485f8d61062a079c117418b89fe06ec041818b1fde023c015840aa29b13fc012869700ce4534301862522b2454c6ba8d8501d203248adc08919e20a6413e8856a2a7023c8a98406a2b31a5c046827104ea03240f99158a29b019c34c86971fde0aa48a6808f080e102c06486030c0e0ecc882d1050871453627f81bb010601746d980d5087e030c36d86df0fb21f2c3b687570e1a180c30386090ad645246d490bf20d235828a4c43f01aa017422c851907bd435e1ec807120b3)) (q (ReplayFast.packedGroup 6 0x35fc1478cf68ae71924320913a878b0f5c32486410ae6358a0f6c1ed11be0f123a9c697089e11045de8faa878b023c20583b31f3636841d18407081a010c02e80730d8e1f6c3a983c491bf237c01281ed0a5e27a434b844b087a26f45d283ef22362ef68b68602974b023c20583b31ede0aa402e8d631b46010c03986c50fb21c248b549bda002009246fc02503da14bc29a8533092a023c20583b30746101c2068f9b13d20aa40dc808300ba030c36d86df0fb21f2c368876d0eae45846d0804307de360c229842504fa02821f7c08f08160ecc01584070d2e451c06480dd1f0107b64f481b9004a07b42998ca907de36a416184a31a3e36d40b388df217e36ec220915a91bf347c15490c51ac10fbe01289e903da32a42978351088e10ec1f783f7177a237c47189bd174a371422ec45d01912e968a182b31f1926f6297853306e2145c326864122ea0b0c251832d0fba2e940e98f6f137a459c0b38dbca2eb3dbc6d54f8d8d2e180c303845b1b5616043194ca986a20f5c221843d212245346d941ed93d20aa40dc80250106017406186dd0dbe1f6c3e586f50e2e1d843768ca91f1a07b46d482c31a3e14cc07984950946051c0b38db49f1b32a44f482a9010606e402e80c30dbe1f2c37686db0fb21db40128533092a32dc8b88d651f1a06146d482c31a3d45c629785350c0e45c48b9c583214d32de299849500ba36c465b84a301e6051c0b38dc6a2e30acc8a186030c1211627c6c0250a5e14d4299849513d20aa404181b900ba030c36f87cb0dda1b743ed87170db61f643b683510a2e35940f3826d07ea061465b8f5f0bfa18247c6916f9ede459e8398d209ebf01748a74cb79b620b0c69341858372020c0c24cad80ba4542654c9e90552020c0dc805d01861b7c3e587570dba1f6c3b087170dea0d44012851722ce07b465b8533092a0f6438b86f50106005400b83ab031a09b4133836f0b7a3d7a135c05d03df001c03941ed86a20aa40dc80830a0244042e183fd04da238c135840d0bb6004c0f281ef03da09dc350818d033e0dbc04d8f5d195232b402980b0a1e709ec879516d8c0e160c319516b861a3fc28b3c9e90552020c0dc805d01861b6c3ec876d06a200948b38dbb0c06453429786091b6645a629a8458a2cf27a415480830372017406186df0f961d5c36e87db0e2e1bd40129101222544ee30186070c461662864c05d07b2432422949e98372009404189e9011e102c01b913b04ea45961f69035089610f46bf911b1aed44ee047840b006e09d489d516180ba0f6289dc52f0a6a023c20583a3080e10341f6805d206a444c3aa87570fb21f2c3b686df08a6030c6bb911b217127a601289e922761104223915b9ede36ca89dc9e9056206e4012808300ba030c36f87cb0eae1bb489d8bd31aea452c6b982c31a2e14cc07984950946051c0b38d78a2970ea4889c05d222544ee4f4802520f643e489d4d6580ba357c1618d150a6603cc24a84a3028e059c6b24d8980ba42c46c48d1902ce052a89dc08d0d2e40e61388275005207cc81c829ca22714cc24a83d8a217023436d87d90d8a017413a81f31a8e010403950f9811a09d401490c381ce032283dc2b1010606e402e80c30dbe1f2c3ab8d751ab241ec6b982c32186345a83dc05d075215ec838d07107c127a601286e31b7627a46bf808d204a0dc487681b90106017406186db0fb21b1483d50c38a6603cc18a8495196941ee046805d00e600f40208cf720f6355a7f7c6df0f961c3436d87d90d8a35fc04690251ad60dc4876805d2186078c8638275044e057c014803306120c540ab8d268dc706e4041805d0a5e14d47f78bd3217e180c6b990890c121b8c3aa87570fb21f2c3b686df08b2030c15191329fdf14cc0dc8287203a3fbc84482c30946279c6ac8d791a2e43ae0b390c5862a403a844d0431b5235cc21d91451b55410e1eb8443087a35d48a28db2a03b0a8c1568d5a9fdf0a1c0dc808300ba030c36f87cb0eae1c343718dc911b3431446c4dc98a6612540dc80830586279c6ac81851a2d279e34b86030c0e1604882863291b301746af8d73011a43aa371c533092a017421483a907b110a61eb8d75228a444a143c533092a06e404186490c820acc30186070c46166403582c301ce03240468d751ab244cc68b82ad087606160798315196900960128429030a0a1c20483131b350fce6e583f30556112c041805d03ce15ec7fa44098dc6020c0dc835108111b8e06680d5227510266e582ab1f3636b4225808f00ba030c36d87d90da210246c590810af236fc80190e119e915e634b844f0c2218c42fa8bd088133e6c6e58dad08960aac02e80c30db61f6436286df0f961d5c38685790dba1f6c38b876d228e36fc20491590ada090c6e444098556023c1d18017081209b420685ed08a915e66e582ab1b5a112c02e86490c82359c2cd81e70af608bc46c83db07be0c2418a8007092a3494038815f02b50a1e01284291b9606147cd8dad0896023c0418d7b204a359c157857b0dc60a1c6cd81b90af11b8e80e81848af33e6c8408dac830b00942148dcb1b6e061406580d3019a362c67a8a3f0112366c1478d7b0b860d4446f80c88ae7166c1cbc57b179906162148db7030a0e5c6cd43f3a2ca359a1cbc025062728fc023428780ba023481290091ace09d41c8838d04ee) (q (ReplayFast.packedGroup 6 0x30c36f87cb0eae1bb421491130a66125428b818522dd10a6299849500ba10a465b457583720a3c04190c522c206e4041805d051e431487680c3004a15d41eb8f9b1976440c1a890bd178d440e03591018d4a36fc6bd80eb22f932ee0dc808300ba030c36e87db0ec21c5c37a80251b8a3fbc7d580eb06a2079c88083fb11ae0644133840d0136067c13b80af19ed15d687680250c9219042cd90f10aea15ec4ad8c8d178a0d4435285ed1af645b464745758dba1f6c38b86f5037200940418dcb19763fbc1a881e7178e06440ca8267178a1a8c07b80f506de17542ba8f5ca18b15cc301806b0c4a45b46b18d77055a32b60f38cac9b43079c5e38191032a099c2df85c50d4603dc07a9102851f0a3c6d0843d088210ec8628faa9b430a3c6ae8da1004a020c02e85330a5e431424a853521da367c89d86490c820f5c8a7857b0b361d5464687d90bda1db422c51818fb61d82147cda1004a0a3c21e844108760a1c7d5428f83723684012808300ba14cc24a828721da030c36e86df0fb61f2c37a87170ec21d5c376914f051e32dc6b2806b1f360b0c0c2912d20f645fe073917d811a0322147c533092a009414380830372017406186df0f961d5c8a786dd0fb61d8436d87d90eda1b1429785351b62114c206828f1b5245ee0478406851f0094041826b08261004677828f1ae5453e02e8428850f15cc0358f9b21860a1c89ac35111ad3686012808300ba36848bb91351b3635746c981bb00d63e6c6ca917b21da367c06186dd0fb61d848b583a3002e453c1f3517b8c06181c8b6856b1ae20a9c8b95177887e10ec83351359b4245dc87690f1010606e402e9135018545a6186822ea26b1b743ed86f50db61f6436281b9004a020c02e913522d20d448bcc195000601ca8b4cf9b0dba1f6c3b08025010645a47f75177804a15cc301860700d615ac8b69177219a35628bbc1b901060ab48b9c05d01861b6c3ec86c500e600147fa516d811a09c416780c8a2d710041fd8d7108260a3c67651698d4a36dc6bd83fb051e104c67a51619ace1a946b551358db61f64362826aa1e336b43528db09b430094041805d0c9219041eb843d0ae643b42cd8da11b3635746cf81bb0af6030c64686db0dbe17b43ec87cb0eda1d5c22c8521085136861eb857321da10f4041805d0372030c0738da1011e44d26d0c6df0f961d5c36e87db0ec20f5c21e8025010636848ac90f104f615ec1fd84010826456e6ac828f19c943c60128fef219b0d445d74da1875244da214c3d707b20f7c1d183a91ffe09ec6dd431399da0a3c6b841ed837200940418015075206541a88428804b00940f683130196033406a85791b42100e044901a862700942018313219a43240044403a1e2100c18985e9008d0c4e189802503da3272201d0f10bd2100c0f68d9322b63e6c3c350f18626100c01281ed1b3e32748668f6f1ac6361c15090daa19b00940f685790627100c0f6831321e2367c22091610012360415290cca2c328fc0f68403062643c46cf844122424332878c44f0d2e42fc30186071b26160c1c682d30c650c4e0f690f11b3e1104189915ba1da433289dcd930586128c68d8d9901e606dc0b39051818641440a350f1889e100c0f68697218a44ec30186070c6616742c090f10542357a89dc1ed218a113c20190db1b2643347cd843b1b29436e02e8697071a0e44301860707260c2430486330ad616742c090f121b6357a866c403004a14cc0f6808300ba364c16184a31a3636640db81672199431622786990d2e15cc0358f9b2186022451f8ced086a36542f9c4131205100e01281ed0be6100c862913b001215e289dc025219345cc30350c5880617cc0f680250daa011c2bc4db58c92190430186070b3218846b182a11b0d1b961d183a91ffe36ca36ac3d7212507be06186db0dbe1f643e586c50eae07bc1ec45799ede365a201c5f3004a14bc29a8533092a07b4041805d087a100c5e991391b3e00246b88d810556184422c87710ee61f2c3a587570dca0f7c06181890af1100e21e85f3004a14bc29a8533092a07b4041805d2276367c36a8db50312030c86284029b6b19041eb86490b3636d4864513b80ba44e25dac7550eb61f643c8876d0e22116411486090ad617f22f9c02503da17cc64e454397a614bc29986410c9635dc6b8854307220c7425f45f3804a14bc1f781ed0be628fc6ca45f383da01740128533092a14bc29a91391b3e10f404183a907b21d543ab87d90f961db436f845908a60fd42f980c303122ed289cc43d0c06181c3048f7d8ad63df264ecf6f1939444e22583d70a66125402e911307460ea47ff827b07bd444e2259112a193112c84d8f7d87be3df422c440388960f5c36d86df0fb21f2c3b6875708a60f641ef840d0746100c13d50c58dbe1f2c3ab86db0fb21db402e83a920760f642bd84951ab614b430891689b6b15ec2bc8d5a8edf426c5e746d5854a0abc6ad43c5807a0ea4209809f0daa1b4c3e587db0eae1dbc86441ed804a07b406980cd01aa32a46d08089078a3dbc6da4f8d862a170c5a04db59b56368e03590c2878b00940f680cd01aa368404480d3195227a41a880cb0c9219041eb90490ae60f1489c859b2006358c2bd8bb29b433dbc67943c587ae15cc7b78db31b8a170c1e24ca99ede361a4f4cf6f137b33cc1478d7691bf) (ReplayFast.packedGroup 6 0x2ebe041805d01861b7c3e5870d004a3fac11383092165236603b800b004a060465986a51fc62eba3e2c6490c8236c42cd8dac8d3f113c0c1869700ee18c40058025010601746c08d831b1e1a7c0dc82b1011a40940618d5b0dbe1f2c37681eda1fe03de29984b3092a128c6c440778016113c0c18077177a060c07b90db211e0a844f38d5e81ef360c4f390bf21b607b46b64077889e060c5de800b00ee06e40db90011b2603d61618d1a80ef002c22780770306020c07a8d931aba279c1508cad1ae103d607a8351175d03d60c1844f0106017400580770546030c36f87cb0e1a31b44f388d880ef17a40c180250106017434b8d811b0632c40dc8f9b13ce361485f8d6d1b5e356c80e81e7178e3d7c06185c50bfa2f1436e86330cce1f6c2ce857d0dea1e740ca87e101ee03d43e2400b889e060c01286490c821a5c1eb8cbb0c6201dc004800b0b3636b41438d5b0af625962f68c8c80ef113c0c18697197618c4012805d00ee2f4c34f8965037240046cf85330a5e18446d684950a6a3df24b2ccbb00ee2f4c88c80250306113c34b86310d3e020c02e80c30db61b743ec87db0eda1d847f78d9f1ae218441d7896508aa44446ca4fef997601dc5e991190106017406186dd0fb61bd436d87d90eda1b140128183089e1a5c318869f1fde0d443724fef9afe184422c86a50a6a14bc6bd4077889e060c34b8cbb0c620f5c012808300ba192432090ed0b3601dc06181b91b3e36b46c0407787ae1904324859b21da113c34b86310db61b7c3ec87cb0d8a1d5c386914f092a14cc6a78dad2282019c03b4dad8c220a1a03bc49500ba35ac8a0807300ee00140af82270612056a6a7cd8121fe363a65dc3d7089e060c8498bbd8d2e2ef25d7c025175d3276041805d0306430406186df0f961d5c36e87db0dea1b6c3ec86c504b200946d788d5032a03b400a800301e60f6403890591a3131b6041805d01861b7c3e5870d0dba1f6c37a86db0fb21c8c36280251ab235c48b980730ad6000c00285fd032a089c304837305891bce6ca85c319251b96012808300ba45e234fcdaf1b1e2f1c2fcc5ed179110466c5849d1a310fbe1eb8d7b1aea345c1d49029093a1bcc3ae83d8850f324c2fa8c8e83db0a9c6ad4183804a0acc1438069030607b41e2911f22863f641f78d9f088e0eb407580c90bee258a1f7c0250d3d0f160f683d7088611241d691470fa242421d6cdbf1b660fbc29741ed887a110421d91771f5614bc85f83ef1b51060e0c181ed037228fc64e900083db28fc0f68183050e2f4c03482b3004a020c02e91432242030c36f87cb0dda10446d683c5075910466cb8d9f01d6451c65d43ada1d235fa1a6c6a5196507b60c1828717a6009404183d703da0dc41c88309063a353c005841101e60d341d685330a8612541558cb4869b0f5c320864b0a2e130c1a6441183da0a1c1c8831d03062f4c012808300ba348468b91470556347c06183af23021b721a6c08301e6127463685f9196907b60c1828717a60094041805d069a446406186dd0fb61d840f690bd010601741438bd303060d3488c80c300d200947f783c586a2235c35280c901d637121a6c2b300ba180c30387d1226615ac6cb86e5055241fa0f6cd711b2e367c8a383af1b29060e1438069004a020c0f681b9036e28fc07390011a36032429984b30112023c46b8d9319da36540c183c483db28fc1438069004a020c02e81ed2242030c36d86df0fb21f2c3b686ed069a10446d68d9f1b263e6c86185751b2936b65e98069004a32cc299869f1af3125402e8d730966128c68b8d7901e6059c0a34cb39b5a35ec6e58f9b06a243946db4411a17e45c46d6434d8106017414381ed2242030c36e87db0ec22f4c01290c5082232cc6b88d9f1b263e6c1a68d94a18b0a1c5e98069004a42fc6c98d730d3f0d4446b90c283db0a1c5e98025010601740f6869f2232030c36e87db0ec242f46b88d9f1b360ebc29783ef1b2942f636f87cb0eae1b743ed87610dea0a1c5e980250106017420485330a5e12541f783d9217a00548974409804a020c6e58d7b08120ebc6db469f850e2f4c492869f1b35249602e85330a5e125429a91388d3f00948668d7a83db0a1c5e98025010601740f6911901861b743ed8761082235c46cf83af1b2a023c8834411850e2f4c03480250302039c06488d70d4a3f8a0f6c44f050e01a401286990d2e07b407380c90112023c67684351b2a0fce209892483db0a1c303856b00d20094041805d01ce032404788d703da0e0c06143af875210021d6c3f31af50d4e3628076869b170c8b58bc707fe0eb41d78353069a1a7c2088f5ca17b1b7c3e5875717a6452c6ba4fef8d4a3fba800c1b90376366a0f6c6df0f961d5c36e87db0dea40ec8ac81ed1b29353e869838c850f28fc1434a039406030a147c2a71fe10a1e14782871b2e03ac01287d11b3e10a46c9806b1f3632ee6ca8625819215d604690dd12c510a66cf8d5d0c9219041eb857b0b36256c4ae80c8850f0a3c012864d0c8210a42ba82870c4a45d47cd82c3065a448c8008d4f062a17dc5c4462587ae112c84891471b8915d62ba8fd91b96112c22390fd21e115d62b986031f3618946df84451b6510a60dc8025010601742ba828721da030c36f87cb0eae1bb421491131aca15d414781b901060174012828721da))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc13e8279084a0d4c89686a50b8632cc1618da8874f098407b800b03da020c02e80f5030601bc5e990f701861b743ed87610db61f643688025074e365c6cf83af1b2a023c80190e119d90e9e13080f7001607b4041805d01ea060c0378bd321ee030c36f87cb0eae1b743ed87610e2e1bd40128351178e235c0ca8191002a004c078819f04ce09dc13e8279069a0d4c35285f520e210221a9cd0f19ee355c02b86f2869b2f1c34b86310bf23712130c0f7001607b4041805d01ea060c0378bd321ee030c36d87d90e4600946bf8d7121ee0e841cc8b9517fd03de00581ed0106017407a818300de2f4c87b80c30dba1f6c38b86f501ee098430390bf0ad642046c9426180d2060c012808306a2235c0ca801304ce09f45de911b0c0e03248a6856b01be42fc8a98cee81ef2f4c30390bf0ad642046b9406f801607b407a80250106017407b90ed01861b6c36e86df0fb21f6c3e586c50e461bd438b87610e1a09841a6806f1b2635746cf8f9b1b2a41a4200856b074e3dcc6c8406f804a002c87681ed01060d445e381950026099c13e842500de35f46b5406f801607b4041802506a2065400180ed11aa01747f8906900de0c243e2815f02ae44c21a6c00b03060d346cb91051ae10d36130800b03da020c02e80f721da030c36f87cb0dda0d346b58d6519590d36130800b03da020c02e80f721da030c36d87d90e4603d4012834d011a0d4c3a987c58bea17bc6c48bc68ea703d4041805d01861b6c3ec86c5196e3eaa1a6c26101ee00946bf903507da41ec1a64353811a030c36d87d90e46280c7fa830903c242cc13982770579098600581ed0106017407b90ed01861b7c3e5870d0dba1f6c38b86f50db61f6436280f5030600941eb826106a61d4c1a88d5d21ce367a3a9c6410c92166c0128083178e235c0ca8191178a004c078819f0bea099c6878da704ee09f402c8cf70de7037c05443538c8203dc32483d70b3643b400581ed01ea0094041805d06a635746b88d9f011a15ec6468ff503c217b434fc27304ee1aba1a9c00b01ee07b4041805d21da030c1a9910b1ab10d4e0128183001603dc13086410c920f5c2cd81ed0106017487680c30dbe1f2c386910507ae35fc805857b07022f12130c6410c920f5c2cd86971ac618c46e2857b12ca323a07bc00b03da060c041805d01ee0d4c86080c30db61f6436282610d3e364c6ae81e71ebe3dcc82a8d908d3f020c02e80c30dba1f6c38b86f501ea00941a888d7032a0644009819f04ce09dc13e82790d3e1b9602e80c30dbe1f2c38686db0fb21c8c7f88f5f06f233ea130c00b03da020c02e818306a6430406186df0f961c3436d87d90e4603d40128d631b2e079c7f88f5f061217f4859826086a7002c0f680f703060d4c6c989e71ae10d4e00581ed01ea0094041805d0c9a190415180c30db61f6439186030c120b1419290b283db06e42bc900081ef03dc0f68183218203d4012808300ba030c36e87db0dea1c5c1a98d5d06a2235c0ca81910026067c133827704fa09e434fcce51b4a351a1a9c6df0f961c3436d87d90e4601747f89069061215ac2b885fd0c12188416290b31b3907b60c1800b004a19343208d9706a20c941d090b3174503de1eb80f50016060c07b91451b6a35c40dc8c6c81ef03d40058d631aee365c156808d04ea09c40dc81e104ee2eba07ac18301ea011c07a800b0306361c041805d220a0e443038d6d061215ac07b91431ab63dbc1538d8b0376280a07bd11b1b0a181c2b5805d07ae0ea48b183db1a321d543ec816506a503d60c18025010601746c081b901ee363c15880c30dba1b7c3ed87cb0dea1c5c3b086ed01ea360c4f881ed17a644ac6b641ed9b02363c0dc81ed1ab503d60c18d810372020c02e80f71b1e0ac406186df0f961d5c34f8bd301e91a7e6c791131a9d03de0c18d810372002c07b8bd301ea450a07bc1831b0206e465880250106017480e8d5b01861b7436f87db0f961bd438b86ed0d3e360c4f889e701ee35b46d78da11b151a7e0c18d810372002c6c383d7228a03d664e8d6c8017060c012864d0c82113c00580c1087a110421d91771f561d4c86d869f1f360b0c6ca8d6101ea1b8a34fc43d087600946c98da922ae43348b240f5865a347c03bc351062a2cea005c18300ee011c22781830d2e01dc318800b004a020c02e869f01ea2f4c88c86f30372030c36f87cb0dda1b9430886a5179232cc1a88d790a651b9603b80f517a64464041805d004a002c22781830d2e18c434f86f30372030c36e87db0dea1b6c3ec86c503021b9207ac69f089e060c34b80770c62002c01287c511b206e40db80f52001236603b90ed0d3e113c0c186970c62002c012808300ba23646cf8d5d0de618446d6808d0ad61abc7fa8f7d84ee42da46cc07721da020c02e80c30db61f64391869f089e060c34b8631004a23643088bc91b130ddc16248d991b2023403b90ed0106017406186db0fb21b14005869f1f5635ac65bc0730106017406186dd0fb61d8437a80250076001c0018005007a0fec0c78baf19ee10340cf82770161236603b90ed0106017406186df0f961bb436e87db0ec21c5c37a80250016113c0c186970c621a7c3e28f9b11b214cc6b28cb720f612cc24a818522591bce6cf8d931ae218447cd86f28dcb3f8c3724cbb84e235c2656c6a51acd) (ReplayFast.packedGroup 6 0x34ec69c8d2b01a61b8c29984b30946344469f81bd21d51b8e0058d3913ce34bc0f380871a62034c07a8d4120c21b9236ac06f0dc6022c0ce80270daa41b45de49259ac2347c68488df862a058480747518016190432580f50e5314cc3c3852e8d633e5c39441838752110c043901d0116067407d80ed1fda017406186db0dba1b7c3ec87db0f961b1435886ed0e1a060c3a888d99a2a33f4657910c8ea3022c0ce80fb01da3fb402e81e7003200fc67c83151fe1060e045819d01f63fb467f8d1703063562371c06f001634c469d82a3010e1b545de86070ad6454c7b780f4875f430487b8d6c83070584305406f8016045c03783af1a6a367c045819d006a060c2e187248307060c1d7c06f0d321a5c1d78bd301ee1b8c379844f011e101c205915f20910ebe00583af0ea2023c7cd88d5881634e401a819c8ea30ebc03780f70ea11f1602e8d271afe35ac6d881bd062a079c2d786ef0f661c3c117856b07cd1d86045819d01f603b47f6800b022e017404384470b86356467f8d1702c20c540a286ef0f661b8406180cd1f2e339a201c00b01ea022c0ce80fb01da3fb402e8d7f1b9616bc0428fd90dde1ecc370840301851d460058d390de601ac8bf43af80de002c02e83af0a6612543b083ed011e101c205840d006a0e8c1d98fdd1a6e351413f804308960f843a887548ec30ebc29984950a5e0f5c03790ed0c82192c3b08fed0f0f151425f476187ae4244005805d1a8a34ac69d86f30af60ea45cd83e11a521d6c0f190e2875f01bc07b83ae8ea7022c0ce80ed1fda002c07a8d27228235ac18a8cb50807033420146f380164422371c00b022e34f46a2914721511b6635290668bf30e9c68745af80ba349c68784251ad515d60de8d271a3e150e2e18d16884b0c547c444039f2e33da1d7c00b1a8a0d363528d4080df1f44005834d00de1f440058409075e100c30144098d321a5c0458089011e338421a83f31a75100e16a90488803127488643ad855a3562037c00b00de03dc69a406f8fa2002c037834d9a7a03de045819d004e430a037c00b00de03dc85f834d1a7103de3e883ad0c0e15ac07b82a904b2002c08b805d0d321a5c2b98f9b075e022c0448d2b1a7610d421d83f511960e1487a43af9b4615ca037c7d1075a180c30486070ad603dc15480850016017421e892501ea030c03786db0dbe1f643e5876d0eae452422a8d411b6e10340458406875b002c06680d519e63e5c69e43a7807e443a07bc00b01ee2f4c697834d81160c4e073904884c30f640c9c7650d89060e0058d351ae2022c4f740f7801615cc301806b22da34bc04590c280df002c08b83f500dd03d60de81c11a4a3fb46a0406f810e017401280c30ad61b6c2ff87d90c12064a012c05d010e410481d400b8016032c012806f08061ca2037ca3f004b060c012800b01a6033406a806f01ea032c07b8ced1b3e02248018d950b86258406441919aba367c32486410b36364c2bd8c8c81ef002c065802503060d4446b80f68307002c06980d500de060c6548d4e8307002c06680d500de27a4189913f001603348ad80d513d201bc46f80250306440c87841838c9219041eb857b0b36256c88040f59b0e365c6e289bd06a21a945e385c3075901be03787d10016035406980f51b020d4401280cb0e52022407bc8d5019101be00580d5019a034c012864d0c82361c6cb89bd06a201bc11d82431aa60c043448dc115ca2f2c17d833f0d0a342c4dd817b1b7901be6cb864d0c82358c192830d1675002e0c18261008e0984037800b03060e341c886070c060e4c184860901ee064488d823501823dbc1a683a719c6359a1d3c05d1f310d366c284451b1506460c186030c0e1a5c2d740f781ea064407b911b1aea1114832426180de009413083a71fb20d341d78351178e17dc7f943af80de0e9c7ec800b0f0e367c6cd8f9b089645d21d3c26100de0e9c1d78069217e446c2008d9308863652200c603223600941a8914d178e235c1f880c908be2eea1d7c06f0016100487783ae880300940c183ef8db20e841a943af8af2366a1d3c26100de002c0c180250c9a19046cb8bbd06a2358c1d38dab1f3636cc222916720e60c541968b3a874f060c0378bbd0016110c2248db3174a36fa1a9d0b321a9098603782611fb20d347f9844b088e3dbc833434d80de3f640058dc51b7e112c22391751f3636ca130c06f030606446b88261206a0fb422286e31af509868b290428323455c4f3908881eb361c8828d6c80df060c037804700de0e44303823500de060c00580f503220a7c130834d0c0618241c68393010601747b78d6703763f9a1a6cbbd1ac5098607a8191053e01bc0f6c39106120e341c9805d1fe21c243ec8723200d0646037839106120dc407a800b0306017407b911b220a064485f831d0a860fbc6b9419181ea060c005806f01ee441485586070ad6446c6ba83910612020c0c0805d0c9219046ac8f6f0b32423c5018c87208903de1c88309071a0e4c02e8d77011a409480482751ac609dc0f082a118e901be07a800b03060094041805d03da01bc5e990f701861b743ed86f50e2e1d8407b8261074e06446cb8d9f1b263e6c6ca85750b8610041ff8015002e10340c78269033e09dc13e8ced01be02ba0c8d0f703da020c1a88bc711ae06540c8834d002603c4079819f04ce)) (q (ReplayFast.packedGroup 6 0x2c004806e813f002c037809f011601a480c827f0719027e037800b07220c745e980bb208a1bcc51f90c8801701bc0b080fb011e002c04f91551a5d027e04f800b1a6234ac0378047017602d405e81ed00dd03ee0a380fa82c33fb415c40fb813e02ec05a80bd00de002c02e8d2b1a6203ec046900904ea09dc1c6839103c2408a07dc00b017602d405e806f0de607b469740bb80de02ec0b080fb0013098400440fb81ee02ec03780fb02c20e4418e8309071a2f4c0348f9b011e002c02e8d39207e34bc68883c502ca05b406182ab1a8a0b5c301416d80ba416a07dc0fb00dd05860a380bb013e01bc0058d2b1a620a840c1804681f705b451f86b0817701bc07d8391063a2f4c0d78291203240f40cf834d1f2e100485280bb0016045c6808d6d19d200fc0b0825d16f9100668c829f1a2d0d3607b829180de0e3400581170de634bc14f826304ba34c43019017059a215a0d7c06f01f60e3403481af0116406413fc1c9019106be03780fb07220c741848bd3001634ec379903f1a22027c698905d088642fc69c40fb80de193432080fb02da3fb480a416d81a601bc00589a481f701bc326864101f60e440b68fed065105b6037800b1a560a844d240fb81f6051e7f682b900dd03ee04f800b1a6234ec69580fb088a10ec6a08f6f1a7903ee0058d3b010e01bc02e80c320621b7c69787cb0e1a15dc1c8409f947e01be005816d1a6a022c0ce80350e4a002c0b6873b1a6a022c0ce80fb1a0a058403786b12176045c043809f1aba2f4c6b883af0b86367c0a381af037e43246cd41af80ba40b20a3c443217e364a04fc087001605b439d8d350116067407d8d0502c240640cf806f0d6242ec30586c70fb61b4c0a381bf1b3615e47cb8ced0826027a0a3c06f02da3604005873b1a6a022c0ce80fb1a0a0584358860b0d8a1f6437486db0542021c076805d0186051c22284950a66366a0b6c06f001601740b6808f1f3606bc0348bd3075e098413f80b5017e03d4299852f1ffe101c3a88495074610347f68d311a7235142a383d91a7a1d5426083a684ff3e6c047800b11aa023c148827f06990e9e3088454869b002c02e8d311a2240fc6a280d30896030c36f87cb0eae3ffc1d183d9092a12742998d408523002c02e8fed1a6240fc6a280d30896030c36d86df0fb21f2c36287571ffe00d41d183b31a6e010c86b426180d245745de41af82da3e6c005805d035e02d405f80f50a663ffc3a8849507460ecc7f68d371a72010c1308072835f01bc80e816d1f36023c1f6800b035e27c469c8d5f01a63fb40ce80fb0dc906be037816d011e06bc13fc19d006a102a0d7d01d03060fb4005805d1a8a34c4695827f0896034c8b986bd001e08a20c1cf9b001601748ab8fff006a0ecc7ee8d371a6234e4695903f1a5e010c06980730d8a1f6436d8709018641a421e856b0ae234f42fe86211a8505b600581170daa05b45e986f31fda15d436a816d17a61bcc045819d01f601bc3588fed0016045c85c818300ba06bc7d58d1f1a1235d401f8161010a238481341af8daa05b45e986f30116067407d806f0d623fb485c805d010e06bc14880c2835f002c08b8bd30a86017436d87d90d8a06bc2e183a719fd06be36d87d90d8a01742fc416d83061b54037800b0d321a5c876834d01163fb480c819d01f606bc0de80f51a32349c68e8d1f0a6614bc7b78f970946071c3188d21086a337c6918611082605b44ef41af80de1b540c190ed069a022c0ce80fb0d623fb449286d521da01bc0c1834d1fda1934320832d080206bc148c445088e27aa0d7c6e7010e022c0ce80fb01da1ac47f6805d01861b6c36f87d90f961b1437685af08220a440d78d15221e33f2148c08700ba030c36f87cb0e1a1b6c3ec87230da209dc005811705823fac2f590b31fea08b41fa800503c60c540508d130522337a208c05d1a3234042128d5a8803022c0ce80fb01da00d40138fed0ec21f121a6c00b1a8a1bcc6988d3b1a7234ac0438447069a06f407a82c31a210d36069808d0016045c02e80c30dbe1f2c386834d1a220c5450182270bd6078434f434d80160b0c1a641838daa01bc005811703062f4c3798fed0d6215d437990b908023fb41eb86410c961ca2200c6f30116067407d80ed1fda0f5c848800b022e0174208808701861b7c3e586ed0a8610042e19141221a343a200c05d19fe10046bd45438a86349a208c05d1aea347c6848db7010a058424e9050880736146b685c31b1d060e1eb86d500de43b43718fed0ea201bc36a90ed0dc619047f683d70c961ca436a90ed00de1b8c0458fed0d62067407680fb07ae424402e875301861b7c3e586ed11b21b5403790ed0dc63fb43a9808b033a03b435883d72122060c20186e704ee10423a9c64b0c820f5c26186490b36021c6dd8d1f1b6e09ec24e894c88230f5c32086490b3601743a98feb0d5e15ec84d83731405100e6c290b11a3210440438cb483071b8c35883d7212201740c1913d0806021487946e387ae1904324859b2122002c34b8d451a7634ac2bd86e301ea3dbc31883850edd1b8e2bd8087001634c4069805d061a280a36ac06f00161b543718069177a42fc69c808b20d91b8e36a806f0dc6022c7f6819d0d62009c07d901d0d2e181c30180c901d218cc2c08d5f0ea21b9668e88df1a0d1b8e80e800b1a62) (ReplayFast.packedGroup 6 0xe8434b8f6f0c6219343208d5b19620c9418680eb0fba0ddc130416186a20582078d01d0372020c6c78d6b1b8a018421d80d701861b7436f87db0f961bd438b870d01e202340b683991f7a3df411340f18012336407081b9010635fc7f181e704ce09dc13e8cf7213a01440cf80f11a1d09762808f5c83db00246648cd306a2170c5754185801644dc138800b00321934320825d030a07b46b38cb9064a0e6418680ea80ef002403b427180320e82130c5ed168503ae1a98501136617042dd80eb166909760f68dca835f01848b44195811a1a5c36182708017006434b800b011a40e2005c0190c9a19040058d851aea0d4419283a103160e6459a40d181c23dfa048c0d7087e030a005c01901a23dbc0ca81af04ba09ec1f78049035e0d440748f6f203a06e427f800b0fb61d1c1cc806501d23dbc0dc90d1200a0242005c0830dea1c5c130800a84f73dbc00c80091ef20fba12ec351003240740dc80830d2e0a6412e827d019e29ec42a8a8109fe0fdc6b380c303ce427a0d7cf6f030906567b781ae83231b84061418583da362a068c019203a06e4041819101a2358c6ac8d5b0876035c1a881850a5e0654148827707420e644618fea832b356c6ac8d630d321a5c14c843519ca104c13e8a78830b07b46b340d18032064403081950a5e03440c2827b05210cb621d8c7e852301240708065213a071c03e427f8c6616642fe427b83ce0d44030901d010609dc13387190f960c3481941858a66125480e81b9010635b46bb80d704fd034629984950a2e018480e86990d2e0a6421a829106a203446c38cf304fa2a0453d83f514f1034603081b9010610ec0688ce901ae030c0c286df19be1f2c13d904e81a310ec1a880e100ca0344209818514f209f41408d192146352a148c533092a40740dc80831ada339c6bb80cf04ff10ec0618dc90dbe35cc3e5827b875241ba0cac061203a06e40ca81af06a2079c0f68dbf087603840418d8b01ae030c36e87db0dea1c5c133826184ee4274028819f1a1a03c6078818c835f07b46bd41958d321a5c14c8435032a0d4412e81af1b0e36fc13e84ff14f5097667a81ed89fe0fba0d7c41314f22eec13e84ff1b150656326864119ce35ec6bb84ff08262eec1c0832516d9064680e81b9010600246638cd31992332c03080d708760d440f380c30dba1f6c37a871704ce09dc13e8279197a3314044805300a2036c65f80a901e2067c0c641618b8642820a3c06120a5006687c801881f705d40ab40eb869e0d2c3508f5c8143038c064409f81d6032203bc6a519ad01be7eb80a080331924320801900de44240dc81b7200236546ae8d711b3e346c16185c30b36364c0c8857b03122f32037c0771a6a06f407a806f1a2101de0dc81b72002346c037c2c30ae50066037903f0c9a190404f832d00ee442407d8161003236546ae8d9f1a36170c18880f300c20f5c5c4911d0a6612547fe814c80331934320832d00de0d4400c8d611a3e36ec03081e701e60c545a086a50bea36dc11785330e2212543c886f1029900663268641065a01bc1a8814701c6006418681ae812313fc89383151acd00661a8889d113e2cec5a083f709fe150c2e183f901e635ac6e581e70a6612540c2814d0dde1bb43d987cb0d721c6c37b801904ce063401d809104ee067c0548cf682c303ec03b864d0c82027c19686490b3605846ca8d5d1b26367c68d857b0b861cd20b0c64100ee19242cd80fb2212193404f832d06a205846b08d1f1b7609ec18a8b3e82c303ec03b91090c9a190404f832d06a2051c0b086410c92166c0ca81af861e34520cac3151a3a349c2a1839682c31904324859b16822cfc2e18d6b1b6215c41268dcc828f00246638cc11f1a336207dc0772212027c0378009199235c46ac8d171afe01840798315222e14cc24a814d0dde1ecc38782471a92078c11340778c9a190404f832d00121a6434b87d100ee045c69a8d3b198634ac6888d3d00ca038c18a80c9011203ec20440778fa21934320809f065a1a6434b81470ae601ac1eb80772186022421a81611b2a15e42f98cec82c30d4444f88d711c6232c1fa818a80ef1f443268641065a1a6434b807701c60324044843502c2365488e8d9707e633b20b0c351113e235c47188cb224e0fd418a8d6080ef1934320832d0012331c6608ccd1ef201da0a3c7d10c9a190419680090d321a5c6648d711aea356468b806501c60c540648089117622cc07dc43507ea22a204fc09f01f644240b082c307ae051c0718067032a365488e86251b3d065616183d72212065436c835101c6019c2e188e3019106561a882c307ae038c033912511ae03220c1c02d0191058632086490b36051c07181831b2a35746c98d9f085215ec2e1816083071904324859b01c6019c1a881831ac236a46dd857b11b603220c1c3510c8219242cd824d0306170c5e6875f1abe15b46b441838c8219242cd8d6b1b6237342b88bb282db0c346b54161979a061c84c8a42828f00243248641198e33346688cd906a2170c5e38f790586166c1cb8cce81f7027c033800901ce15cc06482c3003a051c07d8cc2828f039c033900481f700247bc9135199902ee84c8f90813f002466480e300ce05d4064801d00f901be03782a9054e3572037c3ad1ae1002e133801303ce06546b084ff1acd00260378a3f013e))) (q (q (ReplayFast.packedGroup 6 0xd363d9873686971f6c382432d8fd21a52192c7e70d290b2e3ef869485871f9434a42bb8f9218fa148c7c30c7d0a3e1a881b905520e1a143c061051d09fe079805f059507f633a81fc8163022405840ad811202b213dc0691ea108e6034823884eb023413a426f811a09ba139c08d04e509c603583e682af019c0ab415b80ce056a0aec06702b902ae04480aa8153022405440af811202ba0acc06702b1065e04581968337022c0cd426780d60fa2130c3b91f2507b60278f86833b01a47a340098012335a0cac00919a9062e0048cd0830b0024667416d8012332a0b0c0091981045e02480d91efd03ee2f1869c81ef019c0b9901281eb1f0438f40f180ce03ea075c06b07d5030e3c887488177034c86f407d8622403a03bc30d061e3a2200cc74b0ecd002e004864d0c821a5c00581811fda01dc1d08327022e00646688d951b0a347c85a8399166a030c5e98d7504be02ec03e40c38c9a19040058fed064e01dc1d080191a3e42d46c28d9507322cd402f82a30302045c6b08f9719e2033c06181951ae9030e7f8825f20410066005808b001206740138019199a0384064407d94ce0ddc5324019801601dc03e80e1003101f604390190356067c7cb8fed0012332c6608db9197a32fc151805f037a011403e809d0da61f6c36e832d0186334c2228f6f19ad01f6004827704fa1b9c664407781ee002a00cc08b033a009c064400b80121934320869700162f4c00c8117195634d469d8cc31a5e44242df85c500ee34c4122823d214e1a241d08d29052e0c046a0839904f201f452786a309fa29d416f835f1eb901de00c800b00120904661401980162f4c004864d0c821a5c00c8ccd1b2a35c403b8d81048a08f434483a11a9a0a5c180827900fa13fc6cd90a701d501f652c8abb067a2a3203bc00900f900660058bd30c9a190434b801901e20d4403b8245047a1a241d08297060206140b68f6f0c66429c0c581ed064e058407a41ed8c821a240ba839917522b7c19f89b6831736342018d8f195218345e841859b0a062c6a8416d8c9a0c041a8818502da35540c5c39904f229d20c2cd8b02db13fc0b640f59a4e0e641878b3480ef03c41a8801900162f4c0048ccb00ee0e8407a8399174503d60048f83177901de0048ccb19a21a5c66c80771ede18c40f640f180162f4c00c83af037240fc004864d0c821a5c6648d6d1aea091411e868907420a5c6a48301073203c4024805119fe0bec5808f8720f103c667386b7019e2af4546885907ee3faa00cc00b003203c4120835100d200246688cd90b86238c86140198016002400c800b01e209041a880e7209603d20b6cba317960cf457240f580121f4466980e70d321a5c65e84350826232c82440f1801600245e98241199103ae6cf85c31b3e2f4c6b88d810012333434b8245047a18bc6ce8d4d052e183c13c8ac0817708f414b4091829e042203ec241199900661208cd08017193432086970032002c69a8d3b1a6202447b7807d1a8a18c419283a102d901f66988f6f1a7a035c6958061010e34d480e852f0a6614d424a83a100fa0cb40de8d11058644e469c407d8dbe1f2c386807c8123002c69d8087003235040048cc301c234c46958d350c9a1904325809107420c941f78399061a149c28e8b4d16a2153405d84bc8123350469a80f51a56018480e8d311a7a024436f87cb0e1a0e8403ecd2b1a6a1934320832507320c3445188dc8017006400486970106002c6668d951aba360403082a101d603c47b785790c62061419686df07421f2c376807d02be05d468d831116a906166cf8d5d0c9219040db8d1b0586166c6c98dad0af606243b740f181d600246668d5d0c9a19046cd84ff03160c941d0824b02f235341808d0505f62b4c57b8311066a346c0ba89a281d735746c082a100c2002466680830c92190434b81851ede15e41308d4d074203ac0db8d1b0586092c13f40eb8a5e14d42bc80d70876002466680e1065a1b6c36f87d90f961db43ab80eb00fa1abc22b81c704ee104c07842618a661254297853501ae10ec15080610106078c13081b71a360b0c6c983a9176a0f62130c1e301ae10ec150806122a106166c08d5d2002366c27f83a104c206146b8808d228a09d4303858103e609420c2c64d0c820c9427f84451aba0024666808303ce099c0c280cf19da01247c28d990d1609c43108d9d0d0a2e346018311066a346c0ba89ec84e32e2c6008337192d06160f384ff088a0a8403080830c9a190406181851fea1abc36f856b04ee09f43e585fd19da1c3431080511fe21a24181832f066e2ca2133cd5d054201840048ccd0c1217f42b58ff5019e0aec6768b4f00920c4406881751a3509866cd90010012333407082a100c2020c6cb80910dba1b7c3ed87cb0dea1bb41308d1b01e60c440c78145033e057c0eb426181c202ea0c5cd9f1b02192432086970c5e165c6ce860f050d0616041844509fe3fac47a8ba317fe09dc12f8cba81e3427467640eb8876182430a85fd1b3a15ac2c085331b26125481b400b8106006400481b9203a002c0c28f6f01d633446b08d851b7636cc030844101ae030c36f87cb0dda0e8403e815f02ea347c0c58b5480fb038403281d7212e01f2075c00b00321a5c0c28f6f0c62193432083a101e203ac192816d873205b45d3838116ad05b62f689b281d7) (ReplayFast.packedGroup 6 0x26f21bec66505c2061c1b1802d01e205743ab8657027e01fc046808b06fa0d5c39f8743084a1e0c2a183ef0806101c1968317034a0ccc030872308de134c28485051d72378c343853f082e147c28d82a7019a184c35a47238ece221a1bec02d01e205743ab815702be0df41bf872309a60dc40458333061a1a1444383070742092411d8eb08e47023c044807f005e022c7318ec71c6e378c186804500ba03340388ead0d8a08e439184571d9a110c2c88ec493cf20e44efc3330ece20d24dec333112126ee2ce89b78432094a4d9c5d511752696459833711e9264619b883c924b147428248f791be00b40ab815d02ee24944c888f7005a055c0e2838891ef071447b49918112022c34d80f7036923de047800b1f820234045869d038e14544d2833711ee23b447a899111f52696047808d011622b445a88a9116622ec269899187ea3c2c78c83511d8d259645684d3116923de47784d311ed25864b088a3067a21d24b0c337066621f24adc8c112022536197889a924b00b40ab817702ba3f0446f81c501ee1e144608941120219641b9835d05c20cbc44d8307042621c4100897891c30cbc43c474b8e961f8a3c7c78f0901237e44f802d02ba055c7e388e7066621e446ec0f70ecd23660a9847309163dcc25f46e18baa17d416587ef119508062ea825f0dc107fe0ff82010ca91c467a284cd0a321e2438848d78a8a14c23f3c0f30fcd235609383069197199c35447eb8fd61f32209c413081e3872461c6190d821f520b3ce2502ce383a44ec0e901b6388a42cc2a1054a399a2f8c27d0be1215602b81388be302742f88b268fe3164411c47ed88de3d823f4c40706491f9e02f90508fcb016c01c47e18cf61952134c29f03ca09e413447df889615b41ed47dd8c220b123edc4a304cd18d620187f30f1a0fac2f685c70c6a1a9a3ecc25f0bda3c1a3e9c7c70a421dd43e8cf4d0d4d1f2e278868e8f9328941b48ba08f8f11b426384828f8b11b426385211f86120a3e1c4c70a421afc3e0c53b0f6f101c3f947b58ef21fc23d9c50b0d391eb6285848a827b19dc39d4137827a007c09b47ab8bda1aa23d3c21f06011e961dc82708f4719643c784868f431774319479f87660f523cdc68d0c86158a3ccc5b30d1d1e4632885668f1f100419247858cea1a2a3c0c46d033212023bdc21f06091dce10f83068edf054c3b6c67d09851dae33e83268ed311cc247476784320c1a3b0c5630ebf192434e45cd85860fac2e643b58c9e158c2b0805b076a0f523abc47309191d5617383048ea70f342b3475187de0c923a7c67d02a6138c25e474d8ab200e23a5c77909051d2622885d708391c162ac87048e8f0f5c85647458bba1a7239dc5b30d111ce685682df12be0d6a39bc9910d0d1cd616f835a8e671e0c3d54731858e0e82388c7950a7501de388807706223b8a394c3c30ac1142623785088e4b01843ad907d1ff2421c00782288e47021c22384568e430154055471fa2f63ffc1d98f808e371c7c0db871a8e3f1c7c74081bf1d851c7e0de81b903823a1238dc1bb03723a6a0e5c3a903270f6c0c98072832f12ac0cb81cb0a55170602f849d0b823e540a6471981a601ca38bcebf1cda06847234049809202aa388c0771d311c362f384368e130c3c0a2470785b2188c12947058aae00e22c6c08300c20ab40dc8ffa8b0f161c2c68654877b144c34e43bb877a0eec32a442d885a1a72381c75d07b11c0634f83d48dfb11cc24546f785ce0c0237ac51501f51bce36783ad08b11bbe18882868c5318a434e46ed8a221a72374c6c70696082207ec135027a03f41804207808a081a373c05b07a91b962b58270840f0a0410346e3803e3dfa370c6d106a91b7e1d88f928dbb0c4413f901104591b6e188827e8db3178c73946d589663e4a369c6270d391b464af90ac8d870ec41ea46bd893a053235cc6c900e51ade7ed87708d630e4c1c446a382d601c2068c04d01a11a8619f87fe8d3f0edc1da8654898301c4806827e840f079417d8269040e130438c4695a1061a9a31fc4070a71189607484648c430fcc192432b809a3dfa191c3230c8e0caa1a2d07707b50206342834480df0204037460b80c23fd22fec0591f15012e0258f7e8bf3021c8a94025888600922f9c0630d7917160428b308b8311147b645af81022df22cdc5151f3d15e62898fa0813f01ac04f407380ba01ca03ac05d00e901c602e8070831b020c0c6422780c2089a134c08504d1063e041818e87bb018c1ee43db80c60f6a04ec08101390ff604383fc87b3018c1ec43e180c60f821efc06307bd08ae030822a845f0184117422980c208a2116c0610459053602f814c8293017c0a4414b80be052a0a2c05f02890fee04383fa87ff021c1ff40a38102028a2bbc4511e850bf632d82fc890f196424344858cb21212241c659090509b6042826c8903196424045758fa61f1a2b9c7d30f01150e3e9873285971f8416545018fc21bf227ec7cb0f4113063e5870688af1f6487d44298e9e1d32212c74f0e8910463a7873088171d3c39044098e9e1c0a203c79b0f31100e3cd878e88031e6c3bd43f38f361daa1f7c79b0e010fae3e087ac87d31f043cf43e78f821da2148c7ed05210f5e3f687a6878b1d2c3db43af8e961e921d6c74b0ee50e5e3c887b4870f1e443d143538f221ce21a7c7b30f09)) (q (ReplayFast.packedGroup 6 0x6840d985bd012620e204bc50d0e81024e459818713661fdc1b08657011e022403f808d01160cb4204840b084a146c43a81a71176097c719835b1d6e39fc1ac82890126025c17282e307ee0fe415181bd0d75069e0c38361040a0c0418382db0216141c14081a68a3726cc1b082df0a36141a2dec85f0b7a2462368cf4d0d51184e1c087d88b7b0b8432b82bb8702147a0d9c1c5039a22d419c88248343217c02281a10b7a06cc15d81c510be068402285bd0cae0b8442586130a3d0aee15d83390ff90aee044808b0a2606d409783390666201a0d9c0450b7a21240e286d109a60aec20081b2915b145421a41b38112022c19c8333100e06cc0da810b115906ce0d98766915b120c2378820909301142de884509a60aec20084d3109211bc241810b13bd16fe2ed85be8b7b14d41b08657136620e446f8965115a0c9420084070b7a071440545bd811e022429f89290a2a22a4459846f0b7a120420c840f02c638c2494c089011606d408585bd1165237e044808b0a2606d40e2812f10160cfc43a41a18342229a28dc25f117506860d0851b10bd237628b90848a37241c19c83330a362254414873f82561d9a28dc2e106c2175412f8507030e243a0d0c85f008a1c8c23f819f005a00740d082f302760ccc39f41a189a60d8432b81a10b3a229c33286870f9e0b2c2da84168343134c15d840106c2195c46f832d084a068443a87670432042c18084870ca20f0c2b241a1811a067c29a83610cae0314044833903422254414851b11b90686170819f06c2097c28f835b061e38bc74a81a11caa05ec0ec48f78ca20c0246fc5cf0bb6105c22285bf05a63ddc34e842b0c650aee1b086570fae0c942e789b30baa199417086870666167446f8551057611bc4b148df912a08642b148dd85c2022c1ab837111ba0c3418783a102f639f411d830691bb022c1878e8286870d0c19647418bbe1d02443c5d310d9206610a82948533022404682cd05311fe628584df0ead1d1e14082791c891d0e71d827d1da11d06047808908b610d239fc08d011620e445688b3117621d40c3811504be3972391c08f0722002a28dc51b10951b4640c8339115916fe2ea89288b7b135426ec46f09050d1e1a384dd100e045440c44dd821e043444343478ffa20d40888844850711b42658482827f19c40a184cb021e12847d884828227097c1fa8f011d260c5476f406f88221df2022c13f11be23dc0378113072200b40ab815d1f8e213c2df80f701160e4c016815702be057424a8e5f02ee03c47608ddf0112022c71a80cd008a01c4365834d069e0d1c08a84dc827f044c03788f711be00b40ab815d071204fc7e3884f0b7a213c1b182e1050610941ab85bf830e259a141c90106c60224046832d0b9e259c0c38283065e21c41be889a8b7b022404586590cb633ac6998941113606840958d02850702240458e35011a3ad46998283065904fe016815702ba3f1c460411380de237c016815702ba04fc2748112827f237c016815d00de04fa2ddc25f12f114a616186c10c2d141e046808b06b634b436842998bc20a62201c3eb0e810c5e3df82c2827f1e14089c381118101be47b88df027e184c03781130e7e184c1b1865701ee105c3a38317065a10941ad825f0702214a089c13f06e2044c16983a08227237c201813e80df04fc08988df00de14a4201c38106ee228a1bfc373115101be089808d11be23dc09f861306c6195c047808b0c061d0c39187470ff201bc1bf8eb70b7a0c9420186a50a0d0dfe2dd85c3064a0cb4201842506b618f4352850480df022434d808d05320acc13b83630cae023c0458ec91d760fdc1fa85bf05861b0403780f71cc901be046808b1d760aa40448e39005a01140788de500ba0334342806f0c320dfc45e47f986c600b40ab808b11ba1fe40bb8ecc91bb023c04581771d8d1fe632b85bb0b860cb4212835b05c2229a3a3c38111751d0e46f88f7027e184c39fc1870e470e0445941cb8886072a38bc5550ca9184e1c0883886a71d1c2e4413f822623dc46f813f06a61a6c32b8089011a184c41886b5858e0a62309c83905c2147c4254543a1061aa2294c69b0112023416682988a3f0d841004353827e237c1c883528a37061c4b1444590a2175444a4417882e25dc2ec886c882f17442ea886e86a7237407b835307420b1c1698417066626cc4294417912e1764428435391ba0d8c32b8317065a10941ab818711660ccc447413f82261a6c044808d027e25841a989b310a60df6109829a86a7237c09f88f7107225841b18657065a109407b830305b60d5c0c389a4827f23dc4c88389022623dc46f89a506c60b8404780890116061c71a8ebf06ae1cfc3bc833706a6142c286813f11de23b4085846f082a12121a9c0c503b9044e016815702ee044a18bc2db05c20b7c1818874822703dc08988b306661d9c4474113805a057407b875711ee237c0898389114e04fe016815702be0e0409f8991030e0d8c33282e1011e022403f808d01161c5c1ab8e5f1d6a38d439f8743008a150c2018337062e23bc3fc8f91054e11bc6ef8505019a01c422285292055044e016815703a6044a1a1c425215d044e1c9802d02ba03dc3ab88f711be055c0af8089011603c44f3818706fa22b44b28e631c6e378c08a8113019a0d0c03883530d990df64f3837d0ece) (q (ReplayFast.packedGroup 6 0x251237dc0d50df51d0e3a387428fbb035c3ee47d38cd21f4a148c4e3052117060df85c081770a8405d404b81ca012a012c0d50049068e1b181a28c2717b43094709837a1c22521c0e9203525963fc89648fcf14543f345bd8ba216f215cc06700563ffc03482b900151cd61af8734910f176c4434a298af6064a39ac083010a1cd2512c4510a710a0e08882829407191434645b18b623eda4f8c45700220f62351c6510b3103be0698192816b0c440b280ef007e1a8c0a280bd016a08b47f080708d4700fc37881f71ff21b2c11680b70d4527be18888a48be7194c1944193832617ca4f6c1e3044d1ffe0f387fe93d7015c09d47c98f920d741b18a2893d32ab42ec8c6693cf142c246416f82de374a4efc5ef0bda310a4dec9d51367167c4e749a5934a2bc419f89c0934b0cf41a0899a8b5f00f42d740d983c60ab4113404981b201224c8c65f15361a9a4bac58104e1259e0f8823880ab015405449479baa059472c4933809e3dfa497c94712661334497494789a613244a345f18af617c23f4c5110921120623784808a7f1fa429f496580ce01ac29784ba92c715844acc64f0921252e12f8f22928b17bc2be492d80d6019c3278643098524a632986470985237e0f3860a91b30a9c4ba42918cfa236200ac01507c107ae2f0869c83d307ac0f48290916b15542b1486d8c9e190c25f486980220f82411c65f0d4d1f9e2f380a708711b4e0db87e68327005c0028192894b21a4252867f0b6e212c34486730da62454452882310da035446f860900d222d477a90cb0d9a0e1c2d248b580d6181c45a48b78bba1582436c06900ca21b46f648698b6e212c434486d80ce01946ee8e0d062224a2434c06b00d2019c45288690d1219cc36989151d163a842b88ea690d3050c485880d8cea1a223c2c111090d1c7623684808ddb01ac0338473097d1b4e33a85308b3701ac03380651c12377424c8e02894b129434584a50b36031c33986770d1e16e423488690e3a22da2cdc7850a611296252859a845f08bc808814c894b14c42528f708b37166c0328009101a031c36984650dda031c23485df08c91b4e033806510d9166e0328009101a057c03384f50cea1a2443680c708d211942cd86d2925315c445b48df80d601a42b58605116a3bd4776856d1ded22d645a8f2d0ade3cba45ac5710af63cf2436cea302ca381a434c56b018e01ac03484690c0a3bc4794857b1e7120362db880c8e3b01a4033871c901b203442588a5109613a4298806900ce21a41c783f906f223a2434c4e90a62208c26286890c8e1974339886909de131448289110a721e540cc81c502f61f1c41f8303022a21fa434c53100d2251c4a585390f263d34353857b0ada3bd2411c06b00d2019c75083111dd9203626288231096202434486750a6220341b88868901b01a403383f907022032434cfc50c7f18fc3f9484b8cee1a22424c5e5043e1e44180483980d2019c17383288eb315542cc471d9de20c4475146fb8d961d641ec800700e101f60b2807c8be717cc11446d7874a0f6235cc1e30be30abc11445c5827204cc289848a831b1ae43b8409d87661012009c35104fa02740c68003002617c204ec6fb0df21c7436b85c5000a02722f8c29f0be120be0db80f302991ffe153822e8fef06f40a647d9867a2c923c6c3eb0f19060e033818302b11e7e33086868c6b11cc33e86548c27174428e86130c7218dc2e38ff70d4d184e28e85d10c6a184a3a0c65f0d0d10861b784208dff158c2b0805b0f3d10862ed809b05860f9c21046d98cfa12e2310c2eb02420c12309c51d0a0515de31085768b7b17ac2a985c68a3706a437f848486fb0e84159861885cb024c044808d05ca0b1c14a42e5842a024a0fec0930367022404685e506f904fe26283c3091d024e4648045114e07f40e68093034206cc1728867027e1a2c28d886c827f20c4047802d003a022c27584f1026a218c3ff846d021e050c09f8e531cae13fc434451b808a19cc4358607072217d41c08e9f06223ba2172c1b3039a011404682e51096097c1c8838108150b960d981a1008a022c28d8187072214cc17285bd04be149c4a845bd811a022c754830d1d6916ee04780890db1146e1c0851b04be258a28dc1b3008a02341c8840a8a33043c141440b9db60c44748409383fa07344538093011a21c4427840b012e25ec1c886030c2625e2205c92d013616ec0228089011a38bc18783911c8107f604981fd0e46229c205851912ce21c4044808b0a36213c28981b5024a04bc41783311135146e49680450112022c04d81871c5a0c3c1c88e348a33144407d45078cde154c7ae440b812607f4453894110e225e41acc65905c20aea0fec91303fa0d8442f41fd8b7a229c205850706b207f43c284c50e46241c42f851b0a3116f6453840b0a0e0d640fe872310ce252449883610a36146426a81c51039146e2e78f630b7d146632c81a683fb0224045851303fa06d40e2812f103a0cc444543599082141c20581b3114e011406283591f8e07621acc08b128a14ac1ac450788163dc433a89450a3a2522205c2e3114e12540d98045072214c420541b3805e08e40d98fb688170e041fcce9b06223b921fbc8210a3220921acc18705cb3a141888eae85c714842938958836700bc2d88238834f1fa429d41a189ca1e12049c04510be) (ReplayFast.packedGroup 6 0x54c1914d7d82460c1a39cc65b0e7135ee53a8d771af30cf41978b6a9aef2f944d1cbd709a62f724d0c9a30a4e26825a2c37906ee2d1242ac1c3019105ee0da885502f606d2386c5150e192cf616f82dd167935d6033838d064535ce19e8a509ae330944ea84cb186135b638f8e729abb308426b89d099572a64268898897e300b46ae457399563082281c67108e20fd42938bf10ae6140a6b5c157097d35a61b58a869acf0ccc5ad4cf38a4e324a4ccc67f13320d046794d658a1e1a726b1c66718f935861d880ea9abf0954195825097e3149c5f848c38bda230c3a04bf188e23eba5bfcbf1066e2dfa6aec01d027234326a0cd412159356e278868a9ab30de48418afe9aaf1fbc354478d8f1a3d4a20dc3c3083532ce19c899a89430f1c248425b84b61282282c63d0a092fb615180d71fd52b764d58adc96332c645f64c058cfa3f3a596cc051659327664e8ad3867a2b4a64ecc7315ed2c666598b1898eb31d419b8c9d159d31d663a8af48da31b443dc4d5588a214fa637c51d0a4231ba69ac6691a6915d623885749aa70494277848c97eb14745fa4d5180d603226a7c36b19d535361dd80ea9a9714bc25e43ed87da3f92353c7950fde1a9a6a4c3c31a8f08642b24d4588f219526a1c367034d35067d985049a7f1a24347867509e91a9e33485210d4d34f62908ba69a7711446114d398cce30aa69bc2b70c3134d62f686949a67145c6494cc18aaa15925b8c5dd195d2c562ee856894df2c542ed85d314dd2c565b885d514d5297e6608b1514bd34c60da80db015934be010803707a924962408fb5124934b631b878e8fc315543f0492588de2492695c5b5043615a2694c3c90acd348e69189d49a4f134c26b89cc93d327a42e885d5155d2dee332866116f534962ac820d0acd348e26a8c409a4303dc7ba4a75961629d45824b89934a2c4c4ea833b17c926664d5899895bf348456f8b891849348660e8c41099230a268fc06700ca05fa68ec4511605346e32b82ca9a3313345834d178aa617ac2e44add93522b7419a8b009a2b29441b38af09973122c65c84909643148428e8b20925b14bc4964b158bb62c52689c4d9099a2722688c9cd09a230a2686c08b011206d24e1c559040526ae4e1839313560cbc19d89b4938726ac5ac83311385342e7ff8436917f22fc198882c991f17746474c938bda208a309c3f50c252b16277868e955716747db478b8f16174c2ea85d115552ae602f905e956f2adc64985d515712ade2e885d9156d2b0656085d50ba22b12684c5210cd21a52683c5d50ba229c231fc521099a18fc41145978cf608d42aa85ab0b2d2fd62908bf49a0b15541384d038a4e208a680c5ef0b3e185a62bcc0506660cf45a84ac39f26166220ec451013610721e0c3c10ac12b0665385d915852aa6290853a8f171e2c62b85db15811f4685686670bde14843e8478b8bae176455445738ae61e2a67fc6610e6d28161b58a049973049427c4c059972301263cc5270a3a31e267ec3371e7d26ae19e8333067e26aa67dc12512c533e626287378cae1cda67bc559041a158a67ac5dd0aaa169c2b04cf386722b22678c5f519863fdc4654cbb8bba32ea527c2c90539283652789f706ce28324fdc36506da0dac4fd4ccd8222120a353c6a7199a14e2677c3251eba100417b848299db17d433386a699d711bc3c74ce985ee3d72673c09b035133961998a68999f14346674cbb99761012671c63d05f9338629086a68e9b15a42b183d10e99337e2da863299b319ec1944cd78b6620323c7c6590f1d33560888980977b2ef417e4cd38cfa054c25e4cd1867a299a667c45b0a9d333622785e90c59332e02980b09993191c3444cc785860fac6614cc58b6a18b2661c5530bea171a660c5d50ba6294a65fc09b083d293e1b78369149d32f604d832507e6107a65dc3c10766323e2da856098ff0f542b34bb5976a2c7c6478bf2976b31fc5da4cb9865e2e4a65bc2c9212932ce1978b7499631db436c815309f532be2aa85a70ac532b61b883a0995713246164ca98a42069a64ec33d1701323e1978b80991b14740d34b438b7a1ccc5fd47978a761e5c34348ff91fe2b841ae8af091ff0d941af8b9e90f721ec5a188ff06662282643c6570cb6226263fc33d18eb0ccc5a54c7386662d3a636c2c70539319e19b8afa98c719ac1bc86a8976b2bd419b8ace95f32ed457c4ad3866e2b4a630c6410d39300e27384b897ff134c61e4bfb8b3e1e7a5e8c4d3187d2f36327864309712f262aa85ab0b292f1e2f7859f1e9d2f1619e8bee977b18f42414bbb81d211a25dac33715a92ebe1b6836514552e965098369160116a62d4855517492e9e33385ef0d4d2e8e5d18c66974b19cc2ca4ba38bde31825cdc5ed0bea31125cac5ed0bea318a5c5c5ed0bea2cba5c4c4cd18352df623d865496db130c25c815109f52d562938c7287f3149c1fc4b43867a0cbc45f4b3f822a1f1a59dc9df18912cce2f68f4e96630cf45fd422187a208842b34b298cae196458f4aff8bde232a4c8c57113212a362668a8c95d70b2c3e7874095bf134c2638c30957b2bfc56d833716652ab649f833311552a6e57e86a8933326a44cc833713291ce61af8738951b17bc290899090f721ec44c833710e529ee1b4835d141529d62698b12928b2b2c19b8b1280270a8c00947478cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c191480986660cfc4044c7985be0d7c1ab4c75968a2eba639c52112212e960b28802932315ec4c8425b974a3f34188825a975f2ebc4884c598a42206a5facb4517e93086290895497ff129448f4bf5923e24442528baf8a4214744a14ba580d2019c187830d1d152bde57b887e95eb009c00d8af4968b19d45a2891e969f04542434b4590fe19f457bc33311492bd60bf81c5027520e633e883895a7145c1714a938432093a547c06900ce293e32886430651290e1738fde941b16dc42549fb81560a724b4c2b3074124fe24a892f127e131c4b441ff83fe09d24cccbaf17491bee21e86fa8fbb0a943ee40bb862202ea272c67509c91c36053870c92a3144c6a9492d93f62832110c5e704411d4e2f18752924b179463c46778cee356a2f8c05f2099036618680d8868b15ec1a285f091a71c3c3658071000a08a2369c0830da522c610a88b489cb139434648558bba18ba3f5c05907a91c6e2ee85b50ac518a627689e6873b0d9c15b839c8abb0d8c165447997fe308221bc437194e175c62c44378ba2174c62d42e38fd61d02158c51d1f89004e2ee85b5002600ae10c88f6802717740158013014e085452740138056290c43d85dd0b6a00ac009845b0c660b5404b80c8840f02240478436835b055413884be82e719ec11a814782aa0ca208ccd9316f9004e0158a43171200ac28a85b50bba004c1e68cfa802700ac521887b0bba16d400985610aae19443278cf704e600ac5218bf10a2a342c0448039023211e40a38109029e054429684f307162bd457c89991e1e3b2c78e835105622e7a0a3c5dd0b6a15842ab8515035a342a009c0130aba1554321865100560f242ee85b519ee09cc0af8a4317e2067c3148d05071a181c297892d09e62b7c0a383270a5e023c04481731916057c0cf8175040d051e297808b04e6011411c814705c622c443388d312a20d64498462980261574328864f00560f241e185dd0b6a290c5f8874d023211e43148109029e05442798af68c53190c32880ff151e06041c5862915262d1438d8c710a5e13cc78e471b8aaa09c4297892c8c5331d457c8925193911e6321864f098a2b7c0a88d4a802700ac1e185dd0b6a33dc1398a430a2a158c42a8089011e004c21a417b82a6334c329876a8027022c047852f071a002c044802d033e05ec465862902e605e412a871b00262b7c6bd823508f1004e297838d0112022c00982e315a608d423c88f311160cf44ab4ad395a625e447388c112820d644384af78a5a0e2c5698af598e22a4c5a28f1c95a72ca463a8af915a62bdc29d879503322bd42408c7295b308e412a4ad3867a0cdc5698a4b15b214742ea8d4295ef14745a7833315ed2fc62ee83d11a55290e28a85b50bba0b4c7d6869d0c66158421183cd001607145f88a42805700ac65d8bf498af155456e4bf58bba07346c84b2186820cf44034add8cf608d4561499996422fd243dcd9710f500ae2ee85b50056144c6d78cbb1b161a7237fc55707961582015c5dd0b6a2b7467a8caf0aaa1b0c10d86ff005607341c5800b1ac900ae1ea8031005636bc42a899895bb17742da8add1faa32ec6c84add8bba16d456e8fd28027393c7878f131d963c74067801295f3315c57c4add8bba0b542da8dbc935715a42b1855707a9266656e89ab13312d662d78337067a2b2a2d7caf106662d1a158c33d06ee2b82140cbdf0bea2f82103cdab0b5e2d641038e0b05023942103c2b10d4a170c72782071cf137762ee83d31a55376e48984d91029374e51f800a9b9b1944321832696db197c5b6458f8b1e19526e5c46f090900ae00d802b07a91b0e2da85dd195e155411a8dbf04361b0a6e4c38d1afd37060a9838d0ed536fe33d85989b5f0b4c0e48d9e99173b4c6d78ed898f31564107856296430cf45904c7198f231c46454dbd88ca36ee303862c9b7345ec0054c7f8ab231fa6a2c67d1a8936de13a829a8513097c1444db597ae13245ec4cf187ea33c20b6d0a502d936ce1e58475092131fe2ee8c7e8e871d0c77c8e41050a3b3a5d8c08f176124b632786430ab232c42618045125936ae6d58f309b630ddc1ab4daf8d4a3b5a57acaf509022bda6d6c16d214a002a6d5cf330d4a3c626d4c25f06a9251e02d856082d72d1c19c89c0828f3c747528ef31d96051c7874163928e05ac0b18dda97630ecc01c45af9cde3b4c7248dfb1e0605ac140c2810b5d2eae5d884d31755369e20285570766159a53ec36b06be29f263fc021006e31fa6d2cfff0015368e32983029ac7193c2b34b298cb62ca25b6c6691ac52d6678886a51e1d12ee26284bb15bd24b6321864f16da24b2549cb5915252d3e5a7851d16a124b649680389b432d745b184d316d5367e23286329b1f19ec6c9865498172d146c74b3786ee2cda5accb5917e52ea61d88d9896b32d645d483591815344e16f851e9a23344c6884d9d8baa1e3a5bec67d16f923de47b85629b372a742698a969b330ba417580389b270bb46c94d9780d235d26cac67d02a6352a6c9c2ef007136466c58d649a4f349c4e384d91839363e5d4838116b131c62908c709a47348c6124d8b871a002a6c4c621060a0ba401c4d878cfa11ec17786549b0b144c7a48039023e12326c1ca75067a35da465cfdd036911e60a98cd3097611e413846ad8d5a232c648851d1935360605388ac9aff) (ReplayFast.packedGroup 6 0x3edc4ad40778132249c00c80770c0e094414285a881331794044808d013101de044808d00ee179404cc215053501de0178239011a167412380770d6623044bc887111ce0114493809304be24041b9840a80ef03142ce809305b217742b186430d12256a00cc01912ba249a00cc08f011201fc046808b103201dc15a87fb118225e4480804511ce09741b98ddf1be237446fc8df51bae098c12f8265019e110c1d481b701e600640c886bb07ea1be404c818e856b01dc40c859d056a3edc12888f8856b01dc2ce8fb70c0e094442a82b484a3181c017823904a2327215ac60712e222e44b785ed06f237fa142ccd304a225ba12ec08d011637cc6578de084a315c467d407784a216744a6889f06ba0114047808d01160ddc4708277050a0b8433586b3056a08f4197868900ee2254222867304be223c4498eb51ade154c12e42b5811202343a142859032023c044807f011a022c45d825f1c823bfc7808eb51df23a4414280cf08860ad40db80f31d9e17c410c815f101621d2470c94d0b3a23844ae885291c31acc4ae832f10a1227e4a6859d113e1acc470494d9032231440c88a30b3a257447d885b04be23ec04686890ce60e0469a88f8903302240468819012509464bc88c1011a00bc664890112ba21c41288239047a2dc44bd82b711ce0dcc12f8ef884a33324460859d04a2240410c894c92bb02240468818924f024c1c446a38c8e1a8a089c02f0472023c046895d11b622e4493896f022621aa405c80b11460cc4408480b865e0cec4054d358c0e17d47834cfb8c0e33ea695c351118a34161bc889e99f700bc11c808f1bd602346828def0ada25ba669c045005e08e4046860719a633ec682857111720e0446d4d059bce170c6f74cfb9be2170c6ff4cd3805e08e40478df91bb237ac4788315117133263988092998b0cbc4804cbb90de25dc12f88e4995f0d446fb4c9d9c0a15bc6f445a9811a37cc0478e011c0a170c4bc85a912dd1d362f1874c9917178c2b04c87842635f20a8c11d02a2138c0bf49598a220f344ac875298f3174c1654c7585360374055420f8ab2083c3a94c7386de0b2a62cc6a915fa31e2610c299012508ae0f1822a8e432c1419e8bd6885f10bc3904955867a2c1a497c92f12a928ee51d8111142521de06b887697ff19ac1c083630a850a261b0828897eb08542f2829c97db08542f28562978f14441e6848a8233046401c4baf8bba3312457c8af218d2e962398b498cfa054c25f43b39b4a0ecc005474f88e61d3a5a2c7f90a16137c579c05909152b361c082e106a922c62f288b0956b178c2b44a8f8a261242514c08d20d926462258a2892d303340394943846a0942485c659059523c64788eeb0ada3bba478c5710ade3c9a468c031019122be86782bc91430fd4730488d9a6a3132444c3cb007121de1528fe90fb90bc601b803505e21a7a41bc085053e09e47f54833877203aa416c011002e182a40fc5d90baa17ea260c5dd098112962aa84a49037045c12747118e222d2419e8acc8e230cdc1998af28de304ac18346dd8ab6364c60246bd88761152359c21919920c02355c2190bba23da2ccc59d1095156e2ad83e30b310ede2ee821919ee3ddc2b18305076e016408d80388d17194c32384bc86fb0dc43dd837c8b37191c180458d8a021eaa2bbc43f03822fb2280c37112d113061698ab4894b16ac2b1449b85a62dc42da8fd287f7067412843a780b62ec2077c2a101dd028e7ab81d880330ea42218063010e06dc8948fb90032291435983fb164e061c05142e381ae0e9a13fc05d2229096e2c28f7283d310f424c86d68363019406441ab88860ea41ec40b5837e1af2014c90b016a00a443d887f00d20cf419981ab1aea22820d5c9110666229429084c500d601a40338323151e0dc4171859d0b322f1a05ac0b512aa21ec7b840b598e62ffa014c53110f624440338065005205fc05a81ab036220b462c84a48363133c0b141ab8d16255205ac06700ca05fc05a881b09b2058a05ac06700ca05fc0358069099a058c62c859b1e563bcc7528e5b132202d205bc5d70aed00a62988911004e006c014813b027202dc290859b094a24fc0338ea500d23bcc0af8311035606c47658e4f033f033401e84c0816f009c00d8029027204ec488887b1112067c05b8b44833f12944aa80b7867a07144784029975e1294014888912aa250c085806900ce0ccc19f88af10360c8c092837111a2211c7e681a30a021fba014cbaf094a14c448f859b0cd22444035806900ce009c00d84cd1e563bcc75289910936096c014819f0266066c0af8ecb04fe1bc47fc86dd045602dc00284c0805319a448884cd00d23bcc0338ea500d63cac24d825b132220cc2cd84a5190e009c00d802903d204cc41b819b02be3b2c0db827f0de23fe43ff8f0f017609cc6ba82c71e2507a60928669122213340348ef300ce3a940358f2b0936096c2cd81ab03623b2c72780cd03d20cfc40f41e9899a19a4388853b08861e4c7a681e90b1a1aaa419c59b094a24440338899099a3a9443b8833024a2e9243bc88d004e067c0cd8ecb030e21da5a2c68b184121ee63a8b45094a21ea55cc43b15710d1622581e306892d165a28c7510fe2fd419988a50cf6322c1b882e30b3a2f1e0348065122a2f1c12a82d312352d164888bf5168a13344854c8b80d2)) (q (ReplayFast.packedGroup 6 0x25600c8093008a19fc0098251125a23ac04a83771191025632b833d10a222543708892812701142ee804b0b3a130416987a101261c8c0e9869d0c0e33d421586248127011414c8a4306ea024c26085e90b3a012c48780190cae00c43038cf5046a19ec1e187591f26054c6bf8f5506e202542978d4b0e9e131432f86a90fde066416584810baa24e204ac04500320a641ba804b012e139c15a88dd1ee9024e02280190096243c2ce8c210cfe197c14c88571486214426085e90062181c11a867b0eb23e4c0098d7f10620dc40c38c5880ff04bc04a4045921e012c00c837f056e103402282e5109a024c03f88968127195c7e581c5040101fe1bf804500960adc487840d05ca213400c81c50add0116487801906fe105c15b865705360b0c1f380f5215a0f5c48c83f50b3e16740228093036a044c159807f04be0a247ad85cd040a18342a8841b0ac901fe03f886a8227044c12f885e836b00641bf82b70b3e246414d80450126105c32b90ad07ae031416c811304be1692089c90f07ea023c0468f5b0c1e3bea049c8db10f216a403fc35b0125011646482850b3a012c487837f056e103400c859f1232044c20b8657053642b47d983f503be057c06282d901e616fc5218509124e01140c3807f1061044e044808b02463f2c0da8927008a1a6c24d811285370dfc025837505360714475835d11910dd6205887906c2214215bc2b712310dce1e18c8a856f0adc48e435b8c06165a15bc37f082e217c15b89031192167400c859f06ea0814487804b0cae0d8412f90ad0586257c1eb80f50512183c2e4863b06b6061c0e28840856f00641bf885f0b3e105c32b859d11d60adc1b38373215a0b0c464895f01ea097c1448f23040a0dd452188a886eb178c45a891686e70fe444041df86fe0dd44758373009624740e28919121e033448183f510be006415a865703be0b0c1f3884100960064047808901361074489868509da39321bfc0190b3a24742cf88b1122d0dd600c859906e70334487804b02be0314047808b036604ac2228a4305b20e24022891911920254079807f152a214c41883f506e6061c75f40f3885a216a04ac5131a1901fe047808d04be01fc49588bd07ea0dcc780407f84be023c044807f011a022c15b809506fe3be204ac25f1df63acc7478e3f1df20fc40db80f3012a0dd41b985f0840323f447288bd12ee21bc1ae82e106e608022dfc0c505b20224046893d1246211447788cf10c624e404d82b704be38fa14dc29b10760d8441845a9867a23122d2c01910a20cf442d4599867a22020efc59906da077a2ccc83506de21422b7c33d11f914fe29f84c909a6252229fc931099a24d229ec36b013604540d444ff88da1324241449b843222d2172c86f19760b9449540cd8bc60332222cfc903f910b641e88fb11ea23b446283af84be0b960478089011a022c04d8e431c660fd40c388e285370dbc1b181b310ad081e41384d7126d077e1b58830819b14441e682068097006414d804b110210b414d80cd110200642ce859f102a245c48c890f0aaa17446458bed07860f3442f890706d6135c67540cd8536220414d801905ca033414d8019011e00b400e808b039a04cc0ef833f0ffa203c41088171052061c45041df902a043442040cd818a077c06683ae885b0cfc41543af856a012c00c829b075e102c216833f104910b632b82cb0f2a0cfc4158821102e114429e43af8cae224440388971106214443c84d908a20d8429f404b8536006432b80c5075e077c14c804b085a2244403888f10a221e426c8361191910b6222804b818a0ebc0ef81d90532023c04485cf056a14546868435040e10b4025800b1ba605b2222c0c5075e077c14c840b0032195c342833f104a3234410440b86be0dac42b43f9867a00621d7c29b005a00742ce83af05320734099809305a6177404b8031003a18bc303855519ea0f543fc8adc875f0a6c00c82e59642204419f887c856b16fc4438a9485370314018828503be075c14d85dd071a36946b2429b818a0a140eb81df0a1e343409781b3082e042c14d80190cae0ad440888f511de216c26b846f06c21d2a15ac0190682205214dc019118a0d0440741a38ea2068a142c1b31486024a132c0311f250066490801900622aac1384263859218ba066c08d0112179435a40778bce3d8a00cc077148601dc066802f0472006403689ba819b16747db856b00ee0064044808d0b3a239c52188c104c609943d3809310e2249c480837312f2097c720803d019a023c0468f0103963bfa132c6470ca21652131c077148606cc46088e7012621c448083610bd225e412f8acd15fa318a12ec2c717e90946164895c831f08d412a4099807a16944b483af0d9d01de03b8099113623041728cc4813316642ce818f04ba16747db859d031e16641c78099005e022c11c825104c60ddc68242639d7a15c4755425184a2224a04cc59d031e0264475425d918a0e34017804511461a241c086730cea08e429988f307f223d204cc8810b3a212c2ce818f071a023c046802f0d1219cc33a82390c0e14cc128809911e234ac1978f1709fe22ca128c32f1171063e42582e4813302642b7856d1db9033e2ee849a81333c242b88ee08033006403bc59d1096248200cc59d003201dc2aa809917da024a04cc55517da031416c8b710432) (ReplayFast.packedGroup 6 0x79431d8e23087a1ddc061828f0732386411d82411c26373c020827e851f00cc14782728c77009c016906c8b17112c0088dcf04d6090c840856d1c510c862e6810102063374190865502aa00d42c580ea8b9b040c080803319ba08e42e68e1f0b27162c2c986548b9b33740818101006608e42c48e2b004e00b406485cd1b9e00440728e228b9b33740818101006608e42c485cd1c55183611f8e128b9b00b401380c9113a163e861826a881702d40a68e27092a126429885451c490a9e013802d081507961538027005a00cc06482751c2e0a7c70c81e50b9916262c4858e854f38541538e17006609d2305c2431c52006418945cd8476384a0c6c0d5089e38840c6843b08a512c625885bf84863852258c56b0af6013223ecfdd1c2110b6032807b0191035606a8348875738ac1d58e208837092470943ab877225d21a5c0d3069300546e7426f81a60e64151826f115d0afe36f8e1c852b01ac126427981ce4232117c0690636195434f81031e9211f2008c241048a38640088e2881e30c3c707401584f208bc70f80f1002a386a117c22f0961005612280151c2903c614a80f11c290af61268e28852b091413cc41b1c51093600c80c883631e9471040d984e20ec470e40158496384c06c8fdb0e4e1c2c522824d1c320e6415681e3002a385c04681b0802b00541258e130b3a336c13c8269164e0afc15e83490ba2035c29440f181c2092c70981e3044a01948be8e17054e093470c829501e209e4113870f03ee08bc70f80c9085a022c00e892710ce38447bf8153075508be03280e122fa385c1258e13049a386415381e3044a03c4113870b148a09a41178e2b0b8638842d587a4845f23444ba40f18612038470a83111c1e03c40ba86e2801f0034007822e8413383c18e8e1a83cb07940708dce83cb0794065804100e61b1c073834b1c3209e410445a983ca0a9c11445a59fc201ca2d1c1571c1d168614f82790d6222ba2b7ccdd006604142b7865516fa19e411c456f8b12181a28dc765205e136c184831d1c1e05940a544db84f6067470f83bb8ad60f7a1d5c82f1c1d0e6e1dd86550b1609c21a7c07d1c29028603280a08387389c0a980b90eca057c44e81c301ce073c0e881771c32389429b8497147a1bec5fb86d707b20d3c1cd83ab0a36136a295c52b1c4d14965e98e1684cf066c70842618b06180205cc0670b4214940a9826700ce054c0ba82611c46373c05c815f061215bc71584471c42023c836456f8ad628a42c88e171c2a15bc3ff4261817202fc21e843b087e110470f8e211c4e38ac04788332186098470c45a182a602e405f889d01ce10f421d843f0882386470f8e211c4e38ac13088328adf3f8486545259c3e148e2218509a0ae388227ec69f0fc9130e0348cdd218e01c4709803b03e2010c01c869f1c3912ae0af817120c638921bfc6090c220dee3018e2a83db1824308804d8c0a38aa00ac5e9095607b4707824d1c3201340af84b1054a112c2bd8311045a1c3c38981f70eba00540a4404d81c224cc70e83a5009a3dac1bd8e22809b03844998e1d0956013470984b106fe15ec3ad8ff90d7107b671584ab01c205d44998e1d03da388c1258f6b1c26007c126824501e2386470a885906120dfc83b89ec83db130c715844b095603840ba89331c3a0e941ec907d0ee207b430880d71c4a116429a85370a5e389a255c0e1092a12ac707817509fa24cc1d28e1c89fb05d40ac801f1ed6388c1bd84c3849a3862258c2451c2910b624a84ab085a383a255c4950932126e24e8e250903235c713442d81c210b2222c0d500e510b60ba8182883700640d8c0e103610e3e1cf838e87e3035c30a845883db07b470e83a5002238a41bdc3f106f50b0613c82c08833021446f4415a2fa385a207c0d7055e2642205c0e501910fe6064801907b742ac714427384ea385a0f0c2a100c2182c35781e103ce09dc1398e16872f103420242618ad601ac2c885811c2a38a4150801920da032471180e11b9e0e5c1308e20872f021c21d917284c301ac2c08e29003203240708dcf0b22385413084b3017702ec707438799ba1a721bdc3f91b9d004620787dd0ada184421e801107b6102c3ad40118c220a9406b840f05820d9c2b6843d00c6004420a83df0eb641f41c383970ee2421c2d1881f08b20dec2929084882b004430882a501ae103c16083670ada10f40318cdb082a1dc43d8908708b2207c291866906f6422a20ac6110ada13f42d0440f887a1c9c395907d075a1f7c17183a3075210342028e2084d7386430880d707f238a4207875b0d9a09ac3ef440f8ada102e1c385a087f30a9406b89911c2a184411f8e13008201cc3669047058209be13b827904de385a1f8c245049638541a28e1286ff15ec1d2844b07c10dde25986a51c4d0b9622080d50c221bcc86542b78f0e130a15acd271a450a6e354865f0d590a2625584b103f50a164b3825684a32fcc5158115160108066c9876a83bf077c10089ff022227da100c10d021e29520efc98d12fa04544c341b586ca35a20c6c18d1cea1054711418d8832103c71040f581aa063407a411380b204ea07ac40f0d7902561bc8b3681270da41ae8a22809719a469c404586ce0da44fe402b8f6a120200cc0450bba1674015804b0032024c4b0404b8126012c018859d012a155411a8dc915b9))) (q (q (ReplayFast.packedGroup 6 0x6ba0dcc14d1c42387c71180eb1c5216fc07f80151b9e40ec3ad8ff911b1053671181b90299041607f80151b9e45f416c8067051a383c70983110209053604790491c2a387c0a6837a8373023c8248e151c46387c0758e290363188c715814d855e00546e780d5132103fe0758e29002a373c07f8e150492384c0dc8e1f0af606c471583db0e0e053471141b98ad6052a0d8c0eb05a612c471441af873e386a0a6c2770299060629b86f3088905360f180410dd211120a5c06b019200c413840ff837203ae00c80eb01fe00642b881079aa2387a07fc24d122a0934035806900ce16743518cd901fd041611580410b4903fe12680691c2a019c4f78e0e81d70c4c70a409f837e0704104404d8c161f6c712806919ba386402680eb092a12cc1448e0f02ce06bc36286cf205e0eb411c80ff061238440a5808b017e032403681ed1c52027c12d8e1c809b0ec470e80430772388406a804d00e502062d08e1680db386408286cb069a167403684c502e21a14142830901020e6470d831d063e05fc34689d4820b032c03e4101874618040658609072e115207ac00f092a1264707831d02b903c6150834b001e1b247ed90cb000a057c0b3830902ad030e1d8834b07e21164714861112ea38aa05dce1d008607b407a81b0809b1b3c1d6843b1ee63874209804301ea0b8c304804c81070104152834b132201cc70a86c500d21c54134841480fb05c486540618176373a02fc05d033a259c70b8e13010a0aa4020902c802300c404780191c4238a422189751c3d003e0168027006a003c70f80110892110c21e8e271c42388c202845d0a5d00460c080c301e2004470a800f1c3e0184707805f03ca009c01680152186373c70c81ef00fa1d6c3ae8ff90d9e00140a090ca80fb003c70f80111c2a00b4013807d1c56430c70c80151b9e03bc2b88e290ad603c4302861d006a06ac1ec8e21074a101470e8427070d01f60078e1f0022385406181e50201004603e8e2701063844083810500c2383c0f280ed004e00b40198cdd018603c40088e2b0b12060411c80c9061232d40de8e1b0ade14c40ea838c802300440a641f782ca432a008c0111b9e003c70f8027005a163a008c00f0022387a078c00f1c3e018470784991c4a1254240807d81e2407c03e8e1500c2383c0df800f1c3e12740f280ed018632d40f0c0850a4903c606180f08373090c71440f19c36003c70f80ed00c2383c07881bf093a07940c08cb4832315ac434407d80fa38640308e0f037e003c70f849d03ca03b40618181196a0c2418a838f1c3501f603e8348830300cc0428272829315ec081407d8696018470781e5037e01f2081c725105a0f82041c02d004e03240078e1f0106028621e889c8107040c70d901f010606e470c4083810638540308e0f036e079401680c3014201f46e74083805a020c06590488107020c0308e0f036e079402f8181029207840c881f7001e387c076803304720c2420541e1801e387c03080330892389c11c82ef021211ec29941b980c2383c0db808303ca41741a441498292053631d8e22829308d43058e190292030c0308e0f036e020c0078e1f00be079421e858b0eee38ac82385831c52185435882c48293386c081c00f1c3e009c0168103087a2274064410380c2003c0618e0f036e020c70f805f03ca03b40c881f701e2102a007c00f020603c470d4103a03e003a04fc04301aa03d422a8e21081a3e72007c00f1c46027c1538dce813f027c70c80351f2611ec24a827100c2383c07681030946389c0df814d03ee05941a5856b00c2383c0f28cdd11a638542c98591020a38ac708844d0da5040e04f8e19069600d47c9847b07ca018425e8167029207dc36590ca813f003c711802d013d003e00a8dcf001e040c70c400f806a3e4c0078e27094601840a481f702ce1b2c0d7400f81aa00d4138856b1f2611ec24a80611c1e07940768cdd037e10fc65a8083001e384470a81050b2506be1a590ca800b1c6400282268293018470780ed092a128c0b381488207009c01690c281e3018407840ff847203ac1848495105d018e8b9827f0ad6010c06c406181fe384401a81031c3e01840dd86d51c4d01860168027019222740308e2b04f2386430884410196018c70a80ff1c22020c0f081031c3e00d4372410380c238ac01680270192018c70a81e50196040600a89911b9d018601680270192032c0308e1b00c63854081810103ca00d466e86070c0615ac2c386091c3e06bc7108405081a117c1c88e23061210f422a86b7045906be01680270192032c0318e1503ca110c00a81931b9d018603080c301fe38440318e15020604040198cdd035e15ac2c38e1f04e606e40f280350832110c7ff8e20835f181c03040c3804e00b44b64061804e00b44b68e2b01fe38440dc80631c2a018404181e504820a3c3bb90871ff241f4061849506ee387c2bd83e1002e06ba061c0ff1c22020c0f281b900c63854030828f0eee3fe401a80c30af603ac70f40c380c6385401982751c2e1ffc18480c2851f040407f844d0896111c7138e1f1c423e8c41942419c5615ac120867b018703fc70880631c2a079401982751c2e0c3406142418206040466e8716818706e4030808306a21ffc5a08fdb0bee421a031c027005a25b41908e1f00c603fc70885cd063a386c0dc83090106) (ReplayFast.packedGroup 6 0x6f400a8dcf00ba0044065906b001b386c0038e0f0022031c00a8dcf001e0214043800d1c2e388400b8e1303e60e9c70e805f0d8a40bc0b2870880bf004400a8dcf00e2227200bce1b002a373c0038e0f02ca00546e7800d000e383c0de801101960c3c03a40019c36005c70a805f00da387400780851c2e07e40438e210022031c1d38e13001a000418480071c1e06f406580151b9e01d40b380730d8a40bc3fb84950dbe387c05a848080e700546e78011019601ca03ac145201a431a036c05f001a001c70781bd0022227418480071c1e00546e7806d205e05940a2406d802a373c362807080bf001c70781bd002a373c184806320ba3862012c1f109f9005e00382250645001e00880e7004a001c70f84b31c4e12a471280151b9e386402f8e150022032c0788771002e388c21f853708a6116406183f1082618441d58e28802f03a400840079c32017c70a82a1004a125400386c50eca1bac03680ff0452005c1ee406d804a125400386c50eca06ac7108e1900be385415080151b9e004406589911c561b3c1d68e23087a03bc1ec856b0201001e00a8dcf0022032c007800701aa055a003c0151b9e386402f8e15004a125400880cb0612001c71384a700f9001e15080151b9e0044224889d088a001400387030e25017e70c8025092a004406580c5002a373c02e800f00be055c33e831d0636386c15180751c3e01b436284c30956389c224809f113a07bc000844480db01d470f80151b9e3864007805f02ae0c7470d82a3004a125400880cb00ba1d940408e29010601b471290631c4e112404f89f08107003c11a8156810300546e7800f02ae0c7470d83990022032c02e823f1c26020471290631c4e112404f88370a49020600a8dcf02e209ba03ac00f00be055c18d80250cfa3374257839a80bf386401280110196031c06280151b9e003c66e815300be387c25484af096e12cc71281fb1c4e08e43f883e30b0a38ac01c8e29089a00ec30781811139017e0af8011019600546e7805f0d8a432a02fc765004a054c0af8e19092a01d4713844900be0a9414f8e2b09b6385a02fc0151b9e386400880cb00be386c041856b050a08fc0ce80811c25020e224876507bd017e22487650022032c00a8dcf00ba070422b819100bd01d601284950022337425684b503f6227411c843d077500960128e1f001e05740ac815f0022032c00a8dcf03a2432c362853103850096007810500222274008802500c3039c70c402580c238ac00a8dcf1c4a003c0ae81590172057c00880cb03a2432c36783ad004a0fc40618e291c3a1604419818c80c3389403180611c31018e073801080c300546e7800f02b2057c00881d105ca009629b852a8023018470f80751c2a0044707806b22fa385c01286c50dd61bba008c01100c2387c03580751c2a003c0ae8309004a1b1437582870829009600880631c46018470f80151b9e01c415f401180c2387c03580151b9e009403a8e15069645f470b80830ad6236437586c5002212a403ec07d1c4900460308e1f00d6004470781b71c22022c064408380c6388c0308e1f002a373c0128f73017500460088e17011a0184083401180c6388c00880611c3e009403a8e15054200546e7834b00ba021420c90870ad61b2406c807180861112031c0611c3e01ac1fc80611c3e01ac00a8dcf004a01d470a834b00c645f470b81490ad63dcc70e804301061d8c3648fdb00e20504143408380c2387c0a4856b04e20e8c0418e211c5601ac8be8e170b86040c714801119ba0ff4206846708ca189c7bd41498106388471580611c3e01ac031917d1c2e170c03a8e1503ce004401282a1001e23643858713148a46041e2826d0bf61824233840d07fe062423e4063804a01d470a82a10696020c7108087002a373c008806100c6387a081c061052a387a041c0611c3e01ac00a8dcf004a01d470a917d1c2e1e942b58f6911b2387437580430d8a1c62008c0611c3e01ac0088e2b088e1422008c0611c3e01ac00880c880c3003c04180bf00c2040c24a815901720572041c0751c2a020c71180ff004a0a8400a8dcf0696064a0a0c309001e057c0a085a2820b05dc0ac40ff8af603fa081c06100ce148c0418e23004a01d470a82a10696040c0a480ff8ae20f6c7154061804a01d470a801500c1020e03a8e15002a373c01282a1087a0d2c0c9856b081e181c715407580d2415c710808300ea387a041c069019200c400c8e290b0a09c203ac0751c4601a48be80c91c2e00641ed8e2b0b8600641ed8e2b1c52009400a8dcf0106183206ac15f219501d603482bd00ea387c01282b3047e384c00a8dcf00821114366904704d638ac1a582610c1203ac06a8e1681d70a7c16040d580d245f203ac5850295009603a8e231c32009403580ff01d638a412482431c26385406a86c50dd616a420a40d5802a373c020844480eb3864012806b01fe03ac71480151b9e0f6c3158e2b22fa11a470b82ab048638540f382490452384c37580410d8a1534712817100e900960758e290b7e387c0758e29004a18ac0828e21029a38741d283db01aa38aa0a6c42308cd041670f80eb004a0f6c7158e29075203561a2841a804b387c07f80eb1c52388c06a814d1c4206e470b808d22fa412470a802503620412012c0671c1e00546e781e3004a0ab40d741e3837a)) (q (ReplayFast.packedGroup 6 0x194409825509b21674162831386722292097c13b018e00a4097812b03b104ee189806900ca2a4c1608027003604ec0e281388627247c034806700ca0c64488831b02fe131427982550b3a0b1445286650f2e145c1898303066621fa162c06900ce0c8c162837115a50c6e18c806700ca13ec00188128633247c033806505ca204c0018545063213dc162880910fd0c66160806b00ce0c0c329864703a60adc27b420989c608244b243178a5e0b1218ac93f125d0c4e035806712510c460e282c0861f22fc44c42e583a60b02171c65313cd07d62f581f48107029c04142cd8baa141a104c12b04110b16035806900ce06e43b642c19b2e0b04474891f066e2292160cd9711d2229419781e310fd0afe187830d1d190af6285854e84f709ec77342b98ba217ac30b42af940e0db453042ad82561dca155c12b1f92347c0fe812b060e3eec329848f00b60bac44482e91f750aa62f183cd0a22258a147c36d051d0a9e7928f1b0b863c12152c33316d10a862208876853f13a47c7429581360002147cb4f022a01ba117c153045d0a3633e84bf10da192c329811885173d2424841199a8a0462089c9eb0226159a144c4610c610a1e19e8b10850b0674127427f839e032213ecbfb0e66010213dc3111d3909e618e823884e70004734827d1cd509be03a8983022a269a136ca7314c60cc44c9426b892a344462084cf13a90156286845b0c6610d406e805484d3196c3a881a884cf34446184055886a01542194263978e193c3a942618ba61e8a02ec47300ba138c0f481f70762122a0f0c21505922c540f881e10539096e2e885d3162d0936138886c84832b1c50a8115167108fe7d28112845b11cc3d6422b845628ec087810d163d08ae4f28985022a26a2114cbc10b3e2efa113c45b0c6508962db8bec843b1c4458c420990f61bb2037c06f05f907fe323864d0ca607fa0fdc333161d07e64aa8bd883ef0474094803883eb176469b41658cce05920f9c5b904c507c62ee8cde83df19a467041ed8a2212820f4c4e31749079e33c855a83cb11cc5a241e38b6e1aca074c0e921560ae40648019147e42946c641e181be10ba0e5c65715d5070e06981ca83830d746d8414d829a35c20dfc5e5196d06f661385211865015e02b81f4837319142f941b7825601720d8cd2d017906be2f283bc835713bc501895083470f0c210419785a61e8205dc5d70175064e2aa86030b29064632c874a831b13b47df4189830e35020c0c3990f7d020632c808082f70dbc2ec87e282ef34843d641758d8633d20b8c5e5058e42520b7c5d1118505a655e816916ae0cf45ce4169865e0ccc606416782ce32942fa8ca682cf17b42f78ca282cb154c2fa857e82c70dbc04d8f590515056610a8b710c0d055e3688616829b053426884d7183505364e384c9139105268618632828b12fc07c8d6a828316cc2ee8562822313ac347410787ea1e342e3410586e2145c0bd41038a6e2e9a073c61f0d39028e07380a282031fbc39e87890a0a0d5a07fc06b1751036e06d80ae81eb05d419140f184be0102077c5c908060d52075c705043e00ea06cc3630345035634d82d319bd013610f869b009a032e3c8830481872be459640c197ca2dac1978b12817f15b424f40bd89a61cda05dc4510c2d02e62ef8f56816b1784166863281433664182409f8aca19441824087879e1fa2042c657062d020e2f3829c8103043c3a5407d806a008c099407580ea043c0888a1080eb28e40868b1c80e731ac2908c8480e331bc644406d8c8a194c19340639c12382c3528dfa804b01a401240618b6a0eda02fc473178d01762718756809b0f2c1e984891b11010e1b785db197901062e88d16807717942b3401784be0b841c0836106a900562898cb880230d84573400f843a04c4182400d81be02a2003c5e71b0100162f282150949000e0b1816902e205ba000c0010022039c70c82a31c360a7c70b82a51c560a8470a80c1017a001c70780151b9e000c70f80050d8a146c24a80f50935001600880151b9e001c70780cb03ed000e00082a31c360a7c70b82a51c560a8470a80c1017a001c70780110196031400a8dcf001e33742c8827b06320c7c6a68165092a130c28d86c48003001c7078011019600546e78001017e22741a780031c3e00546e7843f0882389c71585910099000e05080108003001c70780151b9e059400180050d9a411c3628765000e383c0df8e270002003470a80631c32004444e801706320c7c01d8e1f0082384c292801101960dfc0754041802222740038e0f018e03140078cdd004a38741d281e907b2389424a88d68077004444e80071c1e06fc71381b71c2200546e78cdd009a065c2c940178022000c0038e0f036e3844000800f033607241c44003801a38540f080631c32001c7078011019600546e7805d205a00ec0018043008217c470e8e13061201b2006c0151b9e001c7078165001a0014362902f000e383c008800f03921b6c133400d871a0002002c011019600548658dce800300440308011019600546e7805d000e383c70d81bd001a421c7ed84570d8a000470a83150009000600080071c1e386c0de80151b9e017400880cb001a115c362805f1c3a005c01d80411c2601b60f88011018e031400a8dcf001e08e42b5803917620ec471085f91c3d005e0038e0f1c36) (q (ReplayFast.packedGroup 6 0x2c3416b88b717da093452883b10bb632c428b8d4285af373458783710bea0b5a140c30f17aa289c5eb8af1022a0a0445b8bed07862a1c2ed87a2850337341408be106e20b5e63c8d56849b177445b86e70ac508de2ee859d039f0b4c0e78d9e845f11cc1388b4883bb00642ce85690ac60f4c1a2418f803216740c741958c0e13020c7c039068a0f2445b418b803216742b483c9063101ee0bf807b03b906166b98a8682c30b540ee40ed8032167405ac34d0169034600c859d0dfe0f3415485610ab207da02fc4e300bd02762ab824c804b002400c80250c0e2eba012c45f0191002633f80130bba00642ce867b19ea2dc42aa805b0012009404e84f91a22034437f8ac3046e08f40ca83b881a300940ba409d80b6155433d80190b3a027437f8ac3063608dc01c8315012307dc80c8090813b016c2aa867b0032167469783d509e62b7c1d88759047a06542fe822f02fd009616b80098cfe002467a8b7100b615542ee80190b3a00940c783290dfe11cc04e8348804b002467a8b7100b600641e4831b004a02761c683b2804b155433d80190b3a0092004ccf516e2016c2aa867b0ad6177418480190b3a034416b834b0dfe2b0c11b823d077200e4296809d0766062c07680091f260c740c285c102c10d2e0ba82d799ea15542ce83c915b90546215874481a333d45b8805b0aaa177400c859d01a2054419486ff08e60d241d982d7077618cc072816c865319ec1ea83b509f60f8c29784b882a333d45b8805b0cf6177400c859d069608dc11e83290dfe054401c432996e233d402d859d0bba0f541da83e30a5e1dba068ccf516e20f341de84fb056a0ca406881948653006467a8b7100b60f2418d85550b3a19ec012c7e11b0e00941d58328849309245ef43d98ba60fd466343cf86da04540c840bf8a4202fa1e3c33d16450f1632f8542877b006413f43bb803203221dcc31506910ede3c087ee834f148432b81a687470f0c38e413182620e8a1d6caf309190eae32784af1b7d015e02b8490831f08d46bf838d0b3a0b4c0c7801908590ea61c68da4874f1f645fe43a58bb6058a1d1c121007102062368080873f175c6aa40bf8d021a1408a846d0f8e1dd47a6877f017e208a037c46d022a01bc241430f861e289c1b68af087372d1c1b28aca836b06d468a4397938e0ce45ae439194660dbc54f438f94660db458642b18bda02ea080c36307020ac428e818702010d6662583591549089e2ef822682ef11cc0bb422d89be08b20bbc7f909be05da1c4cb631e7e13641c3cfc1135906f60de851d0a4e30a21bfc2c7103631b2104c20916b90d0e0c3834286270cdc5eb4095812a2d1c04a8381173d09ae1bd826b15c10b166728a5082d70cfc4e94027804e05ac5f2409381260b145cf40c1862603021bdc35f06d629da1bbcb1313361344583435789a230421aac355065e0cec4d6435595960cd44cd4313862616ba1a8c33315e10d3e1598082837306e45cf836714ed0a2e1888cd481bb0db41b78a50815f0374057401b80360a2a146c01b0519046600d811884ff006c13f405d8036017202bc01b00ad07de00d81f6869b006c836414980360522026c01b0099028600d80a081d7006c0754061803601821a5c01b0db9080600d82008693006c6c7434580361c121a0c01b076d0c9e00d8bb08647006c6c243218036366218fc01b1b110c6e00d8d928633006c3a642d780360b5a111c01b04450c5e00d8f668193006c0644039803600e218ac01b1e910c4e19e894486230454087899a861f0d9453d4045808a289c1b78a8685cb2f941b28b12850f0a1c5f1412f825e2f82162c35d06c6289a155c2ab05830cfc19989ac855732cc565426b86c20d7c52842678cca02f2124c33d161908261998b0483730d841ae8a86825f0cf4587406b97c22c3c19e8c4a80d3006c7b2406784d6099a014c3c71fa1009e01389d5066a2daa013c337068226b200dc0270052006c409887f06622834452402980360b947e38029004f078c00dc91f00360b040348067004e0e7c1918312804f009c409406588d63332013c2e5004e247c032859d00360b0416982c7049201ac1888209037204ba104c2c105ca009c2628315055600a20dcc7410f9e195c0dc812b005106e649d8861108617642ae88cc80d7006c032824905820b1c16982e5004e247c2ce83111222134c3a087cf03321e0c035810b025f0c1c014406b8cae1f1c4a9886502f6211a013c2e50412244448f80650b3a006c160812f05a60b1c124893b10c217640358885004e0b14556406b841201ac033831110720c0442188ab0ca6191c1b7866519f212fa097c91f00ca167448884d30622197c34387cf0cae006c160883f05a60b1c48d885d0bb2157446340c788da0642032c91f018e0194097413b843e179447b40c7818e01960348065136d031e17280c709e60c5c57b412f85ca0b04033806515ea031e1048028804f134c482401b80d2019409d80c70036009c12a824f0ece0b040e9850b00d2019c187855f03721242013c0650582074c285806900ce1d9c18d8255049e157c24881b9101221ca00dc0c7058201a4032802700360734172824f043204ca063c13b00d201940978319041211cc12a824f018e07642af8a8e863304bc3b38028825f247c09d8319025d0c6e19c833310050c66104891100d2) (ReplayFast.packedGroup 6 0x5b6199828f143d03b65b8821901d904065a6833d15a103b60048b5916e20024076810104320822080c68516e2086467a859d05a61e8422784c10bd208141e1867f00260024080816d001208f41998b070c7e2c2a037c36d00dd05b6113823d02da09040fd416d8666297a080c0ed16e2081467a83c30cfe004c004821909820b4c2f4816d047a07ec12085d50666296c52c8a4d020227da120c6570482096c140836306be27da140c33319d62962120c24105020ccc526428186de0dac5054241866633ac572423d84820a020b6c59d0cf22dc467a805b044e0f540f382f1047a05b41d942418cae0902140cb41161e0a0450e424185261754120429385262992120c24104b60a4e52589f905030b7c147425b86c2097c3c7863906a509065638a6504820dac3d1423b80122d62117c59f1545069e4de89d2831b0f24645418b84b62c3a08cc5550eb20ec456140bf88f606b2048c5e3031500561e68c8a801300540048a4306b6015e588859f161900ae10c8056802b0cfc05f80910b3e00ac2ce8015079a0f2c62b8c2b182604641af8bb28233175c32b90ad1e9a167c4ef8d031869005605f80910b3e0bcc01580090cfe195c00c822f023208ec4e781a7031a005208cc01906b630ac4e789df071e046468481a71876086c106850b09da0c54245422f8b3a178c0688c8b0aaa26f205fc0910b3e00ac004835b0b3a0cfc05f89ce84530bcc1b582ae81230cfc048418d88ea05ae23b824c812308ec0b5800913a60024179802b031a31246178091079a305c14385d3001217d432b81d3187e07bc3f782cb06be2eda048c009031a3124015867f0cae00640d3821504360834551831506d6005404885e3182e0f6461b418d801208ec6224015831a0052048c1a7041a006410d83150b3a1bfc18d80910499069e00c859d0aca15a432785570ab21a6c0fb849082d700ac004859d13a602fe2718291045e1a6c37f402b805608ec140800902d600ae01580bf0b3e08ec60f402b817e00ac1af859f05e62ecc002826a805702fc11d802b0b3e30ac62184c908da17440d38c3b067a0f3c5ef81cd146502fe19f8009047602fc1af836505ae0a4c11442d78012274c0e98be2852702fc004823b005630fc6178c4917360be43e940bf801208ec01580bf1846002414984c9185d0a4e14980090cbe30bc624846d0aa60b9c60b85d305ad0b9e00485e30a1a167417385d515461d7c5f642e788da132416b878f0aa21ca205fc009017e308a16bc65719dd02fe004802b1e9608ec149800905e630fc6178c49034e02fc2ea85d3146a2a8c60b80a704ba0a1a149c009188908ee004835a805700241ad802b04760a062cf8a43161908ee004802b02d7290c588402b867e00241ad816b005626ca0b5c009005605aa0dcca5d06c22ba208cc5d10bae3152084c36b06be29fa04fc36b06be2a0a015c02b041a086c10a821902a600241ad86570032167404f84e7013a0a347b9856119161a5c0e981190d16145c143859f188630d460f8c1303721fb204fc02b043200241ad809f0b9e178c18c83711afe08ec1d08108813f002401582150432054c1ad859d05020f0c2b086511b9a30141b8809f0526167c61d851d18690a0616b859f161a30ec61a8c1f153e0a042698d4e85af30dc61f8c2316223124551846f09a60dac6ce409f813e167c5868a9f05020dac842409f8cae0b5c32b8b2f19422afc32f836b0baa422a015c15300120d6c33e80190b3a00ac34b85e30dee0b9c273809d0aca34bc04f80790e020c6c1d8828c86330c646228c37189233c460b42e780561bdc2f285e300120d6c17383198b3e30ec6098c430c2630d2173c00906b6195c6228b11186e312460b837b07b10426143859f049100ae01581090eaa046c0c5402b8b3a158c004835b02a6373404e84c509ce15a4328867f06e230141e182930b3e277c60f8c3500560a6a149c00906b6195c1438bd302e20a4c16bc26b15461b846244293965e32845e78d13157d093610d820d0071015618a8054813f139c0a9817f038e08fa02bc0190b3a159404f85570ab204c202ac1f70c51002602a800905ae16742ee8dbb0bba142c02b80190b3a33dc18a824d0dfe0a4a02bc01f07a6015c0ee42d7846e0022149c0190aaa0ea41a442819886175454f40578b3a1bfc00c85610c9e1924321805680ab19fc00985dd0b3a0784004867f002601542ee859d05023f4a0fcca5f067a07e2140c2d50775093600c859d02eb0b4c1a687a080ab33d40ba83c916e216742ee82370c660a4c2aa824d0e3e015211bc019033f118406440259c9e3824752819f1d9500262ee8025001204262ce8cf700320b9c10c8f770ac60c142ab81310fd500260048025021226920fccbd50ba62f820d6c67d035904262ee859d00d70b4c3128632801319fc009859d0bba33dc00486ff0032377401c814f062a07dc18d901902110026194867f001200942ee859d076a0c640fc8adf00d507e60a98b49013a0d04138406b8012009411b867f002607e4194830f0cfe0cf45818b0b05022c1c0d385d300d50a06194815305ad07e632f83290cae16741408a2717ae2f745ef8af102a602fc0fc4341876222da194c0190b3a0b9c1a043198cfe00240128237002619fc2798153098a0b5e32f85dd0b3a0ed433f8657061e0a0419e8b031616))))) (q (q (q (ReplayFast.packedGroup 6 0x844140809704de199401580ab836a1cda04bc21101560ab404b86650056195c34382eb0f9d02ae332802b0cfe02ac18780978422321c332802b0cfe1a1c3e788ff012e346a055c737012f174c10e400f866e003a03fc07f0155013658384c91609003e33280c1009a025c5ac800f042236d4017802b0cae1a1c3e782eb069a09f4022890a801f0844276850b0256003c4f38db30926194c23b83cd01e6088c182409782620844026835104320184189801d0062025c1ea413182620d4205cca8717b62f541fa8cbe815717843b9821305921e9c05c8127053a07fc0554131809a08bc108404d81821994108802b16b201347a086570d0e1f3c1758045026217541a6831190b60182175c1990366087c4248301060e0f0c17582e90216049c01c848707921f2463c8be6809b2d640608665042200ac095800f009a0114098406180c20864328871a809b003c2ea826f10b6021a007c04d0366087c007877b1b660f4c190427d86222dfc13e8bee8183084433f82810181021e0438302859f0c84180412d825a047c1a240078fce0c9c00341ff8bc20b3c0ff829686cf0da41b28a0886bb17442f6816f1666324c2bb8616869b17542e88a9084df17542e98a8880eb09bc03a89e28697137455b43498ba20d062e98bea86232e8412f8a8a817717ac05d41f596ca29a40fa8b6885170c441458a0e8653174c5b9431f85960c662ea85d314d50c4e2da8b1485e70da41ae8a1485e30da41b389f885cf0a5c14e819d1035003e31080eb0076194400741e18b6a078204ec555013903462f180d083e717840f9418d8aae06320f6c47503d906c626981b0820f174c08340d381a622ba16bcd9b154901360d9804c81d706cc07542c58b560a4a02cc76700b203f2157c5ab1981080e50b836f14cd075e59a8363142d03fe0cc83a2805f0014017407f8c9a1e9a017c5ab0aaa08646a388b50bc600bc378859b060e1fac1d88bc916e2180a017c5ab0432290c5b885551a8e00bc3b38fdf03fa166c02c80ff00fd00be2d58219116a178c5b885551a8e166c183802f0fd60ec403fc603179100be2d582190aaa351c31083cb07a6075c017807e83af0c84101803880ff18841e583d30072031403f81d6826304c439b42ab8056072a120c67f098a34444f3814c847703140eb422f8256368c31440878ca607b4043413199fa3d02043c2e90262021c19042178bda1eec3f7858d0c3101a623a8068813f027c114420b98122fac60083d9180d062623885270311082610b88d48327064c26984d9135d073e56a84d3159d0086010820b13f5069e33081ce832726c426b8b7880e701cc28e8b5482eb05d41998c6682eb2d4c19e8ad682770b4c12b896704a903b6076836106be292a076ca6506d62b1a048c09106ce0d745324091966a0d845334057804602a2021ccd1149500ae2ce8057027600ac11d80ed00ae19fc0218281034d010e11d802b041205d42cf822f0476015c0488c1700ae08ec2ce8fdf0ca235240214175805608ec104816d01da19fc32b8c4518862a7c1c8817518260cb4192842507e609040c981a78672069a0c9c0ed0326252c0e98bde848330ec20e83f5186905d602b8091843205d4048423b80ae167435542118cfe009a0e7c6630cca2e120bac2eb1fbd015e0158175039e015a0f0c5e103c105d6004867f003216740ba80c0841328cc2cf8a3481df0e0407741cf80560ccc0764193976e167c5d940ed80122d942cf8b68805700140c9802b01d9064e11d80ed0482064c0e780090555064e0c9816d04d60824076859d05260842104c1cf0b3a03b40048193052605b45b48b5b15960824155c1c70555082632b8a6906d62d8c1c48d54839f03b412081cf001208220e7c59d01da064c149825b02da073c108c6570d0a0ccc5858b111aaa2c0a0e7c59d01da00240c9829302da195c5b38a6916d228645ad836f064a0fcc12081cf16c608260e982aa839f026c3a483f516c1064e0768cf507a600645b88193042216742ee86ff039d064e33f8009018208240c9423384662a542e98aa0846717542ed8c14832700240c982aa8057155400c821900560f4c1e5831f064204c4101c2332012080a149c55500290a0610c8d7c848300640158767046f3f7c1e582e9026108262ce82d3046e1e820e7c32102620c0a0c9c0ed0b3a155400a85dd039d058e32f86a881db0014004816316ba0c4c0b18193043200240768d7d072d03b60c9816301da15542ce8d47043222d42f18fa5181e0f0c54b8657048228b460e8d3b0841064e0b180090411058e0b1821902c6167466080ed00320c04183859b00b203fc0c940439892195c02183f5186d09062ce8cc1060e01640e9813482c708ec342816282db05b462485d5154505b62e885d91541058e135824101da15540048163038a0aaa0b1c009040a0b1432b859d02c60f0c0b68b0f1596283c58885ed0baa2ffc570416d866605b45b385d10501058e162865719161e2c16587ef05022c3c5078b031622197c2c681628503195c19684110666286408a8ce3079d05b60b683330c7a2e645388a1f0baa0f3a120c26b0481096e06e89fd06d6283a120c0ed0b3a330445a85cf0786195c1208b0f14a22c442f6825b15c109062ce8cc1078622d42e78ceb001208f61998b60845329841b08aec83f70abc114836f1421) (ReplayFast.packedGroup 6 0x175c2ec8a5281ef06441d08371166502de00780b70bca31b40b88005058e03da05bc00f019e02da0cdcb1d1656099c56d40b7804e066c3c580b7004e069c12d865706660cb450c8b5b16ba29a4204853c834f1e2c007802700562c3c32f825b0cae0b2c10b40b7801e033c01380b703370a9458840b7804e069c013878b0336096c05b419b84b6066a0d8c1b106da0dac4be41b1930e0dbc4bf419b8cae06c40cd833305961fbc5b08c9319e6145c0bb8b5e8363195c58782cb0fde2c246498cf30a2e05dc58341a79ace2c0a0c8cb0f06da064205bc027034e009c32b82c307ce0fac0d883f50b7a06cc15783c3016e107c54e809b146106ce586833316c906c611e8b08834f2c3c0cdc33316cd06465028b0e82f33464585403f82ca05e438e803e809b36d419e804c807f00fc62941898bb2175c54a41798bb2121c38e8a01022a295a01fc1650bb600fa039c9d309ae308a038c0730bde01c20bac4cf155102c6058801f033505960b28c4f0bb62aba0b2c5d90bae2a9a083c18708e2041a0a2c145170e19b45cb41458cde19c463e40279486009a095c2d5025504d615c83ed168504c64c784dd131904ae3038288824316d44d540fd89de1e62075c4c50dfa019a048cfdd1a6101665ca8ba2804f078c02c8281004d016602c80910412084c07585e501fa1e9c174827481fb31d414b40f780920a12048c1e3012203dc5b58c2506b22ee207bc11d001d024639f805880d3326c2908c7c80b3047411d876701ee01a408e838b0122078c10c830100b20c4c3298647055e09c400785ff028a302c0b3814d1e3d03de3b381e300d204ac27b8219062e0c0407e80590c8e008c157827101ed01a6095813100d20b8c1814069826204ac285812100d208dc24540698ca601a2098c12b09d6009e08e8026825704740ed412989ea335c27d4127993e148464041258a7e25044b584c712ad047608e81790ecd03de07b82b6812f1a6434b800b0766025a08eca43023a0b440fe80c8823b1d9c7ef82e905fe093c11c8fdf05fe16ac12b411b989a30642288c408203274c4e28451139903ce245869b0acd037e5cd8b3a816b0a6405a40cb9232240c464885f10820ebc48740c38ae6312a05cc1a70e6d02a61b18188812f10e48bd4091806a008c09a403f8e3a2ac201ec03f007a0002043c5ed02ad01c6637807080ff097c1a9407198ee149c038406197a2308a029c345063618d200dc959019a0f3428885e31b66342c029801b041e02a406f8fff1f51015e2a985f519da125c2be402f8cc2198c5fc400f801e00bc5b3404387321862017c00f00c2084432b8b590182010c07580571a0e0b2c017404381822d6400786570086015c18f802f8f760184007802b005e07d45a34043801e018404880c116b2010c32b821f10920c1c18083c300fe042c16d87e3215a1de44af8087090a11bc5b040618422003c5ac88a700c1010e0218211045e2d62048c5d10651021e5a58a1b16722ddc0c381c0808b03344ac8753023a04a41a240438172003c108867f008601146d08087042202e402180eb001e024401580c30e6e025c330802f171d030e2ea8d0710a6018204bc5e303621cdc1e186370322042c10c80ca810f084405c804301d6003c0488045005629b409385d502361cda021c0b9001e00ac33f8087018604c45da80f3012e04042ea804282031cdc0d88661078605d42aa85ab1915025e33f8097000a05a40ba85d119fd03ce007839a810f02e40078211005619fc02f80870186040433184cd0e6e17542e88169012e010a043c3cd0a22021c0da81250e1a36cc7ff40b9801e19fc0798da10171049e33f8da08173003c05c8b59024e0c6401587370cc2003c0178b64824f003c07980b916b2087c42483070786042c0938b7904c22dba093c849078606cc0078211024e17442e9806116e5049e01587370362046e0178b7a8173003c10880b9012301fc6438090817303cc007802b036a046c0938711000a02e40ba87bd0f061e7a093c11b039e134c1b28b4a82372d441b28ad481e7084439f8b58817319fc04b800502d202ec0ba408780ae0ab41b38ac906da285a03fc2f303ad015e1788202808b03340958086801f0cdc5f0833716b203cc060800f069a00bc32b8be313be289c5ff8b9e801f030407980450422003c03f8b5901721994015805713461cdc2ea831080af14342ef845b0716074434e8d6d00ae3692079c21100fe2d64075c1b3043e0284093811b01d60f2416740a1843e179c18280a10ca234a2050c21f03660c140508651044102e628881b6812f001410a8093859206fc2da83fa80ff0cdc0158093017201fc332878b012e195c8568f4d05860fa4017820b0f560c340b28bde812f025c108807f038e011205cc3370422025c03f8093038e03cc0304093866e0d4203fc3370172003c10880970cae024c5ac81b3043e01fc1a482cb0fde212418b8301060e2f8c3f58647076234cc601407f812e08445ac828100fd024e0498211190e2d6205cc097001e08b42f283cb080a1ecc1c5800a812f0cdc04b867f1aee07fc10e8211001e025c022826f098a195c19982c307ce2bc40958769078602e4513421d866e025c108800f1f82268a0ffc33716b2025c33f8d77055a0842098c67f0186134c5da4097866e1994015809704de04c402287368263)) (q (ReplayFast.packedGroup 6 0xa4131816b178d0556290815483bf196432d8b0482ab14e43db8ba6803f007c01a8155071a080203ac1df0bb201d2025c04b0a8507961e483d10635078e524811518d1076e6328115148d073e26381ce83af32a417c87c4839f32a41ca87c282ff0d940bf414785de051a03ec07d03d906fe2f68c4a835b14b463884630236019c27c8f3481f3009c08f87f903ca03e4099411f839a06b207cc2ef01f2047a0dccc31111a312a0dbc1b714c60d8457741b786d60d7c542418b876e07ba0c0c7951551031e2368ce9018d05fe33385ef058606042a141618bde14a2054c161067e20d443c888f0152222a0b0c81d1042203c05487fc82971a84428412d8b3223aa090c1c90191047e11a8cd881c70bb4071410397162c3a055c79d0fde02aa079cc5d1552317a075c35f0595038e1188c04817f1fbc3dd81031a0102de28b869481572e9c24b8746810300d405f402988ea00a2036c36d04d1015e2658080807700ec00280b7002200ec5b885ab039e08d412980e305b100ee01d806d0156004402b40ab8022009c4d2806d00763f0400880270156071c07b40ab804e0044036803b1f8200bc01581f9015501b60088027134a01b401d8011004e071c027406d80760044013802b0cfe004c03688ff0395027e5e28b1a80af17940d78da71b1500ee0138011134a00ec00880b7004e03ac02b806d004e00ac04e802f01ee02ea02bc01101d6009c05b803b007e00ac079830f00da00bc32b82c3215a0fa47a68057067a2c3c588809f07321eaa02bcbd917c2015c5ef40f3802203ac05b802700da00ec01f802f005602ea075c03b002202dc013802b013a03cc18780eb01ef3d0419e817881e700ec28585dd0b6a1d82075c02f0e6e07840fc40e18cc619844a740df9ac61eb204ec4e3013900fe2858291035900ee0138011007e01b401d802f0056013405d40db96622c3a05dc30f0e6d00fe0f0803e807700fc013801100560c3c0f0806d0396013c01f8011016e009c01d89a480db062c19e806d06823022036c5d70ba22fa201dc5e5033600ec697823f01ae01246db403f807e004401389a4805f198c33083c7005d00fe0088027125a00ac01f804f03b600fc06d404f8cfe360a01fc03f06e20044013892d0056013c3c581cb01be1a0c3c586570a85013e0088027016e01b40268313004e08fc01f85dd18fe0dc401581210b6a013c129827902fe15345d785e91e9d01b60cd871a807f004401380b7005619fc01f80e100da360c05d40e1809a02ee32f878b125a1cda036c67d02a6139c0e8806d029612fa01fc3130022009c49680b700560f0c05d878b007e054c03681b7098a072a05dc0bb01b700442ee85b502c206e205dc0270786004405b802b017600fc0a984e700da06da06bc15309ce05fa05dc011004e02dc015871b0336197c4968233009a1cda01fc04d0cbe1a1c3e78199125a00fc39b40718c9e04b454740538aa601fa008c071058e00442628071017619fc0e680b72012035c28981c51bb63444075875707a60f2c08f831b0646014c1a289c30d2e2e4206bc67f01ed02ee03882c70175014e1e983cb00a502ee03882d10196032204ec47303d2054c138809d079603ca04fc5ed010901c604f80710a26004426280b70cfe07140e68ddb1a2203ac3ab83d30796047c02986971b4e36b40e48f7e80e306fc04f8011098a02dc013807101ae3444239867d039e02ec1d085791a96038418e824e81af009c008807104b6027c05b867f0cae036c06b80ed195603042ed809b019e073c19684090bfe037c1bb8e3d05f606a206bc1cf035901c604f80b7004e074c12d82330382033c0e78cad00e1027e04f80110cfe035c0e680f7838a0ad206bc011046602dc18480270cfe195c12d80cf039e17fc07b8479056a2b7c53a82d717560184231832d215a057c0a982df04be17b421283d72012147c39c8f0d1d2e172c77e873507060e1406b8ab881ef033c008865703a63574039865f0bda32b42a1401181ee0b1c33f81d7002602dc1ad867f0022075e07b82c7004e096c01581d703b71e2c0e541d785a603de05b80f7039f16ac4a140f781ee073c2f28297053a2f4c12781c5022d073e33f80f70023004c0e6878b002103de0df80270056197c067878b01ee1cda0e0c47309c6365205dc4730eae0eb405d41ad8ff2079423984df017701f40d68132813f179405d82968023009c01586570e821f3c3ea86c10596004404f40f581ea093a0dfc5e5052e0a745e98049049d06e612b89ab009e15a20dbcf73169103de07b81fa836709d414b419b82a6139c04e41098cae0f12038c65f0cae150c038908481db26042688a2e81830d5c4e240b7816e030407685e5016e001416381c505cd03b605b8027005604240cd81b3037203b453781ca836704240cd867f1b42009c0cd80ed14de0aaa0cdc0b70212009c015867f06720ccc0cd801303660ccc33286570d0e1f3c0db8a5f013e0b2a0cdc027021202dc1998a5f0cca0304015867f019e066c53a81b794be1cdc34387d50d8206da0dccacb1e7e0cfc1c341b382f23f044cd4109816e073406040bb84ea34bc692401180220d7c1b58a7d02122a0405d8a7880232c3c00881b3017606e20dbcb0f00220ac40d9ca5306c22b8a0cdc229033500460088a5a8323064453085db162d069e68e8b0a8323) (ReplayFast.packedGroup 6 0x1d043ea86c10f9e0664390871d078604d409740338102016433b8c4d0102016433b80330036074c2f28005042a015421b8c31165200fc2b4859d17ca010c62340558102016433b80330036074c2f28005042a30c45b68b29007e159c55a85510b3a02c40618be5188e1744021c17f162500fe2ff816716da2ca41e18d6100c6030c62385d10aa630942368b1305ca06e47ae849705ea3b52019c01b000a08542f28059010213b406f867716da00cc32d8b128067006c33b800502ce00fc21b81d30bca08541e980550066077417282cb0a862f943dd804280b3283400d8005010202bc56f8059016e320c62e8c7b164a00241d3879f038a1f3c5208199169e0f0c04240b7816e002402c8a0d015e2b7c00d82770e821f543e686c11e9a24244868b07185a0cf41ae40b780b228346184059941a02bc00d805909e6085401d811b15be118c00281670bfe3cda058cb29162630941728c4b0ba2031a031cc25189611b42e882e50f1d016650680af15be006c0028059189a00245b686870fae101c3e7819900c60f0c14380858bca349403e40638e3a03ca02cca0d003600145b680af09e62b7c10a80810162002434387cd1e9a02141b8806304920854163817100b203d2031c0090d0e1f347a680850bfe17bc69e8ba71b8e3cec28b806300ee02ec2e88c3c80c73b641b8815f04ee0e4c16380f51e2a091415180d300c502c600d80050bfe2834057821502ce2b7c2798ed9184a2c4c62082fb0f8902be506808100360854022803b189a2834057801b000a2db40408215008a00ec08d8463086e17fc0b38dc51b8606bc4cc82cb0a862f943dd83990c3502be040801b141a085402280b1007602bc62640b182e2249413a40af800a2db41638215008a00ec08d859d086e059c6568156810b19a435f8aff0f563262010c5e5058e05c40ea802104e90206506801b1712013e2f2804e80fb09d40b84075842a17940b8837f00b308c413a404f842a05c45e9837e8037013c058801a80ab142c2768055062a0f2c245403f89da00a200dc01b134a00fa028c65705961fbc2f78aff0a02021200dc04f015e013c0e6805104b600fc02780f9003600ec10280090cae0164341807303120b2c10b8d5c80a300fc00d825b00a200ec10280090cfe053402cc65f0d0e1cdc3e78165032201d439681991779014601f801b0076096c106821b0012195c18a865f0f161cdc6558241018203b4196810b013610240d4401b8242006c01f825b0012195c02884d70516272c0b6898101b226e2028c47f0cae1d043e78199059601d41a5401b809e073401f804f00a2006c4f1833f16390146027850d04b600fc004865700a203e41ad805913d214a4165844f0f9e1d042628683016e153a028c04f007e002433f865f0036053412d86570d0e1f3c0cc82cb00ea1764098833f14a9006e2f1850d079a01f468580510035016e0cd808100b500fe027803f016307440644079994a325c62d83d9194d016e02d815309ce044c06b807900720a341d8856704961582030c5e300f200e40c683c90496159a01fc03f00bb28345c4405b8a16017201fc04f00c200fc02d85dd0256032201fc1cd034206dc1ad803f03a62ca4115813701e228dc07b80010162059c2ff80eb017e399207bcaa501363062078c1cd06b600fc0e98137034208ac28685e302ce17fc687869c81d7059c5608c9519222aec0298bca817f061c5dc4061809e0184057c2d3033e07c203dc4f70456053409b807a815741d40578ccb04ad01ee0b385ff1cf501860308a0d158101865068b13141a06dc1ad8c4d141a2db432d82c307d62a940b3869500c231f42938c9080c32ee40788c4a809f0184027807b16160cf40ca8bdc80c3013c03d8c3f153a2c2c1b585d9067e27341ad8c3b0cc201842f78657017e042434a84c5020901861ad8c3b187e2a741b58c29153a1764004865703960b2c05585531879013e03d806101d6016c0a78009141a004c5c4818504920704330804f0176175409740eb80c201ec08c80eb001203dc583865f02e503ae03d833d00c2046432f800901ee05cc5ec4061824e01ec5068061162229442ec80bf09b229d40e0899a817f002413581ca80c3049c1ad807b141a0cfc05f89d3154607041b5806103d102fe32b810104d607a426982d71756307c2ec80eb017d07a6004816d0395040600481c11312273c1b585d90201049e093807a83031a1c3ea86c10269049e1ad865f0012049c1358657030230bc61585d903960b2c05f4181899a05ce2908796824f2a8c54c8a8d153d01fe4e489d31a7a273a03dca0d188201ec03f805b141a2a945898c4718960dac32d86670baa17d434a851d187101ee5068b1300fe28345528119171216d41b58c310cb6004c51b807b195206042ed8199183205cc59f8c2480f7131403d8ade80ff2834589835b141a31345528c4718962ee42a985ef06d6176432d807e80d3059c56082cb05861fbc1f58b6d0d2a07bc034812719062acc0788bc2832b053c08cc1190329079e2ee85b519ee2fc40c68038829f033c2da81950436053a0b9c16b09f200a20b5c16b0ab2005202dccf50b4e2dc402d814f846a079c18d81730499046633d8cf50b4e08d408c407b8bba16d467b8ddd0dfe00e40fb814f00f505ae0c681f70551040632b86090396058426281010053))) (q (q (ReplayFast.packedGroup 6 0x1484512801516b5014632d86890cea00c432e86430d1e13147db89ad139e0b740288111139a14845128015138901464e3846d21b2154c4e8404b808e006c02186890cea00c434784c51f6e00fc02589cf00fe2bfc4e68371039a04443988981138e262423685d9079d012e344867500623edc08e800306622d9457f8d3d06e22d8c39881cd022229a450c825b16ba176402b40478036010c34486750062190c3478fb7023a000c01f8acb161a266c2f78143008e012c0288f4d15fe0e045704051841a0474344864317da29442ec8fb7161a17bc4cd8675006219043dc8051141e072437a832b15b20acc30d81cd034d01463c9877502ea146458581111609012e00185ff02b63a1a023c043023a000c565899b006213141028563161e178c58185031611006e02186890cea00c4321868f098a3edc08e803f158a1f2c00d8b0d160a2c2c2f7815503160dcc00f401b8d12190c5f68043023a2b140ef87cb0d1219d4018865d1f6e00fc00d8c1f183a2a5c2f785210bb20dac34a401b8f961a2433a80310c861a3c2628fb7008e173c2ec8561153e2a741e1801a808f3edc34784c50d1219d401887cb023a2b140ef804703ae30ea023c68f098a1a2433a803108da1f2c08e8ac503be000c0eb8a9d06d630f45b18b3d0a0d010e01f802700330064023804d0b6e000c5a3833113821f2c5ee866b05ba196c7e380310a42010c5ef85ef1a7a1fbc028804b17da06d434a404b8aa2190c86c868d08da012a028c5d117c1010e02385b100990066023804d0b6e196c001835506ca0cbc3e58b631f8e00c400c8b65008600142ec8a68803317bc00c85d70fa100664538b5b003205ac5ae404d800635e40018b4706662f92025c4ef17ad011e578800315960cdc58983550b6e011c3e58b0a808f2bc40018acb066e2c4c1aa8fc7006216dc02386910d260c3c0e781ab1609011e1bc8fc700621afc3fa84290b6e0e74528800517da2c3c58686430ba2356434684ef03bd010e7c7829f098a32a4018403f8006010c5b48b11007e04745f140438086313400182a48087000c5b4803f17c60474588865b0b6e1a243218bed15460dac02189d31f8e00c4347816d098a13c46548c3e8087010c0138b108087000c1988b68807f009c1978b10806300c40138b068063196c0188c2b00062d7c1998c310b6e1a243218bed15320dac01f8c2f0bde17640258381175900fe0018b5f066630c401f8bd9066227242db8ac518361a3c26286890c860b7406781c5116e081451783c3051d00fe001832f16bd00e63cc85b902fa04ea019c5b90169005e00b8381153500c60138b0700062d7c19985b1186100be2e98cc2805b25fc4c383a5133900965108a7319ce2dd2005c00b03262e0426a8b92804310147b483c0803b009c5c440198a42131c3e081ee8017064c4da4009858e085404140038012023c001800b071a04740048003011e002c1c680190012000c047800b071a00743038dd3008d000e01380030012283409689208007000c00cc1d3004208d42d8867b001200642cb85e9004a054c6028d7f1eaa0b6c1b886030382033c67a8013040a0f0c6a584c51e9e00b2012c021046a19ec2d5875904ca0022010c1d3141a00240128020805b226c4a0828f109d00960a9808d02e2070430384c106ea2ca40128417006209c400c852f0976072a012c41712e6239c4bc887102ce014a010c009141a02340b883750032181c260841700422ca4092802501c21cda012c06912d500860468171019a07140654003804e0174001801d8012031411a85ab0b2e434c6af4003823a00240468171141a181c00184c10042047c0e680cb165207341a3802d003a04cc20b83750032022404685bb0bc6113c2a680a3004a052c139820700a201ca012c97b082e00640b089728043002404681710c0e130420b8a0d06ea0064018802d003a008409c84730a5e09c436c84c503962482010ca0d0012181c260808d02e2105c1ba803104e2008459482b50a5e0c946588401102a220403289068043007401680cd0042144c0484021818a0762001c009141a02340b88375005a00743038003098204e40998417019a073400c81ad00ce072a001c009011a05c430384c1082e28341848003039a008459480a900f500860048309141a0084001c01d018a3dfc0c18089011613e42988067000600941fb881c804307340468171019a032a004c0270011007e68e8b10803717bc0c54009805e007c00d81c70012007c0d0801b039a2e2200dc009003e006c00285e50042139c071805a80430084004801f03422e22010c009003e006c0198020803f010c00d8009042a00ec01989a501c608542f2801f1b6e02941a28d29007100ce10a85e5058e0974052803f06fe00cc12780e3068a0182021c01b00120854002804301023f1c04e804d02362ca45f282e502ce10dc16580790f761fbc30d83990535013610a80e302a6179402685670ad2293c12181b2809b010c0f28dc0808705c403a80e304e900fe118807c806719f40a34009801200be00d813d00260782004c01b042a0014040805903a600cc01d80450a1a0134017803b0012179401f80db074e17440b7834f017500fe14380090e821f347a687cf033200ec32b803f013e1c7427f846d0786159c2a890d905ee040c57d8b0f02c60e640b7403f8012) (ReplayFast.packedGroup 6 0x442f180070002000c01a80b5009213041698bf10c66117c0068f7f1abe04ec2c8856b052633d409b800b00a204a42118e711baa39ac73b803d038500260018acb000e178c28a801300120cfc0128007067e000c011802b0a3a2e344068b828057001c26a853b0a2a178c3ca81990f0a0f0c3af8560804713542908fc3050500560038003002a0cec0138aca802b000c5a34009802a0f340668070800f000c4d64001800601144d68045008226040228001000e139408886890ce600244ed89d913ae1964236802313160dbc4ee86e106160b32011c023000d0026003850d0d12190407d4007803a0474022802b0002278400e805313520b741b68007137e27d44c9866b070227cc6d48afd0f5500060008009009e0072004c023000301144c48001005601144ea40018082103405580270136044409b8009000100ae33f801d023a00ac33f8046805701140158007000626544cb82e1130e195c1c0802e80570114020867f003a195c01d899d040a08540d889870bb600ac01682b307420dc44d09084805701140208003007625fc4ce867f042a06c44c385db00ae267c04d8205132a19944028801003a0e4c32b802d12160c9415987ef07de0e841b881a502123f342f481bb09820a840158b0f010e269a02bc003132a05dc28b90850702265a02ac047162500960128b1e80a70b4c11340458006014c0138045067e2b2a022c04500062dac029c04506720cc4025c0271625012602483310672009c50940498006288419f8027141101160208003009228640248111008a3edc0254051821e0434567404b8082047409b80030022002405a8a6905a604ec1138117052a2d6a024c0410222011408e81371f6e000c19880110012283c16980b50276089c5288117052a2c0a022c0270006010c1aa8b4680870cc419a8af08083010c34486410a1e0102021c1cd003901063a28010806f16cc00940358b661a2434786430cea005427a402f8a3e2c3a011c6890c86089200cc5530bea175412f82e101dd004e630868880130a2c4e38a2d021a2c12003c00703c20042003c0070012048c05040098012029c2f282150b6e24946db400980060024009801902d1001e0538515005e009c0208037006a008c1e480070e1a15341df85c51195010601780a70bca01047bd80b31b49010605385e5115a00bc2f2871e805f00bc00480a700ee0e345dd8096805f145400981eb0b6619245f640299b721a7200bc66b002d009600183311701007e013854f003e000c06a800e803f1e6458982bd1652153c2878ccf00520f0c67a8c39003e08ac0ed81d31332009408a8a36804b31441ec81e2803f333c2a7802918720f0c67a801f0a1e28dc623836d004a1ebc6678c1918960fd401740298a9e143c0208029187101061b68a3680530af400f854f0a1e333c020822b03a609440148115065e000c51040418a1e00943be8dcb0053000c06a8bb4804b0814204841105fa000c16e82150049007e2a7850f0d36333c2f485b50f362c542b184a51ee615445e68c31183228dc61c8c4b020e2ee200dc2bf04f5004601f80030086006c00f8047005201041998011042a29a45ad820d043601140e28a18808b175c1b5865b064a0fbc04d88a703a601b429e8b6302162d74228839f062a04fc21040418052010c00d801f008e000c022804100860e8400f836b0cb600fc014801b1832175c02482c30d82046c159861b003606fc01f40498036010c00f81d3008d010600d80290086007c023800300820116552800502e209741638215033a093c0e28048808300a400d8c19007e0dc42eb801f00062dac32d836b05961fbc33587ab189500a6020865f0052000c00f804106662d740228a1906da010c00d80470096000c00f8041066600fc2e88b6680970ccc001802b017a074c5b14045803e010c00d81c5008d0106021801b003e011c0e2801b003e00fc51b836d008a2a9402085d11895010601f801b003e010c0b88259000a311c32d82c307d6010462540458052006c6128a37003e04541b6800316d60b742f1865b007e05ec39782fd040a12946238c4b05ba0db432d82cd08de30e2014c043023a006c00f80470cb6000c01f80cd008a034402f8031038a0b140148215098a05b412d804b16d605145528c4b187228dc62382dd02f6154c2ba404b800602e2023c0030582000c5b5833113a9007e021811d003e000c00d8b1315960ce408e8a0f038a266a00fc01b00860474589803f003e2c342cf800315960ce44cd8657008e2c0c01d85d7042a037416587bb03a6069c15c8b0e808f006c021811d162600fc00f8b0d0b3e000c56586651102178c0238511079a00a458784c50301011e021811d007e006c589800315960ce44cd801f161a074c32b8a7517f61f3c3c187a902f629440b8825900822c3a00fc0030036010c08e8b13159600fc32b800514a2176400f8b0b039a283c12d8ae106862c2200fc043023a006c589800315960ce401f801f005604740028a510bb2266c56586650cae1a1c3e78c73038a283a00fc5350086047400d8b1300062b2c0028a510b56155419c899b0cae22042628a7502f200a42398fbf1f4e2c0c00f81a3141d006e2db8003007e1a3c34484c50c8619d4018801b008e012c3f787f30332101c028833100a604441418b5c80a7000c1988d3f16c6)) (q (ReplayFast.packedGroup 4 0x1c00885ad161a000419880130672001c0088b0f0066294400c8ae08027010c000c029002600ac19f815f000216ac62340138052000c015833f02be00042da8b9d0cce007402780130bb20dac32d859d0bde0092015c003159500a60af85b7000100962a182cb06f9008e013801f133500661b0801880431824008401f803e000c00888a7004201342da827f0001008600885b5000200240018b630bba1cec3cc80fd1f8e190c2628b5d0062323c07f86a6803f0b7419780110bba00242da801f08fe008439d87991a7e190c33a84c5191e158c01883c3040a1c74037877503323d3401186a717b9008e00484c1038a17a40f78a3080430044002833305ba196c5dc8aa50576312a00fc0110b6a0cc41998009003e24844ea804d184a065c0b58624803f00442da8331065e17742d8801f1faa270200fc0110b62000c07e803917ad00560ac81f28027000c136400d9096259a005c9470ac500262da800b0bba00242a6814880171774004854d0c6615240478dd30e8900262ee80090a8e15040a486330c5a023c6e980e680131774667800b004217747bd800901d2374c317400b803e18b2004c5dd08b6152c0144005842a00140018092800f057c01380548003001c001800116c5001e00a811d000e005400080110bba01aa003c0150012) (q (ReplayFast.packedGroup 3 0x16cc004868f000213a4009400180020034169813d071500062ee85b319ee003409e85ad04720b4c34486430016323c0008019064e00540f3818f011a181c0ae809500360a9c45d40158bba00242d9800d0d12190c0058141048e0b5400a867f0c1202b401181bd0039008e00682d3027a0252000c5b30d1e13bc0008022803316cc3448643191e3e9400685b30d12190c0a08247191e04f4169867f0012182400c8431037a025400e400d8b6600242ee8633001a03946cf86890c82190c0a88c8e801b16cc2d88255001a095a00ece4b1bfa026479040198bba00da009c4e11a7d001e00f8aca8003009c00083310672) (ReplayFast.packedGroup 1 0x18021000200fa001c009000a0044001801f001e0474260800714a22c3c2f4801715c1001600280108013007c02540018002002466b85308003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32980 : (runProg 6 (evenMask 217) (s32980,get4 s32980 0) p32980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h80 h84 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32980 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3985,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z4928,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5629 u109 109),Z1897,Z1897⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6863,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4268 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5231 u93 93) u117 117),Z1082,Z1082⟩,⟨(R Z2157 u46 46),(R Z5812 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u28 Z3080 28),Z7179,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u65 Z427 65),Z4464,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5350,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2313,Z6128,Z2313,Z2313⟩,⟨Z3456,Z7654,Z3456,Z3456⟩⟩,⟨⟨Z599,(R (R Z4739 u36 36) u100 100),Z599,Z599⟩,⟨(R u63 Z1566 63),Z5471,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2645,Z6500,Z2645,Z2645⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4020 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z909 114),Z4964,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1950 u46 46),(R (R (R Z5668 u36 36) u100 100) u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2910,Z6895,Z2910,Z2910⟩⟩,⟨⟨Z270,Z4318,Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R Z5863 u117 117),Z2212,Z2212⟩,⟨(R u63 Z3229 63),Z7275,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z476,(R (R Z4508 u36 36) u100 100),Z476,Z476⟩,⟨Z1387,(R Z5382 u109 109),Z1387,Z1387⟩,⟨(R u63 Z2407 63),Z6216,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3534,Z7794,Z3534,Z3534⟩⟩,⟨⟨Z657,Z4790,Z657,Z657⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5511 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u50 50),Z6604,(R (R (R Z2689 u20 20) u36 36) u50 50),(R (R (R Z2689 u20 20) u36 36) u50 50)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4076 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1002 84),Z5026,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1987 7),(R (R Z5691 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z6973,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4364,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),(R Z5307 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2240,Z5964,Z2240,Z2240⟩,⟨Z3335,Z7366,Z3335,Z3335⟩⟩,⟨⟨Z499,Z4584,Z499,Z499⟩,⟨(R u28 Z1413 28),(R (R Z5427 u93 93) u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u80 Z2484 80),Z6284,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3594⟩,⟨⟨(R u7 Z725 7),(R (R Z4826 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z5548 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2731,Z6684,Z2731,Z2731⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4214,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1034,Z5205,Z1034,Z1034⟩,⟨Z2076,(R Z5779 u117 117),Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z7062,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4407 u93 93) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1248 57),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2271,Z6040,Z2271,Z2271⟩,⟨Z3386,Z7577,Z3386,Z3386⟩⟩,⟨⟨Z548,(R (R Z4634 u109 109) u117 117),Z548,Z548⟩,⟨(R u62 Z1509 62),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6428,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3663⟩,⟨⟨Z811,Z4857,Z811,Z811⟩,⟨Z1791,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1791,Z1791⟩,⟨(R u126 Z2813 126),Z6772,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3990,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4937,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5647 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2878,Z6878,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4278,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1098,Z5236,Z1098,Z1098⟩,⟨Z2180,(R Z5820 u109 109),Z2180,Z2180⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7221,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4477 u36 36) u100 100),Z436,Z436⟩,⟨Z1341,(R (R (R Z5355 u36 36) u100 100) u109 109),Z1341,Z1341⟩,⟨(R (R Z2320 u46 46) u61 61),Z6148,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,Z7672,Z3498,Z3498⟩⟩,⟨⟨Z615,(R (R Z4772 u36 36) u100 100),Z615,Z615⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R Z5484 u109 109) u117 117),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨Z2652,Z6520,Z2652,Z2652⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4036 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z940 u20 20),Z4981,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R (R Z5673 u36 36) u100 100),Z1957,Z1957⟩,⟨Z2920,Z6899,Z2920,Z2920⟩⟩,⟨⟨Z294,Z4328,Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5264 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2224,Z5878,Z2224,Z2224⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7320,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z481,(R Z4540 u117 117),Z481,Z481⟩,⟨(R Z1391 u92 92),(R Z5395 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2417 63),Z6240,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3550,Z7824,Z3550,Z3550⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4797,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u1 Z1672 1),(R Z5519 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 Z2694 114),Z6632,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1009 84),(R Z5052 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1995 7),(R (R (R Z5702 u36 36) u100 100) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2958 121),Z7005,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R Z4376 u36 36) u93 93) u100 100),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,⟨(R u84 Z1221 84),Z5314,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2245,Z5984,Z2245,Z2245⟩,⟨Z3353,Z7387,Z3353,Z3353⟩⟩,⟨⟨Z517,Z4596,Z517,Z517⟩,⟨Z1449,Z5432,Z1449,Z1449⟩,⟨(R u80 Z2493 80),Z6356,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3611⟩,⟨⟨(R u80 Z798 80),(R (R Z4840 u36 36) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u114 Z1744 114),(R (R Z5563 u93 93) u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2741 u61 61),Z6704,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5210 u36 36) u100 100),Z1046,Z1046⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5784 u117 117),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7114,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4422 u36 36) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1270 121),(R Z5335 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2278,Z6060,Z2278,Z2278⟩,⟨Z3422,Z7604,Z3422,Z3422⟩⟩,⟨⟨(R u28 Z556 28),Z4666,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1516 62),(R (R Z5451 u36 36) u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6444,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3675⟩,⟨⟨(R u1 Z825 1),(R (R Z4879 u109 109) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5604 u117 117),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2825,Z6811,Z2825,Z2825⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4000,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z899 114),Z4949,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1927,(R (R Z5654 u36 36) u100 100),Z1927,Z1927⟩,⟨Z2888,Z6885,Z2888,Z2888⟩⟩,⟨⟨Z259,Z4288,Z259,Z259⟩,⟨Z1108,Z5244,Z1108,Z1108⟩,⟨(R Z2187 u122 122),(R Z5830 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 Z3190 62),Z7229,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z456,(R (R Z4486 u36 36) u100 100),Z456,Z456⟩,⟨(R u28 Z1349 28),(R (R Z5360 u36 36) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u126 Z2391 126),Z6172,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z7684,Z3505,Z3505⟩⟩,⟨⟨Z623,(R Z4780 u117 117),Z623,Z623⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R Z5490 u117 117),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),(R (R Z4995 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1968,(R (R Z5678 u36 36) u100 100),Z1968,Z1968⟩,⟨(R Z2928 u128 128),Z6911,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z298,Z4336,Z298,Z298⟩,⟨(R u7 Z1149 7),Z5282,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2232,Z5910,Z2232,Z2232⟩,⟨Z3319,Z7330,Z3319,Z3319⟩⟩,⟨⟨Z486,Z4556,Z486,Z486⟩,⟨(R u28 Z1397 28),(R Z5413 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6252,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3570,Z7837,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z689 80),Z4806,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1689 65),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u84 Z2701 84),Z6652,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4192,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5196 u36 36) u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2044,Z5715,Z2044,Z2044⟩,⟨(R u121 Z2962 121),Z7033,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4386 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1225 84),Z5318,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2252,Z6008,Z2252,Z2252⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨Z523,(R Z4608 u117 117),Z523,Z523⟩,⟨Z1461,Z5436,Z1461,Z1461⟩,⟨Z2507,Z6380,Z2507,Z2507⟩,Z3632⟩,⟨⟨(R u80 Z802 80),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u114 Z1757 114),(R (R Z5581 u93 93) u117 117),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z2774 62),Z6722,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4248,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5219,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5794 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),Z7154,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4434,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R (R Z5340 u36 36) u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2287,Z6080,Z2287,Z2287⟩,⟨Z3428,Z7624,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z566 28),Z4700,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1553,(R Z5460 u117 117),Z1553,Z1553⟩,⟨Z2623,Z6460,Z2623,Z2623⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z4898 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,Z5614,Z1874,Z1874⟩,⟨(R u63 Z2833 63),Z6820,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z4954 u36 36) u100 100),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1937,(R (R Z5661 u36 36) u100 100),Z1937,Z1937⟩,⟨(R Z2900 u64 64),Z6890,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z265,Z4306,Z265,Z265⟩,⟨(R Z1126 u94 94),(R (R Z5249 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2198,(R Z5843 u117 117),Z2198,Z2198⟩,⟨(R u126 Z3198 126),Z7259,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z467,(R (R (R Z4500 u36 36) u100 100) u117 117),Z467,Z467⟩,⟨Z1378,Z5371,Z1378,Z1378⟩,⟨Z2402,Z6192,Z2402,Z2402⟩,⟨Z3521,Z7783,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4786,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1611 28),(R Z5503 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2663,Z6588,Z2663,Z2663⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z969 u87 87),Z5018,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1976,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1976,Z1976⟩,⟨(R u57 Z2945 57),Z6931,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4352,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1198,(R Z5289 u109 109),Z1198,Z1198⟩,⟨Z2236,Z5942,Z2236,Z2236⟩,⟨Z3323,Z7339,Z3323,Z3323⟩⟩,⟨⟨Z490,(R Z4576 u117 117),Z490,Z490⟩,⟨(R u28 Z1404 28),(R Z5421 u93 93),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6268,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3586,Z7847,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u84 Z2710 84),Z6668,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4201,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5200 u109 109),Z1023,Z1023⟩,⟨(R Z2055 u36 36),(R Z5748 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7049,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4402 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u87 87),(R Z5323 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2261,Z6028,Z2261,Z2261⟩,⟨Z3378,Z7563,Z3378,Z3378⟩⟩,⟨⟨(R Z541 u79 79),(R Z4624 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1471 u61 61),Z5441,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6404,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3647⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4850,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z1787 u36 36),(R (R Z5589 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u62 Z2787 62),Z6758,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4260 u93 93),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,(R Z5224 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z5800,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3058 121),Z7167,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4452,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1300 28),Z5345,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2293 u100 100),Z6104,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3446,Z7634,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z583 80),(R Z4716 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u63 Z1560 63),Z5466,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2631,Z6480,Z2631,Z2631⟩,Z3710⟩,⟨⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z5620,Z1888,Z1888⟩,⟨(R u63 Z2840 63),Z6850,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z4932,Z859,Z859⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R Z5630 u109 109),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6866,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4272,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,(R Z5232 u93 93),Z1086,Z1086⟩,⟨(R Z2159 u46 46),Z5814,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u28 Z3081 28),Z7184,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4472 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5352 u36 36) u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6133,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,Z7656,Z3458,Z3458⟩⟩,⟨⟨Z602,Z4748,Z602,Z602⟩,⟨(R u63 Z1568 63),(R Z5473 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2646,Z6508,Z2646,Z2646⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z910 114),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1951,(R (R Z5669 u36 36) u100 100),Z1951,Z1951⟩,⟨Z2911,Z6896,Z2911,Z2911⟩⟩,⟨⟨Z271,Z4320,Z271,Z271⟩,⟨(R u7 Z1137 7),(R (R Z5255 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2220,(R Z5864 u117 117),Z2220,Z2220⟩,⟨(R u63 Z3230 63),Z7284,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨(R Z1388 u92 92),Z5385,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2408,Z6220,Z2408,Z2408⟩,⟨Z3545,Z7795,Z3545,Z3545⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4791 u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1659,(R (R Z5513 u93 93) u109 109),Z1659,Z1659⟩,⟨(R (R Z2691 u20 20) u36 36),Z6612,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1003 84),(R Z5047 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1990 7),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),Z6976,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4369 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z5308 u117 117),Z1206,Z1206⟩,⟨Z2241,Z5968,Z2241,Z2241⟩,⟨Z3341,Z7367,Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4590 u109 109),Z503,Z503⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5428 u93 93),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2485,Z6288,Z2485,Z2485⟩,Z3595⟩,⟨⟨(R u80 Z795 80),Z4836,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1712,(R Z5557 u93 93),Z1712,Z1712⟩,⟨Z2735,Z6685,Z2735,Z2735⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4216,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,Z5206,Z1038,Z1038⟩,⟨(R (R Z2077 u100 100) u103 103),Z5780,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u57 Z3021 57),Z7064,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4408 u93 93) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1253 57),(R Z5329 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2272,Z6048,Z2272,Z2272⟩,⟨Z3388,Z7599,Z3388,Z3388⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4636 u109 109) u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u62 Z1510 62),(R (R Z5447 u36 36) u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6432,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3665⟩,⟨⟨(R u1 Z814 1),Z4865,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R (R Z5595 u36 36) u100 100),Z1805,Z1805⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6775,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3992,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),(R Z4938 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R Z5648 u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2882,Z6880,Z2882,Z2882⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4280,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1102,Z5237,Z1102,Z1102⟩,⟨(R Z2183 u122 122),(R Z5821 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7224,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4478 u36 36) u100 100),Z440,Z440⟩,⟨(R u28 Z1342 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u126 Z2386 126),Z6152,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩,⟨⟨Z618,Z4773,Z618,Z618⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5485 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2655,Z6524,Z2655,Z2655⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u20 20),Z4989,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1961,(R (R Z5675 u36 36) u100 100),Z1961,Z1961⟩,⟨Z2923,Z6900,Z2923,Z2923⟩⟩,⟨⟨Z295,Z4330,Z295,Z295⟩,⟨(R u7 Z1145 7),Z5265,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2226,Z5890,Z2226,Z2226⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7323,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z482,Z4544,Z482,Z482⟩,⟨(R Z1392 u92 92),Z5400,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z6244,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3551,Z7827,Z3551,Z3551⟩⟩,⟨⟨(R u80 Z679 80),Z4800,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u1 Z1674 1),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6636,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1012 84),Z5193,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1996 7),(R (R (R Z5703 u36 36) u100 100) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2959 121),Z7006,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R Z4380 u93 93),Z334,Z334⟩,⟨Z1222,(R (R Z5315 u36 36) u100 100),Z1222,Z1222⟩,⟨Z2246,Z5988,Z2246,Z2246⟩,⟨Z3355,Z7392,Z3355,Z3355⟩⟩,⟨⟨Z518,Z4602,Z518,Z518⟩,⟨Z1450,Z5433,Z1450,Z1450⟩,⟨(R u80 Z2495 80),Z6360,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3613⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4841 u36 36) u100 100) u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u114 Z1746 114),(R (R Z5564 u93 93) u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2743 u61 61),Z6708,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,Z5211,Z1047,Z1047⟩,⟨Z2083,(R Z5791 u109 109),Z2083,Z2083⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7124,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4424 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),(R (R Z5336 u93 93) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,Z6065,Z2280,Z2280⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩,⟨⟨(R u28 Z560 28),Z4668,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1518 62),(R (R Z5452 u36 36) u100 100),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,Z3677⟩,⟨⟨(R u1 Z827 1),(R Z4880 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u103 103),Z5605,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2826,Z6812,Z2826,Z2826⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4002 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z4950,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1928,(R (R Z5658 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2890,Z6887,Z2890,Z2890⟩⟩,⟨⟨Z261,Z4296,Z261,Z261⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R Z2188 u122 122),(R (R Z5832 u109 109) u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3192 62),Z7232,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z458,(R (R Z4488 u36 36) u100 100),Z458,Z458⟩,⟨Z1352,(R (R Z5361 u36 36) u100 100),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z6180,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,Z7727,Z3506,Z3506⟩⟩,⟨⟨Z624,Z4782,Z624,Z624⟩,⟨Z1606,Z5492,Z1606,Z1606⟩,⟨Z2659,Z6576,Z2659,Z2659⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z4997 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1971,(R (R (R Z5680 u36 36) u100 100) u109 109),Z1971,Z1971⟩,⟨(R Z2930 u128 128),Z6920,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4340 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨Z2233,Z5918,Z2233,Z2233⟩,⟨Z3320,Z7332,Z3320,Z3320⟩⟩,⟨⟨Z487,Z4562,Z487,Z487⟩,⟨(R u28 Z1398 28),Z5415,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z6257,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3575,Z7839,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z691 80),(R Z4809 u117 117),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2703 114),Z6656,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5197,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z2052 u36 36),Z5722,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2963 121),Z7037,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4388 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),(R Z5319 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6012,Z2254,Z2254⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩,⟨⟨Z529,Z4610,Z529,Z529⟩,⟨Z1464,Z5438,Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z6384,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3633⟩,⟨⟨(R u80 Z803 80),(R (R Z4846 u36 36) u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u114 Z1758 114),(R (R Z5582 u93 93) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z2780 62),Z6731,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4254,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5220,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),Z5797,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3046 121),Z7155,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4436,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5341,Z1288,Z1288⟩,⟨(R Z2289 u100 100),Z6084,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3430,Z7627,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z573 80),Z4704,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1554,Z5461,Z1554,Z1554⟩,⟨Z2626,Z6468,Z2626,Z2626⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R Z4899 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,Z5615,Z1876,Z1876⟩,⟨(R u63 Z2834 63),Z6822,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4014,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4956,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1945 u46 46),(R (R Z5663 u36 36) u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2902 u64 64),Z6892,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z267,Z4308,Z267,Z267⟩,⟨(R Z1127 u94 94),(R (R (R Z5250 u36 36) u100 100) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2204,Z5845,Z2204,Z2204⟩,⟨(R u126 Z3207 126),Z7262,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z469,(R (R Z4502 u36 36) u100 100),Z469,Z469⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨Z2403,Z6200,Z2403,Z2403⟩,⟨Z3522,Z7785,Z3522,Z3522⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4787 u36 36) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u28 Z1617 28),(R Z5504 u117 117),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2665,Z6592,Z2665,Z2665⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R Z4068 u93 93),Z35,Z35⟩,⟨(R u84 Z997 84),Z5019,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R (R Z5688 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z6950,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4356 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1202,(R Z5290 u109 109),Z1202,Z1202⟩,⟨Z2237,Z5950,Z2237,Z2237⟩,⟨Z3324,Z7342,Z3324,Z3324⟩⟩,⟨⟨Z491,Z4578,Z491,Z491⟩,⟨(R u28 Z1406 28),(R (R Z5423 u93 93) u109 109),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6272,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3589,Z7851,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4818 u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),(R (R Z5534 u93 93) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4204,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z5201,Z1025,Z1025⟩,⟨Z2070,Z5750,Z2070,Z2070⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7050,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4404 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1235,Z5324,Z1235,Z1235⟩,⟨(R Z2264 u36 36),Z6029,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3382,Z7569,Z3382,Z3382⟩⟩,⟨⟨(R Z544 u79 79),(R Z4630 u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1472 u61 61),(R (R Z5443 u36 36) u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u121 Z2547 121),Z6408,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4854,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1788 u36 36),(R (R (R Z5590 u36 36) u100 100) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u62 Z2792 62),Z6760,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4262,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1078,(R (R Z5227 u93 93) u109 109),Z1078,Z1078⟩,⟨(R u121 Z2125 121),Z5808,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3059 121),Z7169,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4456 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),Z5347,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2294 u100 100),Z6108,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3447,Z7637,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z585 80),Z4724,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u63 Z1563 63),Z5468,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2632,Z6484,Z2632,Z2632⟩,Z3713⟩,⟨⟨(R u65 Z851 65),Z4924,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5621 u117 117),Z1893,Z1893⟩,⟨Z2848,Z6852,Z2848,Z2848⟩,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨(R (R Z1919 u103 103) u109 109),Z5636,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6868,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4274,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5233 u93 93),Z1088,Z1088⟩,⟨(R Z2161 u46 46),(R Z5818 u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u28 Z3091 28),Z7185,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4474 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5353 u36 36) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6136,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,Z7658,Z3489,Z3489⟩⟩,⟨⟨Z606,Z4749,Z606,Z606⟩,⟨(R u63 Z1569 63),Z5476,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2649,Z6512,Z2649,Z2649⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4024,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4969 u93 93),Z917,Z917⟩,⟨Z1954,(R (R Z5670 u36 36) u100 100),Z1954,Z1954⟩,⟨Z2914,Z6897,Z2914,Z2914⟩⟩,⟨⟨Z292,(R (R Z4322 u36 36) u100 100),Z292,Z292⟩,⟨(R u7 Z1139 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2221,Z5866,Z2221,Z2221⟩,⟨(R u63 Z3231 63),Z7287,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z479,(R Z4524 u109 109),Z479,Z479⟩,⟨(R Z1389 u92 92),Z5387,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 Z2411 63),Z6224,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3546,Z7796,Z3546,Z3546⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4795 u117 117),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨(R u1 Z1663 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u50 50),Z6620,(R (R (R Z2692 u20 20) u36 36) u50 50),(R (R (R Z2692 u20 20) u36 36) u50 50)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1006 84),Z5048,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1992 7),(R (R Z5699 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6983,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4372 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),Z5310,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2242,Z5976,Z2242,Z2242⟩,⟨Z3351,Z7379,Z3351,Z3351⟩⟩,⟨⟨Z514,(R Z4592 u109 109),Z514,Z514⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z5429 u93 93),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u80 Z2487 80),Z6292,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3596⟩,⟨⟨(R u80 Z796 80),(R (R Z4838 u36 36) u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5561 u93 93) u109 109),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2738,Z6688,Z2738,Z2738⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4218,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1041,(R Z5208 u93 93),Z1041,Z1041⟩,⟨(R (R Z2078 u100 100) u103 103),Z5781,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u57 Z3022 57),Z7067,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4412 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1254 57),(R (R Z5332 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2274,Z6052,Z2274,Z2274⟩,⟨Z3390,Z7602,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z554 28),(R Z4640 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1513 62),(R (R Z5449 u36 36) u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6436,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3666⟩,⟨⟨(R u1 Z817 1),Z4866,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5596 u36 36) u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6778,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3994 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4939,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1924,Z5650,Z1924,Z1924⟩,⟨Z2884,Z6881,Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4282 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5239 u109 109),Z1103,Z1103⟩,⟨(R Z2185 u122 122),(R (R Z5828 u109 109) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7225,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z452,(R (R Z4479 u36 36) u100 100),Z452,Z452⟩,⟨(R u28 Z1346 28),(R (R Z5358 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u126 Z2388 126),Z6160,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,Z7681,Z3501,Z3501⟩⟩,⟨⟨Z620,Z4774,Z620,Z620⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R Z5486 u109 109),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2656,Z6528,Z2656,Z2656⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R (R Z4992 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1962,(R (R (R Z5676 u36 36) u100 100) u117 117),Z1962,Z1962⟩,⟨(R Z2925 u128 128),Z6901,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z296,Z4332,Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5273 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2228,Z5898,Z2228,Z2228⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7328,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z484,Z4548,Z484,Z484⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6245,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3564,Z7830,Z3564,Z3564⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4801 u36 36) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u1 Z1677 1),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2697,Z6644,Z2697,Z2697⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4112,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1015 84),(R Z5194 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1997 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2960 121),Z7023,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4382 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,Z5316,Z1223,Z1223⟩,⟨Z2248,Z5996,Z2248,Z2248⟩,⟨Z3357,Z7394,Z3357,Z3357⟩⟩,⟨⟨Z519,Z4603,Z519,Z519⟩,⟨Z1455,Z5434,Z1455,Z1455⟩,⟨(R u80 Z2498 80),Z6368,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3619⟩,⟨⟨(R u80 Z800 80),(R (R Z4842 u36 36) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u114 Z1755 114),(R (R Z5577 u93 93) u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2744 u61 61),Z6712,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),Z141,Z141⟩,⟨Z1049,Z5212,Z1049,Z1049⟩,⟨(R u57 Z2086 57),(R (R Z5792 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7139,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,Z4428,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5337 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,Z6068,Z2281,Z2281⟩,⟨Z3425,Z7615,Z3425,Z3425⟩⟩,⟨⟨Z561,(R Z4693 u117 117),Z561,Z561⟩,⟨(R u62 Z1519 62),(R Z5456 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2619,Z6452,Z2619,Z2619⟩,Z3689⟩,⟨⟨(R u1 Z828 1),(R Z4881 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨(R u63 Z2827 63),Z6815,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4004 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4952 u93 93),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1931,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1931,Z1931⟩,⟨Z2897,Z6888,Z2897,Z2897⟩⟩,⟨⟨Z263,(R Z4300 u117 117),Z263,Z263⟩,⟨(R Z1123 u94 94),(R (R Z5247 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z7234,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4494 u36 36) u100 100),Z459,Z459⟩,⟨Z1358,(R Z5369 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6184,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z7729,Z3517,Z3517⟩⟩,⟨⟨Z625,Z4784,Z625,Z625⟩,⟨(R u28 Z1607 28),(R Z5499 u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2660,Z6580,Z2660,Z2660⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R Z4999 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1974,(R (R (R Z5682 u36 36) u100 100) u109 109),Z1974,Z1974⟩,⟨(R u57 Z2939 57),Z6923,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4344,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,(R Z5287 u109 109),Z1184,Z1184⟩,⟨Z2234,Z5926,Z2234,Z2234⟩,⟨Z3321,Z7334,Z3321,Z3321⟩⟩,⟨⟨Z488,Z4564,Z488,Z488⟩,⟨(R u28 Z1400 28),(R Z5418 u93 93),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3581,Z7843,Z3581,Z3581⟩⟩,⟨⟨(R Z703 u94 94),Z4811,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6660,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4197 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5198,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z2053 u36 36),(R Z5743 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7041,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4390 u93 93) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),Z5320,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2255,Z6016,Z2255,Z2255⟩,⟨Z3375,Z7551,Z3375,Z3375⟩⟩,⟨⟨Z535,Z4614,Z535,Z535⟩,⟨(R Z1469 u61 61),(R Z5439 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6392,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3642⟩,⟨⟨(R u80 Z804 80),(R (R Z4847 u36 36) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1760 u100 100),(R (R Z5587 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 Z2781 62),Z6744,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4256,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5222 u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z5798 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3047 121),Z7158,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4440 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1290 28),Z5342,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2290 u100 100),Z6092,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3443,Z7630,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z577 80),(R Z4709 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1555,Z5462,Z1555,Z1555⟩,⟨Z2629,Z6472,Z2629,Z2629⟩,Z3707⟩,⟨⟨(R u65 Z845 65),Z4901,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5617 u109 109),Z1879,Z1879⟩,⟨(R u63 Z2836 63),Z6830,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4016,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z4962 u117 117),Z907,Z907⟩,⟨(R Z1948 u46 46),(R (R Z5665 u36 36) u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2905,Z6893,Z2905,Z2905⟩⟩,⟨⟨Z268,(R Z4313 u93 93),Z268,Z268⟩,⟨(R Z1128 u94 94),(R (R Z5251 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,(R Z5847 u117 117),Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z7263,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4504 u36 36) u100 100),Z470,Z470⟩,⟨Z1384,Z5379,Z1384,Z1384⟩,⟨(R u63 Z2404 63),Z6208,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3524,Z7791,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4788,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5506,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2666,Z6596,Z2666,Z2666⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z999 84),Z5022,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1984 7),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z6958,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4360,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R Z5303 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2238,Z5956,Z2238,Z2238⟩,⟨Z3326,Z7363,Z3326,Z3326⟩⟩,⟨⟨Z492,Z4580,Z492,Z492⟩,⟨(R u28 Z1407 28),(R Z5424 u93 93),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6276,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3591,Z7852,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4822 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2723,Z6676,Z2723,Z2723⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4206 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,Z5203,Z1027,Z1027⟩,⟨Z2071,Z5758,Z2071,Z2071⟩,⟨Z3018,Z7056,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4405 u93 93) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5325,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u36 36),Z6032,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3384,Z7571,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u79 79),(R Z4632 u109 109),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1504 62),(R (R Z5444 u36 36) u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u114 Z2596 114),Z6416,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3651⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4855 u117 117),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1789 u36 36),(R (R Z5591 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6761,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z3873⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4264,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1079,(R Z5228 u93 93),Z1079,Z1079⟩,⟨(R Z2131 u109 109),Z5809,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3060 121),Z7175,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4460,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,(R Z5348 u117 117),Z1313,Z1313⟩,⟨Z2306,Z6120,Z2306,Z2306⟩,⟨Z3452,Z7642,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z590 80),Z4734,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1564,(R Z5469 u117 117),Z1564,Z1564⟩,⟨Z2634,Z6488,Z2634,Z2634⟩,Z3715⟩,⟨⟨(R u65 Z853 65),(R (R Z4925 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5622,Z1894,Z1894⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6853,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3988,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),Z4934,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z5644,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6875,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4276,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,(R (R Z5235 u36 36) u100 100),Z1089,Z1089⟩,⟨(R Z2162 u46 46),(R (R Z5819 u109 109) u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3092 u64 64),Z7214,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4476 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5354 u36 36) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6144,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,Z7659,Z3491,Z3491⟩⟩,⟨⟨Z609,Z4768,Z609,Z609⟩,⟨Z1574,Z5479,Z1574,Z1574⟩,⟨Z2651,Z6516,Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R (R Z4979 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1955,Z1955⟩,⟨Z2916,Z6898,Z2916,Z2916⟩⟩,⟨⟨Z293,(R (R Z4324 u36 36) u100 100),Z293,Z293⟩,⟨(R u7 Z1141 7),Z5258,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2222,(R Z5869 u117 117),Z2222,Z2222⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7290,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z480,Z4536,Z480,Z480⟩,⟨(R Z1390 u92 92),(R (R Z5393 u109 109) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2413 63),Z6232,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3547,Z7822,Z3547,Z3547⟩⟩,⟨⟨(R Z677 u46 46),Z4796,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1666 1),(R Z5518 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u114 Z2693 114),Z6628,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1008 84),Z5049,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1993 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),Z7003,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1219 84),(R Z5313 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2243,Z5980,Z2243,Z2243⟩,⟨Z3352,Z7384,Z3352,Z3352⟩⟩,⟨⟨Z515,Z4594,Z515,Z515⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5431 u36 36) u100 100),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R u80 Z2489 80),Z6352,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3608⟩,⟨⟨(R u80 Z797 80),(R (R Z4839 u36 36) u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1743,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1743,Z1743⟩,⟨(R Z2740 u61 61),Z6700,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4220,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,Z5209,Z1044,Z1044⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z5783 u117 117),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7106,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4416 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5333 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2275,Z6056,Z2275,Z2275⟩,⟨Z3413,Z7603,Z3413,Z3413⟩⟩,⟨⟨Z555,(R Z4644 u109 109),Z555,Z555⟩,⟨(R u62 Z1515 62),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6440,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3670⟩,⟨⟨(R u1 Z823 1),(R Z4872 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5598,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u126 Z2818 126),Z6806,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z897 114),(R (R Z4940 u36 36) u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1925,(R (R Z5653 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2885,Z6884,Z2885,Z2885⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4284 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5243 u117 117),Z1105,Z1105⟩,⟨(R Z2186 u122 122),(R Z5829 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7227,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4484 u36 36) u100 100) u109 109),Z453,Z453⟩,⟨(R u28 Z1347 28),(R (R (R Z5359 u36 36) u100 100) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2390 126),Z6168,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,Z7682,Z3503,Z3503⟩⟩,⟨⟨Z621,(R Z4776 u109 109),Z621,Z621⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5489,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2657,Z6532,Z2657,Z2657⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4044,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R (R Z4993 u36 36) u100 100),Z943,Z943⟩,⟨Z1963,(R (R Z5677 u36 36) u100 100),Z1963,Z1963⟩,⟨(R Z2926 u128 128),Z6905,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z297,Z4334,Z297,Z297⟩,⟨(R u7 Z1148 7),Z5274,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,Z5902,Z2230,Z2230⟩,⟨Z3318,Z7329,Z3318,Z3318⟩⟩,⟨⟨Z485,Z4554,Z485,Z485⟩,⟨(R u28 Z1395 28),Z5409,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6248,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3566,Z7831,Z3566,Z3566⟩⟩,⟨⟨Z683,Z4803,Z683,Z683⟩,⟨(R u1 Z1678 1),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u84 Z2699 84),Z6648,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5195,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2030,Z5714,Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z7031,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4384 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,Z5317,Z1224,Z1224⟩,⟨Z2249,Z6004,Z2249,Z2249⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩,⟨⟨Z522,Z4604,Z522,Z522⟩,⟨Z1459,(R Z5435 u109 109),Z1459,Z1459⟩,⟨(R Z2501 u128 128),Z6376,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3620⟩,⟨⟨(R u80 Z801 80),(R (R Z4844 u36 36) u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1756,(R Z5578 u93 93),Z1756,Z1756⟩,⟨Z2772,Z6713,Z2772,Z2772⟩,Z3859⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4244,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5218 u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5793 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7141,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4432,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5338 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,Z6076,Z2284,Z2284⟩,⟨Z3427,Z7622,Z3427,Z3427⟩⟩,⟨⟨(R u28 Z562 28),(R Z4696 u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1520 62),Z5457,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2620,Z6457,Z2620,Z2620⟩,Z3690⟩,⟨⟨(R u1 Z830 1),Z4895,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1873,Z5612,Z1873,Z1873⟩,⟨(R u63 Z2830 63),Z6817,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4008,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z4953,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1934,(R (R Z5660 u36 36) u100 100),Z1934,Z1934⟩,⟨(R Z2899 u64 64),Z6889,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z264,Z4304,Z264,Z264⟩,⟨(R Z1124 u94 94),(R (R Z5248 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R Z5835 u109 109),Z2194,Z2194⟩,⟨(R u126 Z3197 126),Z7237,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z461,(R (R Z4496 u36 36) u100 100),Z461,Z461⟩,⟨Z1367,Z5370,Z1367,Z1367⟩,⟨Z2401,Z6188,Z2401,Z2401⟩,⟨Z3519,Z7779,Z3519,Z3519⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z4785 u93 93),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1608,Z5501,Z1608,Z1608⟩,⟨Z2661,Z6584,Z2661,Z2661⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,(R (R Z5000 u36 36) u100 100),Z958,Z958⟩,⟨Z1975,(R (R (R Z5684 u36 36) u100 100) u109 109),Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6928,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4350,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,(R (R Z5288 u109 109) u117 117),Z1197,Z1197⟩,⟨Z2235,Z5930,Z2235,Z2235⟩,⟨Z3322,Z7337,Z3322,Z3322⟩⟩,⟨⟨Z489,Z4572,Z489,Z489⟩,⟨(R u28 Z1401 28),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2459,Z6264,Z2459,Z2459⟩,⟨Z3585,Z7845,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z716 7),(R Z4813 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6664,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4200 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5199,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2054,(R Z5747 u117 117),Z2054,Z2054⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7047,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4392 u93 93) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,Z5322,Z1228,Z1228⟩,⟨Z2258,Z6020,Z2258,Z2258⟩,⟨Z3376,Z7561,Z3376,Z3376⟩⟩,⟨⟨(R Z540 u79 79),Z4616,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1470 u61 61),Z5440,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6400,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3645⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z4849,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1765,(R (R Z5588 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u62 Z2786 62),Z6755,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4258 u93 93),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1076,(R (R (R Z5223 u36 36) u93 93) u100 100),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z5799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3048 121),Z7159,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4444,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1291 28),(R Z5344 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2292 u100 100),Z6100,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3445,Z7631,Z3445,Z3445⟩⟩,⟨⟨(R u80 Z579 80),(R Z4712 u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u63 Z1557 63),(R Z5465 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2630,Z6476,Z2630,Z2630⟩,Z3708⟩,⟨⟨(R u65 Z847 65),Z4921,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5618,Z1885,Z1885⟩,⟨(R u63 Z2839 63),Z6849,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z908 114),Z4963,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1949 u46 46),(R (R Z5667 u36 36) u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2908,Z6894,Z2908,Z2908⟩⟩,⟨⟨Z269,(R Z4316 u93 93),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5253 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R Z5848 u117 117),Z2210,Z2210⟩,⟨(R u63 Z3228 63),Z7264,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z473,(R (R Z4506 u36 36) u100 100),Z473,Z473⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨Z2405,Z6212,Z2405,Z2405⟩,⟨Z3531,Z7793,Z3531,Z3531⟩⟩,⟨⟨Z652,Z4789,Z652,Z652⟩,⟨(R u80 Z1640 80),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2671,Z6600,Z2671,Z2671⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4074 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1000 84),(R Z5025 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1986 7),(R (R Z5690 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6971,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4362,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1204 u20 20),Z5304,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2239,Z5960,Z2239,Z2239⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨(R u28 Z1410 28),(R Z5426 u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6280,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R u7 Z723 7),(R Z4824 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5546 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2729,Z6680,Z2729,Z2729⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4208 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,(R Z5204 u117 117),Z1032,Z1032⟩,⟨Z2072,Z5771,Z2072,Z2072⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7059,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4406 u93 93) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5327 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2269,Z6036,Z2269,Z2269⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩,⟨⟨Z546,(R (R Z4633 u109 109) u117 117),Z546,Z546⟩,⟨(R u62 Z1507 62),(R (R Z5445 u36 36) u100 100),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u114 Z2602 114),Z6424,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3661⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4856,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R Z1790 u36 36),(R (R Z5593 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2812 126),Z6770,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3874⟩⟩,⟨⟨⟨Z194,(R (R Z4266 u36 36) u100 100),Z194,Z194⟩,⟨Z1080,(R Z5230 u93 93),Z1080,Z1080⟩,⟨Z2136,(R Z5811 u117 117),Z2136,Z2136⟩,⟨Z3071,Z7176,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z5349,Z1322,Z1322⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3454,Z7653,Z3454,Z3454⟩⟩,⟨⟨(R Z596 u92 92),Z4735,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1565,Z5470,Z1565,Z1565⟩,⟨Z2635,Z6492,Z2635,Z2635⟩,Z3716⟩,⟨⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R Z5628 u109 109) u117 117),Z1895,Z1895⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6855,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3984⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32980 ok32980)
