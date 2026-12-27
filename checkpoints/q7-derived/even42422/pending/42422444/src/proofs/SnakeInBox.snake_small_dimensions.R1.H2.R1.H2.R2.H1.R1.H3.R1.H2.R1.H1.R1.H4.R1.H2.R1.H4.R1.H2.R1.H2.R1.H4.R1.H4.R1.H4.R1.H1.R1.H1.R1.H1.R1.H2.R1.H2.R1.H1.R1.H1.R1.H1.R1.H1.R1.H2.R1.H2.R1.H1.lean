import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s32660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 882806691967041556) (lf 90117)) (node (lf 55528894275619) (lf 13422592072) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058124478226456714) (lf 9150485880549023481910) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023669) (lf 1130511269750145062) (lf 2023669) (lf 2023669))) (node (node (lf 9740205152083120300038) (lf 102263909990440) (lf 91265370996768) (lf 9740205152083120300038)) (node (lf 385063) (lf 7527136358968959959068) (lf 385063) (lf 385063)) (node (lf 12544308434414017740820) (lf 8486511185782886891584) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652382) (lf 138004682096710) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 139273) (lf 1053944576715079738) (lf 12348751914) (lf 139273)) (node (lf 136352328261814) (lf 1035937872303685672) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 7231862342004387381256) (lf 3195173) (lf 3195173))) (node (node (lf 8043492070650799079562) (lf 426024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 864791188308672564) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084387) (lf 137998775959574) (lf 61030211084387) (lf 61030211084387)) (node (lf 3490125) (lf 693631311247785996) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597573) (lf 1138728) (lf 1044916484390453268) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 136354072559706) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 9150639002936354357302) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 138002265882666) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 136348770959400) (lf 828753601907441700) (lf 42334217805837)) (node (lf 532525) (lf 8634058096983858167836) (lf 532525) (lf 532525)) (node (lf 66526963769429) (lf 9150639012831959007304) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 1130534363252768862) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1053952273028038728) (lf 127557308973160) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 1053968763756265512) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678058756990325784612) (lf 134699301928968) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522861) (lf 74771488653320) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 105564659515436) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747289221) (lf 918839882200645684) (lf 117111747289221) (lf 117111747289221)) (node (lf 1126030764565946570) (lf 137999044395034) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3539291) (lf 828752500785184780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 882787995034877974) (lf 4630585349)) (node (lf 7046766631) (lf 1116978477548240924) (lf 7046766631) (lf 7046766631)) (node (lf 16040730831) (lf 9150539925943575281722) (lf 16040730831) (lf 16040730831)) (node (lf 16712130743) (lf 134705745166440) (lf 16712130743) (lf 16712130743))) (node (node (lf 139275) (lf 1116987273641295883) (lf 909817290588504100) (lf 139275)) (node (lf 837769598262853778) (lf 1035922479140667432) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066955) (lf 1053958868151599188) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 666607513789169672) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747794) (lf 1008926169741606923) (lf 114362363347012) (lf 116558702747794)) (node (lf 96111964126363120197550110) (lf 9150404810258172526636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526567) (lf 137998104870924) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359035) (lf 8560172030501967134728) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 14630469684) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 116554944118836) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 138001460477984) (lf 15906480301) (lf 15906480301)) (node (lf 3424615) (lf 76971720097804) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 918820090991050763) (lf 738675007189975066) (lf 13221798021)) (node (lf 3020251173) (lf 7822239228152575868956) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 8043699256020504772672) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 138001863196740) (lf 2056379) (lf 2056379))) (node (node (lf 1695889) (lf 100062269456395) (lf 855775194571587622) (lf 1695889)) (node (lf 135802102669479) (lf 1008908577555300392) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195679) (lf 137998105485324) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 8191029983444245594120) (lf 3326231) (lf 3326231))) (node (node (lf 32437539397651) (lf 10469310492) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624304824) (lf 8043735273822407524396) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258185) (lf 1130493676355878932) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 112162668904506) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 7822257256844736544822) (lf 50032947060803) (lf 50032947060803)) (node (lf 1076488969238724782) (lf 1130507971080994852) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3424627) (lf 81368558338068) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 3441023) (lf 855765298966937620) (lf 548871)) (node (lf 55528894341157) (lf 126457528238156) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 138002669289510) (lf 2007219) (lf 2007219))) (node (node (lf 109960357789828) (lf 109960223064104) (lf 13960151072) (lf 109960357789828)) (node (lf 4228243499) (lf 864776897073512476) (lf 4228243499) (lf 4228243499)) (node (lf 134154714497172) (lf 1053947873035321408) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249018081) (lf 1130525565817438282) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 954868679756480523) (lf 114361961480254) (lf 14026940553)) (node (lf 34638576115739) (lf 112156897542184) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778806307) (lf 137997836435464) (lf 6778806307) (lf 6778806307)) (node (lf 3227943) (lf 738665111585325064) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 13422362664) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 981884780365135924) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076801067) (lf 134700241305622) (lf 61030076801067) (lf 61030076801067)) (node (lf 3473749) (lf 936833394283855884) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 1105972) (lf 693636811892932630) (lf 1597575)) (node (lf 127005338427555) (lf 15704342628) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027697804) (lf 8043645209526441345082) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958517) (lf 134705744511018) (lf 958517) (lf 958517))) (node (node (lf 86321394720901) (lf 864785695515344940) (lf 747687704002871332) (lf 86321394720901)) (node (lf 11215908652483279650832) (lf 9150593952646429409308) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1549291054346960968) (lf 1008918473428697164) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3482023) (lf 5682227753418909384712) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 1008918473160097803) (lf 882809985267433534) (lf 1220629)) (node (lf 12953559227) (lf 900814488306352172) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616135) (lf 1130531058946473992) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260721) (lf 855785093397463048) (lf 3260721) (lf 3260721))) (node (node (lf 846763051944411276) (lf 119858310889516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954873085387358340) (lf 105559827677236) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893035) (lf 137999044624410) (lf 893035) (lf 893035)) (node (lf 3408225) (lf 828753600296828940) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 999881586957139990) (lf 2483200005)) (node (lf 57727112224777) (lf 7379472334386467536924) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573325) (lf 1008908577824047162) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 1130511271360757822) (lf 2039929) (lf 2039929))) (node (node (lf 90119) (lf 112155286732811) (lf 8781695104366632828964) (lf 90119)) (node (lf 1387172460461588500) (lf 105557411659816) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1126021967331868874) (lf 9150593986731289870426) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244303) (lf 7231790284410349322248) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 1117012563684425818) (lf 1071967769371164742) (lf 1237015)) (node (lf 105015911309487) (lf 837764095402262572) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108013067185963174) (lf 134699570216972) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506491) (lf 909801897425715208) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 15704342580) (lf 12819095703) (lf 12819095703)) (node (lf 48933166948361) (lf 1053962166686400564) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960527) (lf 111058526748704) (lf 7449960527) (lf 7449960527)) (node (lf 3441003) (lf 675621313871790100) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 85768618082315) (lf 114359544397850) (lf 319495)) (node (lf 3020201997) (lf 8486322014807327686684) (lf 3020201997) (lf 3020201997)) (node (lf 14295916691) (lf 9150503900445091135552) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 138001863344196) (lf 2056381) (lf 2056381))) (node (node (lf 1302663) (lf 1116992771199516683) (lf 114360349933606) (lf 1302663)) (node (lf 105015642742935) (lf 900825483422728232) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 138001460928574) (lf 14967070879) (lf 14967070879)) (node (lf 3277083) (lf 7231817306008113594376) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 102265050841116) (lf 50031738707987) (lf 50031738707987)) (node (lf 140750441906360) (lf 9150539918246993887276) (lf 140750441906360) (lf 140750441906360)) (node (lf 57731139051561) (lf 134702523645972) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211591) (lf 7453151215494289850380) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 126456320278586) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 8486340043499488362550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317522370664) (lf 134704134389796) (lf 202317522370664) (lf 202317522370664)) (node (lf 3424633) (lf 738671705568083988) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 1105931) (lf 114359141974036) (lf 286739)) (node (lf 11544076450) (lf 14227898452) (lf 11544076450) (lf 11544076450)) (node (lf 1495254455082893324) (lf 981884781036519478) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2023603) (lf 1103509463195516966) (lf 2023603) (lf 2023603))) (node (node (lf 221195) (lf 119852807553035) (lf 107758045659168) (lf 221195)) (node (lf 7449600047) (lf 8043681221830785957916) (lf 7449600047) (lf 7449600047)) (node (lf 16577716375) (lf 954873078876897352) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 138003609157726) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 105559827677195) (lf 1071964475802632260) (lf 1812111379)) (node (lf 1414164371814629402) (lf 116554944118824) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 1130507969201946632) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 7010510420318724866056) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 15033172008) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 1116992771199516724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164705535475754) (lf 134704134275094) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3227993) (lf 76968632778764) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335443) (lf 12483387450) (lf 828752501456273430) (lf 1335443)) (node (lf 1035923583015338118) (lf 136355146301546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 8633941019886220738618) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 138001461477438) (lf 991351) (lf 991351))) (node (node (lf 112710479093893) (lf 981879282806915079) (lf 909817289648717860) (lf 112710479093893)) (node (lf 3557187619) (lf 819749693805658152) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 1117004865827799116) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 630578717441228808) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 1117004865827602443) (lf 1044949475510779966) (lf 46732801187861)) (node (lf 12953559197) (lf 94564711301164) (lf 12953559197) (lf 12953559197)) (node (lf 65427854647335) (lf 1103463281961631756) (lf 65427854647335) (lf 65427854647335)) (node (lf 3424565) (lf 101164197281800) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 128654404042796) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 981894675969933364) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 893029) (lf 137999044771866) (lf 893029) (lf 893029)) (node (lf 3539297) (lf 114358604873740) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10000343173) (lf 15704612970) (lf 738675003700281370) (lf 10000343173)) (node (lf 58827831894059) (lf 819740897712701468) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085524113) (lf 1053944574500438074) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988130267224) (lf 134704134602814) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 385055) (lf 9328951348) (lf 882806693175001126) (lf 385055)) (node (lf 11437512784544503578646) (lf 6711312424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 1035951066443448416) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 675614713043927048) (lf 3178773) (lf 3178773))) (node (node (lf 1252030385236402182) (lf 126453166162020) (lf 1044949476316086346) (lf 1252030385236402182)) (node (lf 864796144299327646) (lf 864785693166534700) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047274597) (lf 138002669076492) (lf 7047274597) (lf 7047274597)) (node (lf 3277119) (lf 1044909887320686600) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293663) (lf 116560447045686) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455598217) (lf 1053965465221333044) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960551) (lf 134705744511008) (lf 7449960551) (lf 7449960551)) (node (lf 3285391) (lf 7010456383720266088468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 84668301492250) (lf 1368199)) (node (lf 103365704188044) (lf 7527109337371195686940) (lf 103365704188044) (lf 103365704188044)) (node (lf 14698569923) (lf 8486457142587358347328) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1130534361507938372) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 918836583665713163) (lf 8781559997477323096102) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1008911876090232872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818520) (lf 1130480481410842632) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440925) (lf 101164196823048) (lf 3440925) (lf 3440925))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 9150566939844758159404) (lf 5033746499) (lf 5033746499)) (node (lf 66527500509225) (lf 138002669142036) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342663) (lf 8559955859918876213260) (lf 3342663) (lf 3342663))) (node (node (lf 6644129827) (lf 116561118134336) (lf 6644129827) (lf 6644129827)) (node (lf 113813212455107) (lf 7822284278442500816950) (lf 113813212455107) (lf 113813212455107)) (node (lf 958515) (lf 1103509463061299236) (lf 958515) (lf 958515)) (node (lf 3187075) (lf 936838892378947604) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 909808494495481876) (lf 1106053)) (node (lf 11544076420) (lf 123159932829786) (lf 11544076420) (lf 11544076420)) (node (lf 114912724082829) (lf 9150593966940080570422) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859795) (lf 134703328297002) (lf 1859795) (lf 1859795))) (node (node (lf 1269899) (lf 126453166161960) (lf 13959364640) (lf 1269899)) (node (lf 130854635823270) (lf 8043735265026314502172) (lf 130854635823270) (lf 130854635823270)) (node (lf 16510501014) (lf 1053952271081832520) (lf 16510501014) (lf 16510501014)) (node (lf 3252619) (lf 134705744511064) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 1053947873035026443) (lf 127555697705030) (lf 12013707411)) (node (lf 105016045559963) (lf 123152013983784) (lf 105016045559963) (lf 105016045559963)) (node (lf 1053968771877191842) (lf 137997836664840) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3326251) (lf 936839991085285384) (lf 3326251) (lf 3326251))) (node (node (lf 1279039888305586188) (lf 16643981352) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 117111747289283) (lf 1008908577555300404) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407546245323) (lf 1130534358420930582) (lf 131407546245323) (lf 131407546245323)) (node (lf 3391835) (lf 76970511826956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 13690830859) (lf 747680006213517334) (lf 1089541)) (node (lf 2751782949) (lf 954848888546983964) (lf 2751782949) (lf 2751782949)) (node (lf 7449731143) (lf 918836585276473402) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 138002266783818) (lf 974903) (lf 974903))) (node (node (lf 7526974222789667537028) (lf 94567328940076) (lf 1044936279626416164) (lf 7526974222789667537028)) (node (lf 12282388643) (lf 954857684640038952) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 9150566961834990714964) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 630578719320277000) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 1053958868151468043) (lf 107758045675588) (lf 117108525670547)) (node (lf 35738356244511) (lf 7822239236948668891180) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108608643239) (lf 1103472078054785036) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359031) (lf 882780298453483528) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 12885426228) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 112156897542196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315693613) (lf 137999715434528) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 101164465717260) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 819740897712504839) (lf 855768595756744730) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 85768618278940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1008921229322190992) (lf 900825485301841984) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058410315284664) (lf 1103509464806129726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187979) (lf 136348502523956) (lf 101166210547750) (lf 1187979)) (node (lf 101717107957911) (lf 1053942375476805672) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087583) (lf 1117019159478976612) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 7231799291609604079624) (lf 3211543) (lf 3211543))) (node (node (lf 12282224791) (lf 1053968765970890854) (lf 127557308317784) (lf 12282224791)) (node (lf 1581121) (lf 8633977040986658373676) (lf 1581121) (lf 1581121)) (node (lf 7047274569) (lf 1130485979774369812) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 666609712812425228) (lf 3408193) (lf 3408193))) (node (node (lf 10625612834976808796176) (lf 128655075131446) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1044949476249731208) (lf 1117019159478976564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877774) (lf 134701180600356) (lf 131407344877774) (lf 131407344877774)) (node (lf 3457393) (lf 738671705165398036) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740061023700435124228) (lf 94567328481320) (lf 101166075904032) (lf 9740061023700435124228)) (node (lf 1062952877763625100) (lf 837755299309240348) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 8486484164185122619456) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986864223) (lf 16442392646) (lf 7986864223) (lf 7986864223))) (node (node (lf 1140957193) (lf 102261292744715) (lf 1044926379995103270) (lf 1140957193)) (node (lf 12886417590) (lf 918844280247222312) (lf 12886417590) (lf 12886417590)) (node (lf 15101313232) (lf 1130485978969063432) (lf 15101313232) (lf 15101313232)) (node (lf 3178785) (lf 6125057697579801018376) (lf 3178785) (lf 3178785))) (node (node (lf 120407060603027) (lf 126454307012636) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624713411) (lf 1053936877919043628) (lf 13624713411) (lf 13624713411)) (node (lf 15638249672) (lf 1130488178931875862) (lf 15638249672) (lf 15638249672)) (node (lf 3342667) (lf 675616912738271244) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 128655746220096) (lf 12013854883) (lf 12013854883)) (node (lf 129207314800843) (lf 8486367065097252634678) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 134702523793446) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 936839991890591764) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 909828289731313684) (lf 155653)) (node (lf 29140078370853) (lf 128656283091016) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058123378647646346) (lf 918834386253217846) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2056437) (lf 137999849930790) (lf 2056437) (lf 2056437))) (node (node (lf 79174032212100) (lf 105562176487464) (lf 107756703268896) (lf 79174032212100)) (node (lf 516143) (lf 7822284264148849655836) (lf 516143) (lf 516143)) (node (lf 12544308436063486509076) (lf 8634085138372831739968) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640652350) (lf 134704134701130) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 270353) (lf 1116994970222805003) (lf 107756837699626) (lf 270353)) (node (lf 16644571321) (lf 1053952271081603112) (lf 16644571321) (lf 16644571321)) (node (lf 6913040483) (lf 1130493675550572552) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 738665110377365512) (lf 3227941) (lf 3227941))) (node (node (lf 8043618172539944263818) (lf 12214255656) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1017928978064244931) (lf 900819985864507444) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030211084331) (lf 138001058545686) (lf 61030211084331) (lf 61030211084331)) (node (lf 3375445) (lf 828747003226963980) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138823) (lf 11543830572) (lf 1071938082557329428) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 15033204832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886822541) (lf 7379562422871689527354) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 16846028842) (lf 991349) (lf 991349))) (node (node (lf 80999653353768227677749252) (lf 94561490010123) (lf 7231871364596804927524) (lf 80999653353768227677749252)) (node (lf 532521) (lf 1008892085149630492) (lf 532521) (lf 532521)) (node (lf 66526426865737) (lf 954875277900152908) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 1103512766159634536) (lf 3350935) (lf 3350935))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 127555697705048) (lf 12013756563)) (node (lf 1126004373065261210) (lf 1117019159478976552) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 107598678076771388835266596) (lf 137997836812296) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178801) (lf 909801896485928968) (lf 3178801) (lf 3178801))) (node (node (lf 86321998758028) (lf 109962706092076) (lf 86321998758028) (lf 86321998758028)) (node (lf 954875284611965122) (lf 954868679756480564) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1126029664987136202) (lf 138001058578458) (lf 1126029664987136202) (lf 1126029664987136202)) (node (lf 3162463) (lf 738667310608580620) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 15033171979) (lf 882787996242837526) (lf 1409392645)) (node (lf 57727112241161) (lf 774704901304713244) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966972619) (lf 981886980059775034) (lf 14966972619) (lf 14966972619)) (node (lf 2023655) (lf 138004280049768) (lf 2023655) (lf 2023655))) (node (node (lf 253969) (lf 100059182432267) (lf 114360215863332) (lf 253969)) (node (lf 1387172460461703204) (lf 1053936877918584872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 1117009263874310228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 6051198663690790535176) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 119853479051275) (lf 999906875724726340) (lf 116558232961156)) (node (lf 106115691405495) (lf 7084387488397454164012) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805726941351) (lf 134702523580428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391803) (lf 8781532959386884407304) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 15033172020) (lf 10671579287) (lf 10671579287)) (node (lf 57730333745223) (lf 1053958868151468084) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833036972) (lf 138001863180320) (lf 130307833036972) (lf 130307833036972)) (node (lf 3457383) (lf 909804096448970764) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 981870486713761799) (lf 828753601236353050) (lf 1105927)) (node (lf 3020251149) (lf 8043600157037493141532) (lf 3020251149) (lf 3020251149)) (node (lf 1745107) (lf 918839883811356736) (lf 1745107) (lf 1745107)) (node (lf 25502318700) (lf 134704134651972) (lf 25502318700) (lf 25502318700))) (node (node (lf 1302667) (lf 100064887078966) (lf 882796791127900198) (lf 1302667)) (node (lf 105015642841255) (lf 102261292744744) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321423) (lf 137998776573974) (lf 15101321423) (lf 15101321423)) (node (lf 3162395) (lf 693629111553441800) (lf 3162395) (lf 3162395))) (node (node (lf 50029725442067) (lf 94568469331996) (lf 50029725442067) (lf 50029725442067)) (node (lf 1153027620231151800) (lf 8265096202707324796972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258153) (lf 1130494775867523092) (lf 7047258153) (lf 7047258153)) (node (lf 3195205) (lf 7010429357724455305228) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 116560715481146) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 8043618185729653817398) (lf 58829979623499) (lf 58829979623499)) (node (lf 909421) (lf 1103489671851704356) (lf 909421) (lf 909421)) (node (lf 3252619) (lf 114359141662740) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3473791) (lf 882786895523250196) (lf 155659)) (node (lf 55528894275589) (lf 136353133035596) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928551710733) (lf 954863183272247350) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056439) (lf 134701315194918) (lf 2056439) (lf 2056439))) (node (node (lf 109960827576454) (lf 109960491499560) (lf 12348751904) (lf 109960827576454)) (node (lf 7449468971) (lf 8486367050803601473564) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 1116998268758032448) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018049) (lf 1103509465611436106) (lf 17249018049) (lf 17249018049))) (node (node (lf 114358941221000) (lf 981890277923356683) (lf 104465953390654) (lf 114358941221000)) (node (lf 34638576050203) (lf 1117004865827602472) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 134702523547656) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 8781388844198808289288) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236565) (lf 13690830888) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042054213) (lf 1008906378532012084) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 137998776188950) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490133) (lf 693631314334793740) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 1138740) (lf 82469277925398) (lf 1204363)) (node (lf 127005875298467) (lf 16643981412) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062962225558880396) (lf 8265006138411358617658) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 138004279394346) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 864785690750451723) (lf 8781397866791225835556) (lf 95118293082253)) (node (lf 1466419) (lf 1035913683048103964) (lf 1466419) (lf 1466419)) (node (lf 1549304248486494280) (lf 9150593979034708475980) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3547567) (lf 630578716770140168) (lf 3547567) (lf 3547567))) (node (node (lf 29139004465171) (lf 112156897542155) (lf 882809986475393086) (lf 29139004465171)) (node (lf 12685107373) (lf 954857684640104492) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 1103512759717183496) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 101164197134344) (lf 3309873) (lf 3309873))) (node (node (lf 103364630315148) (lf 123156845821996) (lf 103364630315148) (lf 103364630315148)) (node (lf 954875284410613892) (lf 1035933474257109044) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315742821) (lf 1130514567479771162) (lf 7315742821) (lf 7315742821)) (node (lf 3440993) (lf 747674509863337996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 15435874315) (lf 114359276339222) (lf 4630683653)) (node (lf 7046766601) (lf 8043555121041219354652) (lf 7046766601) (lf 7046766601)) (node (lf 123709085573321) (lf 8486511182484352008250) (lf 123709085573321) (lf 123709085573321)) (node (lf 13872496543863466164312) (lf 134702925660222) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 253963) (lf 116553870114827) (lf 101166210170918) (lf 253963)) (node (lf 1499191) (lf 116553870114856) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 1117012562409193562) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260687) (lf 666607516339306504) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 123152013983755) (lf 13959364678) (lf 10256632915856606773254)) (node (lf 105015911309471) (lf 8633913990591875072044) (lf 105015911309471) (lf 105015911309471)) (node (lf 1108016365787996326) (lf 137998105100300) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522875) (lf 114358336815112) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 16643981364) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 1117012562409111604) (lf 57729259970569) (lf 57729259970569)) (node (lf 909415) (lf 138002265882656) (lf 909415) (lf 909415)) (node (lf 3457387) (lf 6051225691885624573972) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 1053928081825431559) (lf 84668301262874) (lf 581639)) (node (lf 11068532857727317475340) (lf 9150404801462079504412) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1794259) (lf 8043735284817523802176) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 1130525565414785092) (lf 2105589) (lf 2105589))) (node (node (lf 1433735) (lf 864793387331960839) (lf 91265371258918) (lf 1433735)) (node (lf 135802505322647) (lf 918839882200645672) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926708908190) (lf 138002266234954) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 693629115311538184) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 105563585773596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 8265123224305089069100) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 1130507970007253012) (lf 8121032777) (lf 8121032777)) (node (lf 3227975) (lf 936830095748923404) (lf 3227975) (lf 3227975))) (node (node (lf 3422871587) (lf 128655343566906) (lf 3422871587) (lf 3422871587)) (node (lf 99740291179273090748661770) (lf 8633913996089433210934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974965) (lf 138002669273124) (lf 974965) (lf 974965)) (node (lf 3449251) (lf 828752501322055700) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 94567060045835) (lf 81369766608916) (lf 548883)) (node (lf 94569074278532) (lf 126458065109076) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254455082844172) (lf 9150566945342316298294) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2056419) (lf 1130534359494672422) (lf 2056419) (lf 2056419))) (node (node (lf 352267) (lf 123151745089547) (lf 13959217184) (lf 352267)) (node (lf 12819226791) (lf 918820092602056732) (lf 12819226791) (lf 12819226791)) (node (lf 16510599378) (lf 9150539933640156676168) (lf 16510599378) (lf 16510599378)) (node (lf 3195139) (lf 134705745363048) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 105562445217856) (lf 13960151110) (lf 1812127763)) (node (lf 1414164371814563866) (lf 1117009263874179112) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 1103489669972656136) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 7231871349203642138632) (lf 3195179) (lf 3195179))) (node (node (lf 1279039888305635348) (lf 819240) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97926681079912863791333380) (lf 864793387331960884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164705535279146) (lf 138002669158422) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3277145) (lf 101164465258508) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 12885426187) (lf 738672808166719510) (lf 1597587)) (node (lf 1035927981061849222) (lf 774704900767809564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 9150449853951027707962) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 134703329247300) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 981879282806915083) (lf 90165859401764) (lf 112711552835717)) (node (lf 3959873587) (lf 837764092583575592) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 9150639015030982262860) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227913) (lf 828739306377019400) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 1117004867103031372) (lf 8781695118660283990078) (lf 46732801122309)) (node (lf 12684992669) (lf 1053936877918650412) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798886) (lf 1130484879725854732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 1044936277747367944) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 136350985551916) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1053952271081603124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893005) (lf 1130525562596212762) (lf 893005) (lf 893005)) (node (lf 3375461) (lf 76971719868428) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 747682203089240090) (lf 11074084997)) (node (lf 58827831861283) (lf 918820090991247388) (lf 58827831861283) (lf 58827831861283)) (node (lf 1008921229322191048) (lf 1116994970223149114) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 138002669486142) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 647199) (lf 126453166161972) (lf 101166210400294) (lf 647199)) (node (lf 11437512780695877238806) (lf 128649974415400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338139) (lf 1053965465221365856) (lf 6510338139) (lf 6510338139)) (node (lf 3195157) (lf 6051207670890045292552) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 128649974808587) (lf 999910174259609674) (lf 10256632915856606773254)) (node (lf 864796144299262110) (lf 8633941012189639344172) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755045) (lf 1130525561656688652) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309887) (lf 8781695088973470040072) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732817) (lf 119858981978166) (lf 35736342732817) (lf 35736342732817)) (node (lf 128106595131529) (lf 1117015860944044084) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 138004682096672) (lf 7449960527) (lf 7449960527)) (node (lf 3375473) (lf 693635711173345300) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 94560953106439) (lf 909811793030365210) (lf 1122313)) (node (lf 129754989961380) (lf 7822257242551085383708) (lf 129754989961380) (lf 129754989961380)) (node (lf 14698569875) (lf 8634031095177303195712) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 138002265882694) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 981886982408585274) (lf 114360350081062) (lf 1695919)) (node (lf 9076626847213796245654) (lf 105559827677224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 1103463281693196296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473693) (lf 882780298318970888) (lf 3473693) (lf 3473693))) (node (node (lf 102815008792731) (lf 119857237147676) (lf 102815008792731) (lf 102815008792731)) (node (lf 5570617411) (lf 1008900881242652716) (lf 5570617411) (lf 5570617411)) (node (lf 136904835915977) (lf 1103509461987557396) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162443) (lf 8781316788803793485836) (lf 3162443) (lf 3162443))) (node (node (lf 11208532131) (lf 119859653066816) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 8043645207327418089526) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 1130534359360454692) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 738671708655091732) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 327687) (lf 114359142121492) (lf 1138821)) (node (lf 1368103) (lf 14630551642) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1035927976699265078) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 138001863180330) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 128652189450280) (lf 127557308317728) (lf 1663115)) (node (lf 4362461225) (lf 954848889621086236) (lf 4362461225) (lf 4362461225)) (node (lf 16510599318) (lf 1117002666804543560) (lf 16510599318) (lf 16510599318)) (node (lf 3260675) (lf 134706147213400) (lf 3260675) (lf 3260675))) (node (node (lf 14161191059) (lf 1116998269764829248) (lf 130854232637510) (lf 14161191059)) (node (lf 103916399648923) (lf 1053965465221333032) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 1103492968507588616) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391789) (lf 747672310840082440) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 11543150636) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747322053) (lf 102261292744756) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407411962059) (lf 137999044313114) (lf 131407411962059) (lf 131407411962059)) (node (lf 3440987) (lf 114358604791820) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 14228185172) (lf 747680007421476886) (lf 872488965)) (node (lf 22542605918217) (lf 1008892084880736284) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 9150503897146556252218) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 16443375800) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 1035922481624170540) (lf 936856485638996004) (lf 7527046280383705464964)) (node (lf 12282388627) (lf 981879282806915112) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 1008922871475208276) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 7453115184498247565320) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 1044942872669372484) (lf 117108525670533)) (node (lf 4362592315) (lf 8264961094718503436332) (lf 4362592315) (lf 4362592315)) (node (lf 135805726957799) (lf 1130493675819008012) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408183) (lf 7453367386077380771848) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 13422362676) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1117004865827602484) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 137999849668640) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 855760899712466956) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 819740897712504843) (lf 84667093221402) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 1035913683047710748) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1008921229322158224) (lf 8486403099391829803072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933496) (lf 1130531062570352702) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187975) (lf 136347495333899) (lf 999900283486847014) (lf 1187975)) (node (lf 105015777091751) (lf 864793387331960872) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 1117021358502264932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 7453160220494521352200) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 1117019160485757030) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592289) (lf 9150485875051465343020) (lf 4362592289) (lf 4362592289)) (node (lf 7047274537) (lf 1130488178797658132) (lf 7047274537) (lf 7047274537)) (node (lf 3440961) (lf 6051198665889813790732) (lf 3440961) (lf 3440961))) (node (node (lf 10625756950164884652048) (lf 136351656640566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127556839309448) (lf 1117021358502264884) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407344877742) (lf 137999715483684) (lf 131407344877742) (lf 131407344877742)) (node (lf 3482023) (lf 747678904554356756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 3489988619) (lf 90165859352608) (lf 9740205138888510980100)) (node (lf 1062952877763625100) (lf 8633913981795782049820) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308436063486623812) (lf 8634058116775067467840) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986864191) (lf 16845045830) (lf 7986864191) (lf 7986864191))) (node (node (lf 2214731789) (lf 102263910334522) (lf 8781695105466144456742) (lf 2214731789)) (node (lf 136352328261814) (lf 954873077803057192) (lf 136352328261814) (lf 136352328261814)) (node (lf 17181712606) (lf 1130488177992351752) (lf 17181712606) (lf 17181712606)) (node (lf 3211553) (lf 738665108498317320) (lf 3211553) (lf 3211553))) (node (node (lf 120409073885339) (lf 128653330300956) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161584323) (lf 1116987273641754668) (lf 14161584323) (lf 14161584323)) (node (lf 136355080093896) (lf 137998775877654) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 675616915825278988) (lf 3375437) (lf 3375437))) (node (node (lf 15235080355) (lf 136352327729216) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 8633941017687197483062) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 138001058676774) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 747678907909849108) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 101165002588180) (lf 286725)) (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 9150503894947532996662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007267) (lf 1130514568285077542) (lf 2007267) (lf 2007267))) (node (node (lf 900799099506311300) (lf 105557411561483) (lf 5905924128) (lf 900799099506311300)) (node (lf 909359) (lf 8043645193033766928412) (lf 909359) (lf 909359)) (node (lf 117112149942421) (lf 9150593972437638709312) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640521278) (lf 138002669584458) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 9731940489) (lf 900825487650652224) (lf 107758045659178) (lf 9731940489)) (node (lf 1531963) (lf 1117002666804314152) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 1103473177297993736) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 7453223270889304653832) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 12482723880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 918834384642424884) (lf 1613893) (lf 1613893)) (node (lf 59930564976683) (lf 1130507970141470742) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391829) (lf 7010456379322219577356) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 693636808805924886) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 136354475212896) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062963875027697860) (lf 7527136375461634375738) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958565) (lf 16845045802) (lf 958565) (lf 958565))) (node (node (lf 81000833945388945089052676) (lf 819749693805658123) (lf 747687702794911780) (lf 81000833945388945089052676)) (node (lf 335889) (lf 8486511165991677591580) (lf 335889) (lf 335889)) (node (lf 66526963769417) (lf 9150539935839179931724) (lf 66526963769417) (lf 66526963769417)) (node (lf 3416479) (lf 5460866824533992112136) (lf 3416479) (lf 3416479))) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 130854232637528) (lf 14161240211)) (node (lf 1126003273486450842) (lf 1117021358502264872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304034852) (lf 1130525561388253192) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211569) (lf 74772696612872) (lf 3211569) (lf 3211569))) (node (node (lf 103364630364308) (lf 112161729380396) (lf 103364630364308) (lf 103364630364308)) (node (lf 7822338331541218279556) (lf 981890277923356724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1126030764498763978) (lf 1130507970409906202) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3211615) (lf 8560027917512914272268) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483134469) (lf 1106020) (lf 114359276191766) (lf 2483134469)) (node (lf 2751766537) (lf 6862963500321660567580) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 8486484160886587736122) (lf 16040714443) (lf 16040714443)) (node (lf 16577781943) (lf 134706147819630) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 105557411659787) (lf 999889283538681892) (lf 385041)) (node (lf 1387172460461703188) (lf 1116987273641295912) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 9150639019429028773972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 6124985639985762959368) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 1053962166686400523) (lf 1044942872669519940) (lf 954848892909928580)) (node (lf 106115691405487) (lf 7379535393577343860780) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108016365787996386) (lf 1130507969470382092) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3440955) (lf 114358336667656) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 819252) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1117009263874179124) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 16442245152) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 999876089399148556) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 981870486713761803) (lf 747682206444732442) (lf 73735)) (node (lf 7315234859) (lf 8264961085922410414108) (lf 7315234859) (lf 7315234859)) (node (lf 14698586323) (lf 8486421113790339317824) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 138002669535300) (lf 2105595) (lf 2105595))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 882796792335859750) (lf 1433739)) (node (lf 105015642841239) (lf 1035930175722176552) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321375) (lf 137999716098084) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 6051225685288554807304) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 10469408796) (lf 50031738724379) (lf 50031738724379)) (node (lf 140750441922748) (lf 954857685714108460) (lf 140750441922748) (lf 140750441922748)) (node (lf 66527500738633) (lf 134700106858516) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 7231790286609372577804) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 119859250413626) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 8264979114614571089974) (lf 58829979639883) (lf 58829979639883)) (node (lf 909417) (lf 134701180829732) (lf 909417) (lf 909417)) (node (lf 3375481) (lf 81369766297620) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 3506559) (lf 936856484565254164) (lf 286731)) (node (lf 88255274378863047984037892) (lf 119860995244116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551661581) (lf 8634031089679745056822) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023651) (lf 137999850078246) (lf 2023651) (lf 2023651))) (node (node (lf 1138699) (lf 112155286634507) (lf 104459510726688) (lf 1138699)) (node (lf 4228243495) (lf 8633941003393546321948) (lf 4228243495) (lf 4228243495)) (node (lf 134154714382484) (lf 9150639008433912496192) (lf 134154714382484) (lf 134154714382484)) (node (lf 17248821441) (lf 1130534361910591562) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 1008911876090232843) (lf 1044939579503476798) (lf 1204243)) (node (lf 32439015923739) (lf 981901273039798312) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913024035) (lf 138001058430984) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 747672307753074696) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 14227767336) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 100062269456436) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 909809595953266710) (lf 58830516477995) (lf 58830516477995)) (node (lf 3539285) (lf 738667307118886924) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 12214919222) (lf 6125057705276382412822) (lf 1335435)) (node (lf 127005875364007) (lf 128658296356966) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062963875027648652) (lf 864793389747929146) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007253) (lf 138004682096682) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 101166075953188) (lf 112711552868493)) (node (lf 3691421747) (lf 1053928081826021404) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956297288) (lf 1035940071327170636) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3383707) (lf 6051162634893771505672) (lf 3383707) (lf 3383707))) (node (node (lf 46731190509587) (lf 1035940073810214988) (lf 104459510792254) (lf 46731190509587)) (node (lf 12685107357) (lf 981879282806980652) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 1130534357481406472) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 909828288926007304) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 11543543852) (lf 1302559) (lf 1302559)) (node (lf 954875284611965060) (lf 1053947873035026484) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315742797) (lf 138002669191194) (lf 7315742797) (lf 7315742797)) (node (lf 3490145) (lf 101164465340428) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630814725) (lf 15704580202) (lf 1044949472826425366) (lf 4630814725)) (node (lf 58827831877675) (lf 774704904525938716) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556937) (lf 9150593969139103825978) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583272) (lf 138001460543550) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385035) (lf 119852807651339) (lf 909818389160345638) (lf 385035)) (node (lf 34638307581975) (lf 119852807651368) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331803290) (lf 8634112174264247173210) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293455) (lf 666607517547266056) (lf 3293455) (lf 3293455))) (node (node (lf 1252017190627065862) (lf 1053965465221333003) (lf 127557308317766) (lf 1252017190627065862)) (node (lf 7084410014100092207262) (lf 7822284272944942678060) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1108016365720846502) (lf 1130514566540247052) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162431) (lf 1044949471886901256) (lf 3162431) (lf 3162431))) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 123152013983796) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927759) (lf 16846028832) (lf 7449927759) (lf 7449927759)) (node (lf 3506539) (lf 6125012668180596998164) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122439) (lf 1053928081825431563) (lf 855768597501820954) (lf 1122439)) (node (lf 103915460010125) (lf 7084387479601361141788) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 8265096213702441074752) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 1103509465208782916) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 864793387331960843) (lf 999890383050162214) (lf 1695879)) (node (lf 135801968320663) (lf 954868679756480552) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 138003608412254) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 738665108095631368) (lf 3375389) (lf 3375389))) (node (node (lf 85232590831888008332066826) (lf 109961632350236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 981879283478380588) (lf 4765294659) (lf 4765294659)) (node (lf 8121032745) (lf 909808496441638932) (lf 8121032745) (lf 8121032745)) (node (lf 3260743) (lf 666609716570521612) (lf 3260743) (lf 3260743))) (node (node (lf 6644097059) (lf 136351925076026) (lf 6644097059) (lf 6644097059)) (node (lf 99740291233317385855918090) (lf 9150422830154240180278) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958563) (lf 134701180977188) (lf 958563) (lf 958563)) (node (lf 3506553) (lf 738671707447132180) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 10470088732) (lf 999880487445512212) (lf 548899)) (node (lf 11074289796) (lf 128657088397396) (lf 11074289796) (lf 11074289796)) (node (lf 114912724082885) (lf 1008906378800791606) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056403) (lf 16845832234) (lf 2056403) (lf 2056403))) (node (node (lf 614411) (lf 6711214091) (lf 5906153504) (lf 614411)) (node (lf 16040452263) (lf 8486421093999130017820) (lf 16040452263) (lf 16040452263)) (node (lf 14899888278) (lf 9150566955237920948296) (lf 14899888278) (lf 14899888278)) (node (lf 3219847) (lf 134706148016238) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 12348751942) (lf 10134659219)) (node (lf 1414162721943142426) (lf 1053962166686400552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772442819) (lf 1130511267736879112) (lf 15772442819) (lf 15772442819)) (node (lf 3244331) (lf 747672309632122888) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635340) (lf 15435874344) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 112713432342723) (lf 918836583665713204) (lf 112713432342723) (lf 112713432342723)) (node (lf 13355929156955920744490) (lf 1130525562327777302) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3342681) (lf 855760899175350284) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 747680004334469142) (lf 1597603)) (node (lf 1035927981531652230) (lf 85765396955164) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 8265042167208377647162) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 16443179078) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552966797) (lf 1008900880973791243) (lf 1044925280483098660) (lf 112711552966797)) (node (lf 3959840803) (lf 864785690750451752) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 981901273710936148) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260681) (lf 7010393326728413020168) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931262867980292) (lf 1008922873824018516) (lf 909834881834991684) (lf 10182836931262867980292)) (node (lf 1564735) (lf 1116987273641361452) (lf 1564735) (lf 1564735)) (node (lf 108203214755541699262988326) (lf 1130488178260787212) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506485) (lf 7453340364479616499720) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 12214255668) (lf 6375612447) (lf 6375612447)) (node (lf 12027736542807803314182) (lf 1117002666804314164) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 892973) (lf 1130531060154433562) (lf 892973) (lf 892973)) (node (lf 3391845) (lf 999876089398771724) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 84665214173210) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 954848888547082268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8265082710607389065360) (lf 8634112156672061128762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058410315284712) (lf 138001460691006) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 647215) (lf 128649974415367) (lf 909828290939273254) (lf 647215)) (node (lf 105015777091763) (lf 136347495333928) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510338127) (lf 1117015860944076896) (lf 6510338127) (lf 6510338127)) (node (lf 3227925) (lf 6124994647185017716744) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 136347495727115) (lf 8781695125257353756746) (lf 100615985488019)) (node (lf 864796144030826654) (lf 9150449846254446313516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273498665) (lf 1103509461450686476) (lf 57731273498665) (lf 57731273498665)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 12214632502) (lf 53330676293661) (lf 53330676293661)) (node (lf 128107132035209) (lf 128649974808628) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927759) (lf 1103473179177041956) (lf 7449927759) (lf 7449927759)) (node (lf 3408241) (lf 936833394820726804) (lf 3408241) (lf 3408241)))) (node (node (node (lf 40134925950981) (lf 94567060045864) (lf 1071941381092212762) (lf 40134925950981)) (node (lf 129753983254668) (lf 8043618171436002656284) (lf 129753983254668) (lf 129753983254668)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 16443375686) (lf 1941693) (lf 1941693))) (node (node (lf 7600842271574581133446) (lf 981886979388424203) (lf 1044949473900167206) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 1053947873035026472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556769312) (lf 1130484879457419272) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490077) (lf 114358336356360) (lf 3490077) (lf 3490077))) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 5570650179) (lf 8634085127377715462188) (lf 5570650179) (lf 5570650179)) (node (lf 136355080093896) (lf 1130531059751780372) (lf 136355080093896) (lf 136355080093896)) (node (lf 3195211) (lf 6051207673089068548108) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 123158187999296) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 8265006136212335362102) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 137999849701414) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 8781388850795878055956) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 1105960) (lf 999913476418420756) (lf 1204357)) (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 1053942375477182518) (lf 130306155323589) (lf 130306155323589)) (node (lf 1728691) (lf 16442245162) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 136348502523944) (lf 122052099637280) (lf 1155085)) (node (lf 4362444841) (lf 8486457122796149047324) (lf 4362444841) (lf 4362444841)) (node (lf 135254830104726) (lf 8634112164368642523208) (lf 135254830104726) (lf 135254830104726)) (node (lf 3285391) (lf 138004682096728) (lf 3285391) (lf 3285391))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 111063023157322) (lf 10403111059)) (node (lf 105015911276699) (lf 126450683117608) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 1130514566271811592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457325) (lf 8781397851398063046664) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 100067101294636) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713432342661) (lf 1116994970222805044) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444023324234498250) (lf 1130493676758532122) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3473755) (lf 76971719786508) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 14228217940) (lf 101165136658454) (lf 1409359877)) (node (lf 57727112241189) (lf 85768618180636) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448523) (lf 8265096210403906191418) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 16846028984) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980976582794) (lf 1053936877918584839) (lf 882795692824231972) (lf 7527046286980976582794)) (node (lf 12550824099) (lf 1008900880973791272) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 8486511196778003169364) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 630578720528236552) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 1117009263874179083) (lf 1071964470836248644) (lf 85771907383428)) (node (lf 4362592311) (lf 819749696892747820) (lf 4362592311) (lf 4362592311)) (node (lf 131407277777063) (lf 1130494775330652172) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 936856483759947784) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 13690830900) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 981901273039798324) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726093) (lf 16844668960) (lf 15906726093) (lf 15906726093)) (node (lf 3539301) (lf 882782497476739084) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074183301) (lf 837755296490422283) (lf 114359544315930) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 1116978477548339228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229187940496) (lf 8633977051981774651456) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056427) (lf 1130534361105285182) (lf 2056427) (lf 2056427))) (node (node (lf 1302673) (lf 837769590141796363) (lf 1044936279760633894) (lf 1302673)) (node (lf 105015777091735) (lf 954865381221548072) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 9150639029324633423974) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 936831194992132104) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 1117019160754192486) (lf 1269787) (lf 1269787)) (node (lf 175926223028256) (lf 8633995055385167888428) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500754985) (lf 137998641659924) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 6124985642184786214924) (lf 3506497) (lf 3506497))) (node (node (lf 87046201075363972919820304) (lf 105565599039546) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127557309112456) (lf 7084387493895012302902) (lf 127557309112456) (lf 127557309112456)) (node (lf 131407344681134) (lf 134702523777060) (lf 131407344681134) (lf 131407344681134)) (node (lf 3359091) (lf 101165002129428) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605864921497911300) (lf 9328558120) (lf 101166210138144) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623764) (lf 9150566950839874437184) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986733119) (lf 138003608223814) (lf 7986733119) (lf 7986733119))) (node (node (lf 139277) (lf 1035930178205564986) (lf 111063023042602) (lf 139277)) (node (lf 136352328261814) (lf 981894675969933352) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668560) (lf 134699301470216) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244321) (lf 828752500516749320) (lf 3244321) (lf 3244321))) (node (node (lf 120409073868947) (lf 136349911810076) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 9150638997438796218412) (lf 15235326147) (lf 15235326147)) (node (lf 16644907208) (lf 1130493676490096662) (lf 16644907208) (lf 16644907208)) (node (lf 3391821) (lf 6051225687487578062860) (lf 3391821) (lf 3391821))) (node (node (lf 1017911383462019235) (lf 116561655005256) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8043708269824413548682) (lf 9150449851752004452406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 1130507971215212582) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 101165002211348) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 1044936278552674324) (lf 548869)) (node (lf 55528894308389) (lf 13691027532) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 8043735279319965663286) (lf 1679437) (lf 1679437)) (node (lf 2007251) (lf 134704134406182) (lf 2007251) (lf 2007251))) (node (node (lf 900799099506311300) (lf 105562444922920) (lf 12348604448) (lf 900799099506311300)) (node (lf 3154468903) (lf 8265006121918684200988) (lf 3154468903) (lf 3154468903)) (node (lf 134154714497220) (lf 1035933474257403968) (lf 134154714497220) (lf 134154714497220)) (node (lf 210014103650366) (lf 138002265997386) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14026940557) (lf 918839882200645643) (lf 104465953243198) (lf 14026940557)) (node (lf 34638576115755) (lf 954875276826345512) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778806339) (lf 1130494775062216712) (lf 6778806339) (lf 6778806339)) (node (lf 3211559) (lf 936838891573641224) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 12885426216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 954863182198259764) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076801099) (lf 1130511268676403222) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424597) (lf 693631313126834188) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335431) (lf 11543863340) (lf 693636810684973078) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 15435874404) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936861435992506508) (lf 7822284280641524072506) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958549) (lf 138003608223786) (lf 958549) (lf 958549))) (node (node (lf 81000834017446539126980612) (lf 837764092583575563) (lf 7453232293481722200100) (lf 81000834017446539126980612)) (node (lf 532497) (lf 8634085118581622439964) (lf 532497) (lf 532497)) (node (lf 12691900407449987481672) (lf 9150566957436944203852) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3449251) (lf 5534653800828964536328) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 981896874993221643) (lf 1071984267011932264) (lf 7748434236364146507923)) (node (lf 1126004372998078618) (lf 819749693805723692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 1103509461182251016) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1044909887320309768) (lf 3244337) (lf 3244337))) (node (node (lf 103364630364300) (lf 116559775957036) (lf 103364630364300) (lf 103364630364300)) (node (lf 918844288368394372) (lf 1008911876090232884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941613) (lf 1130511268944838682) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 747674506776330252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 1138788) (lf 82469278236694) (lf 4630618117)) (node (lf 7046766629) (lf 7084324429206577840156) (lf 7046766629) (lf 7046766629)) (node (lf 16040845519) (lf 8634058113476532584506) (lf 16040845519) (lf 16040845519)) (node (lf 2023607) (lf 138004682702958) (lf 2023607) (lf 2023607))) (node (node (lf 647185) (lf 105562444922932) (lf 1071946878650351652) (lf 647185)) (node (lf 11363716796102272647188) (lf 102258474123304) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 1008926170010091610) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 828743704423596040) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747780) (lf 1117012562409111563) (lf 1044946171204288582) (lf 116558702747780)) (node (lf 106115691405471) (lf 8043618180232095678508) (lf 106115691405471) (lf 106115691405471)) (node (lf 1071984270166999206) (lf 1130511268005314572) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3473723) (lf 74772696842248) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 15435874356) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 119853479051316) (lf 57729259986953) (lf 57729259986953)) (node (lf 909419) (lf 16844898336) (lf 909419) (lf 909419)) (node (lf 3391851) (lf 6051207677487115059220) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 1008892084880637959) (lf 882790193923702810) (lf 188423)) (node (lf 24741897609229) (lf 819740900799725596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 8633995066380284166208) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 134703328460868) (lf 2056429) (lf 2056429))) (node (node (lf 1695883) (lf 1116992772206690358) (lf 909818389160575014) (lf 1695883)) (node (lf 100617327796375) (lf 1053944574500093992) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070927) (lf 16845283370) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 6125012661583527231496) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 100066027552796) (lf 50031738740763) (lf 50031738740763)) (node (lf 140750441922744) (lf 8634031084182186917932) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500738601) (lf 137998641741844) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162439) (lf 666609715362562060) (lf 3162439) (lf 3162439))) (node (node (lf 6644080675) (lf 12483067962) (lf 6644080675) (lf 6644080675)) (node (lf 58829979607107) (lf 837769592960401462) (lf 58829979607107) (lf 58829979607107)) (node (lf 893033) (lf 1130514568150859812) (lf 893033) (lf 893033)) (node (lf 3408249) (lf 6125057704176870785044) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 882786896731209748) (lf 548875)) (node (lf 94569074278532) (lf 123159530176596) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254455082893380) (lf 9150539923744552026166) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635))) (node (node (lf 106507) (lf 116553870016523) (lf 107756837699616) (lf 106507)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 14967005335) (lf 9150503904843137646664) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 16443375704) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 105562176782400) (lf 107764488273988) (lf 1543675923)) (node (lf 1414164371814629418) (lf 1008922871206674472) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772475619) (lf 1103486371437723656) (lf 15772475619) (lf 15772475619)) (node (lf 3326247) (lf 828753600028393480) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 14630469672) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042021381) (lf 1053942375476805684) (lf 55531042021381) (lf 55531042021381)) (node (lf 13355938164705535475786) (lf 1130514567211335702) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3178841) (lf 747674506507845644) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597579) (lf 12214951990) (lf 738672805079711766) (lf 1597579)) (node (lf 819750800901554310) (lf 136354877866086) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 8486367067296275890234) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 104465953628222) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 954857684640038923) (lf 882795691481841700) (lf 95118293049477)) (node (lf 3959857203) (lf 1116978477548732444) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1053954470105088076) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 6124949611188743929864) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 1053954470104891403) (lf 114361960693822) (lf 46732801122323)) (node (lf 12953559213) (lf 1008900880973856812) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 666609718516678668) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391797) (lf 114361558433800) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 1116998268757737524) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315742765) (lf 84670247796762) (lf 7315742765) (lf 7315742765)) (node (lf 3514795) (lf 909804095509184524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 15704342539) (lf 999881586957287446) (lf 9463472261)) (node (lf 32438747488291) (lf 8633850931400998748188) (lf 32438747488291) (lf 32438747488291)) (node (lf 123709085556881) (lf 1035930175722520634) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583256) (lf 1130514569895690302) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 253959) (lf 6711312395) (lf 855785095410728998) (lf 253959)) (node (lf 11437512784544503578662) (lf 123151745187880) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020317460381850) (lf 9150639022727563657306) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326223) (lf 5682272789415183171592) (lf 3326223) (lf 3326223))) (node (node (lf 1252030384766599174) (lf 1117015861950873696) (lf 127550328864838) (lf 1252030384766599174)) (node (lf 864796144299327662) (lf 8043645201829859950636) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1908841) (lf 134704134193164) (lf 1908841) (lf 1908841)) (node (lf 3244351) (lf 1071971069651173384) (lf 3244351) (lf 3244351))) (node (node (lf 35736342749213) (lf 105565330604086) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107132035269) (lf 1035951066443415604) (lf 128107132035269) (lf 128107132035269)) (node (lf 909391) (lf 138003608223776) (lf 909391) (lf 909391)) (node (lf 3539307) (lf 828747003763834900) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 1116978477548142603) (lf 882790194058133530) (lf 1237127)) (node (lf 130303739076749) (lf 7379535384781250838556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 954868680830386240) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 1103512763743715396) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 864793392365174842) (lf 8560199068592405823526) (lf 1433759)) (node (lf 9076653869361651925158) (lf 981890277923356712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 1103458883646619656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 747672307484590088) (lf 3391773) (lf 3391773))) (node (node (lf 85232590957989897477251082) (lf 112160655638556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 8634058105779951190060) (lf 5033730115) (lf 5033730115)) (node (lf 7047028777) (lf 1130514567077117972) (lf 7047028777) (lf 7047028777)) (node (lf 3293511) (lf 8191020978444014092300) (lf 3293511) (lf 3293511))) (node (node (lf 3422904355) (lf 109964048269376) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 7527136373262611120182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958547) (lf 1130525563267301412) (lf 958547) (lf 958547)) (node (lf 3539321) (lf 7453223277486374420500) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 936859783100186644) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 136353669906516) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 8634085132875273601078) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056371) (lf 138001460477994) (lf 2056371) (lf 2056371))) (node (node (lf 1155211) (lf 9328951336) (lf 111056580591648) (lf 1155211)) (node (lf 16040583343) (lf 9150503880653881835548) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 1008916274405441608) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 138004682899566) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 1035933476740448320) (lf 122058139484230) (lf 10403094675)) (node (lf 11584834533905444192282) (lf 1117012562409111592) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772442787) (lf 134699301781512) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 7453232278088559411208) (lf 3309867) (lf 3309867))) (node (node (lf 1279038238836817932) (lf 15704342568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853827) (lf 954865381221548084) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407546245347) (lf 1103509462121775126) (lf 131407546245347) (lf 131407546245347)) (node (lf 3359067) (lf 882782497342226444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 13691314252) (lf 828753600967917590) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 864776894657396764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 8265060181606887161914) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 16845832262) (lf 974951) (lf 974951))) (node (node (lf 6346382602072256233604) (lf 94564711235595) (lf 101166076330020) (lf 6346382602072256233604)) (node (lf 12550856883) (lf 900814488306286632) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 8634058127770183745620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 7231754255613330292744) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046450943836164) (lf 116554944118795) (lf 114362363199556) (lf 10182981046450943836164)) (node (lf 35738356244535) (lf 7379517379178834346028) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777123) (lf 137998104789004) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522869) (lf 8781505937789120135176) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 12482723892) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 1008918473160097844) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315693645) (lf 1130534358689366042) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 1044912086343565324) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 774704900767711243) (lf 101165404782618) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 981870486713958428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 8043681241621995257920) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360888) (lf 1130525565012131902) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81605370723245044590002182) (lf 128649974415371) (lf 114361558679590) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 837769590141796392) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087631) (lf 9150639026026098540640) (lf 6376087631) (lf 6376087631)) (node (lf 3162391) (lf 675614713715015688) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 136348770959460) (lf 122059750096984) (lf 12282159251)) (node (lf 860289795624386718) (lf 8043681230626878980140) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8121032807) (lf 1130534357749841932) (lf 8121032807) (lf 8121032807)) (node (lf 3375425) (lf 5682263784414951669772) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293649) (lf 126456051843126) (lf 53330676293649) (lf 53330676293649)) (node (lf 127557309112516) (lf 136347495727156) (lf 127557309112516) (lf 127557309112516)) (node (lf 131407411994799) (lf 1130494776941264932) (lf 131407411994799) (lf 131407411994799)) (node (lf 3441009) (lf 693635712381304852) (lf 3441009) (lf 3441009)))) (node (node (node (lf 40134926016521) (lf 94560953106443) (lf 747687700647411744) (lf 40134926016521)) (node (lf 129754989961356) (lf 8264979100320919928860) (lf 129754989961356) (lf 129754989961356)) (node (lf 48933972369429) (lf 981890278594658368) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058959936815292) (lf 16846028870) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1187857) (lf 981886982677020730) (lf 999890383050309670) (lf 1187857)) (node (lf 136902151184567) (lf 1116998268757737512) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345490641) (lf 1103464381204840456) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522845) (lf 74772696530952) (lf 3522845) (lf 3522845))) (node (node (lf 102814874558611) (lf 10469802012) (lf 102814874558611) (lf 102814874558611)) (node (lf 6644392003) (lf 9150593961442522431532) (lf 6644392003) (lf 6644392003)) (node (lf 16644907238) (lf 1130534358286712852) (lf 16644907238) (lf 16644907238)) (node (lf 3260747) (lf 6124994649384040972300) (lf 3260747) (lf 3260747))) (node (node (lf 15235063971) (lf 12885721152) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 864791190724673590) (lf 129207314784459) (lf 129207314784459)) (node (lf 974899) (lf 101166210785318) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 828753600833699860) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 327691) (lf 1044949472692207636) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 128657491050586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724033677) (lf 1116992771199893558) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 16844898346) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217707533) (lf 136347495235595) (lf 130849266401312) (lf 42334217707533)) (node (lf 368681) (lf 8265123215508996046876) (lf 368681) (lf 368681)) (node (lf 53332287332425) (lf 9150620998433449492552) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 1103509466953613406) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 954873081225707592) (lf 13960151128) (lf 12013723795)) (node (lf 1126004373065261234) (lf 136347495727144) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 107598678076773038304280612) (lf 134704134160392) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506477) (lf 855758700152176648) (lf 3506477) (lf 3506477))) (node (node (lf 103914386186381) (lf 102266124582956) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111478853765) (lf 900825483422728244) (lf 117111478853765) (lf 117111478853765)) (node (lf 1126030764565946594) (lf 1130494776270176282) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3490139) (lf 738667307521572876) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 14630838362) (lf 855766397270605846) (lf 2483101701)) (node (lf 2751782921) (lf 1053928081825529884) (lf 2751782921) (lf 2751782921)) (node (lf 14966989007) (lf 954865382295502906) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 138003608961118) (lf 2040055) (lf 2040055))) (node (node (lf 7527046286980775231620) (lf 1053936877918584843) (lf 90165859631140) (lf 7527046286980775231620)) (node (lf 12550824083) (lf 94564711235624) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 9150593983432754987092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 5682263782215928414216) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 1117009265149542484) (lf 909834882774548548) (lf 954848892909928580)) (node (lf 4228341815) (lf 8633895976193365557292) (lf 4228341815) (lf 4228341815)) (node (lf 135805324288167) (lf 134699569987596) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522871) (lf 882780299661443080) (lf 3522871) (lf 3522871))) (node (node (lf 6375596055) (lf 14227767348) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1008922871206674484) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726061) (lf 16845832224) (lf 15906726061) (lf 15906726061)) (node (lf 3359079) (lf 882782498684698636) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221666949) (lf 864776894657298443) (lf 84668301180954) (lf 13221666949)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9150485886046581620800) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 134703328313412) (lf 2056411) (lf 2056411))) (node (node (lf 1433745) (lf 1008906378532012043) (lf 1071957877524906022) (lf 1433745)) (node (lf 101717107859607) (lf 981886979388424232) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 137997837049864) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 675614716802023432) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 1117021358502264843) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691421881) (lf 9150503889449974857772) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121032805) (lf 1103472078591655956) (lf 8121032805) (lf 8121032805)) (node (lf 3522881) (lf 666609713483513868) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516225552) (lf 109963645616186) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 7527109351664846848054) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 138001058660388) (lf 131407076245678) (lf 131407076245678)) (node (lf 3391859) (lf 855765297221861396) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205152082650513412) (lf 102258474024971) (lf 91264163037216) (lf 9740205152082650513412)) (node (lf 385067) (lf 7379562406379015110684) (lf 385067) (lf 385067)) (node (lf 102762974708232082422267924) (lf 1008911876358930496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449862207) (lf 134705744511046) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214731785) (lf 1053944574500093963) (lf 13960151082) (lf 2214731785)) (node (lf 16644513974) (lf 109957874253864) (lf 16644513974) (lf 16644513974)) (node (lf 17181712592) (lf 137997836353544) (lf 17181712592) (lf 17181712592)) (node (lf 3277089) (lf 7010501413119470108680) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 11543085096) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 837769590141796404) (lf 14161633475) (lf 14161633475)) (node (lf 1925227) (lf 1130494776001740822) (lf 1925227) (lf 1925227)) (node (lf 3457357) (lf 6125012663782550487052) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 8633977046484216512566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13651122103079349665842) (lf 1103489671985922086) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3506557) (lf 81369766379540) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p32660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a641a787090596087a8ffd243247a008c12f866100b238b4049827f23fe03a40d681cd03923a846cc8dd323ea019c08180d70d921a64384924b1c26487c8fd920106b20b2c1a7521f847e487a8ffd24b1ba6490c011924f1a5a04047168e1303d201a49229223031248746db8059247a025c05c827f0126097c33091ff069e0d6415487231d2e1a4420f84190d1e1c447388e8d04aa01041b78161002d485690a8704a49f490c02c923d231949169218059247a492c709823f248949360db814aa447488c6e9524ba486492602c922f83e60852911d22f01d6488c9248d2ca44b1a4436b814ca44738b491782931c2607a413f80930cc247fc1a78359244947fe11f8e2d03d209fc165922323fd49269218059247a020a923c7f10e0948be9218e2d00b248f433486650cc20d4c1b4922f248b46346965243a47e008a920c7f30dc948fe334866704ed48f601186690cce09dc0838e96a477106474b52398fe21d9a3bbc6e50d3b1fcc363400982da1b9437486950d3a1b1c3bb80d700120fa2011c0231c8d48de37c81daa3df19a4332866123dd488606b91f90df14876330865f240b02640c151f7a3ee063404b8d5684a30da41a740239c5a0944011802500da036c07480eb23ca34b46db8dd323ee48ba128ce2d04a209846f982631aae016404b827f2442198432f8dd3240a48b4696922f031202dc06e91f303060b2c16e82db1b6e3664709811303d24872917c0650206481413f8093245e07340e481c51d4236646db91f5246b044c919c0d70d9248c634c86db029948be13f80930cc20d5c1a982db06b2384c0f49224a45b0164915c105010548a60e291e4a443094471680930cc2037c072827d0526384c0f4826104c637cc6ab8059016e0624910834f06b2374c912921ea44f04540ad5225847e040c902806903b21be437e86910d321b1438286b301ae088404083af1d01488606f8e2d04a209846f982631aae0a4c70981e904fa03bc16582dd24423662911c069043e1c1434886af0202481490e800300f1488602c820f006247946db81b70226487490fc0831a594876034823f0296087c90dc6dd0fa21c2a90cc14b00f2485e36b92158fe21aba908c6fb240f1fcc36942519c8e1ca41288661042237cc11c8e13240e0b6c1ab520784a20a4c7098239042237ca8f0c4190801465604d919490e71a8438647298c2a182c0e681c90939094630a860b23c20944129c1cd0939094632e8ac30cc22acc716825104a626b42d5850510e621d443b865f1576481c19a8729069e0d4c16580df0526384c10f87090d321b2490880d701fa04046ab8d2d2427013c0415211a3ea0f94907c6870b1e201c906c7f90f8d1ca61ac865d1586198455988791c5a094443988770cbe2aec9038dd302063a5c8fd842f23ea0f943948ea11d1a13ac2278400a3c31984559887910ea197c55d86690cca07248fe8db702ca28cc0d2811523c20da4905c2dd02b5482638680d70d421b328f0c66123c20d3a8fec6610cbe47f2903d2051ba50846108801f043148160d686610cbe06bc0d88db71b32480e04c91fc819f0344067920183d2087a8ffd1e11b3147f608e8186a3f70aa406b872323f31fc436247298cc2197c08182a90e461ca4348869d0d8a1bfc06b91f51d4213ac27681dd031247dc0c18db6a3ef06240c5818d1aee355c02b80b6a3eb10dc74051f38cc2037406f8356a3e301c414987d983e608ba044c06d01111aa635487d8a3df037c8f6c36906a547ae8b2864aa3d301548be51e790061ab43fac7f50cc54796330865f23c702640c351698c6245a28f0c2dd1c8d0d4630a860b09310d3e1a880ef069d1cfe316839b090d1aae355873ea38f471c3a051df8c5a19628eec1f903f6187a8edc62b0ae619528ecc1650325475e3188684a3ab1f9c397c7f90e5d1cc633184f30e621fda8e9c6410c561a2c17b8658a3a31d741ae51cfa32e00da8e6c6390d09472e356875706b91ce640287388e631fe43d446a78e620d74353875aa393200c8e3c8050e59471616291998cc64664398464f8c46193a3f0c7e10bfd1e1e3f58786a387017410951c18f3e1ebc3a451bf8f061e5e40287968647198419146f18de246f63f58730a37700c40198518a3730cc433b47ab8d0217a440188050fa5117627887e90fd61eaa229c45301c211728dbc639067a0b3a8dac2691f7d46ce08a813ca36330e42af8c3aa35f3d2c7a683c31e8946b6344857ca3571c148d4c7f10e450c96330832b0649469e33083248cb718fc32d474d8fe21d328d2c32f0ced468e3e886dca343039c0768036a33f16c48cec6250a4a466e33187b723331fac3fd519783ea07dc30f5195888610128c9c63f0ca9464622380f4a31f18f432d518d80da020a3d1c7f10f4504fe08a813ea3172d541958c32a31301b41ea8086a30f10fc22d449b8936183c24a51858cca13fa8c1c4f70ced460621f845b01ba13aa8bfcd1d096a34928bdc09b06f245ea8bec06d02120f44042517b882a10f41fe5179866619da8bbc4b922eb198c3cb9173900a1fd28b8c6230c9a147c8b7c7e70f6b1fe43da516d8c2a181c2e08676a2d70f8c25f444b8896114407a51698c9a459e34191658fca458e4028802a2c304940c0515f8c4618d4327446988ce11a401b515d85660cdc187515b8b66103a325c6230c95) (ReplayFast.packedGroup 6 0x48ac94391ab019d47ce95392af23e606b48f28117003a026432f8661030601b4334922b03554ac66e581b11b1d47ce03681ad23e600749059288a3e701b494482dd23e6020a94ac2af25294abe95381ad0cbe197433092af16de2b0c5a5823f250e059c67d91e50062007410952af8b8e008a944d2891af206bc6bd52ad835a36f40d781b11b421a546c052ab84ae4aa606b869d0e25484e3f887109a77484c69d8d40a54f182c011886b0baa185424c469980d20a1406b86c90d321c242e591fc9643171c59052a58cbe1974200928d080e4a8e01d80a4a54301a490082250a5e387a94fc7e30e114a5e0898deea523171c5615287847208fc681521384d2098c6ed45d58cc201bc0e482dd069e47cc1ab835901ca03cc2ea810301fa4a2c9098d368bab1a54458806f0cd217546d08dbd02b6007408a80831ace0694684818b047e25826b7c6fd0d231f8c35945d58baa1a54037865f0cba056c00e80330106101467d8dab047e162c4cb45d58d2a01bc33486610cbe19740ad801d006604540418405034a175434886af0df24a1c67a8d6f047e162c5738b1502ca28fa943caa119fe062c0ec45d580d20a14362870501ae10e468c823f0baa47f2550c069047e4a1a435c023050a00243309297253e4a4403781c905ba0d3c1ab835901ca03cc6fa815b0d2a367c6dd81af253219a432f865d006604542028d63034a38140c5858b10d62a8406b84b50d8a383c34884eb0df213b40ee529180124a7c94b8d7f252206c46dd529f812637d294bc0f70202341c0369296a52300246bf806700464a6414280d70d921a6436d9291253b019c0a6529b8b16381294cc4391c0537be0338deea52f040407e8d07242634f2948c10d02264a4294ac2c3238e0c42949c8050e814a469148d9ea51f03c41ab528d8cbe197404d84011a96106473b528b8206040467f5289836206dc6cd4d3b84c234ea943c03d00f14a16702852f1ce54a0e3f986bca5030b2c900527f9b3e14bc6d451738bfe198c8b987dca4fb479c342527b8c46479c8eb46ad8d5a200c3425279a2c61eca93bc10700b202da93ac09300d207a48fe82570e0e49ce3f98712a4934924384527180d247f2937c1af031a035c052926d8d8a1fc435d526b812e013c05b52698cc219742e38c54a4cf19a402780510351478621e91e09afb10d421c8e728d471dc406b86a30d9d1a86382870d0d221a84357876f1af9499634c92638d92035a930c0d70d8a1b2434886990d5e1dac6becd7d00f9497e06b83b30d9249763f1876aa4b71c343d3876ea3fb07a411051e1812e197c32e91e084a319a433286610c2e182c17982509b070dc41dc4695813247f2004c00900461a546c18e14a4b3043408992291b41360e01180090d2a0a4c33486650cc2024c1b4834f06a60b2c17481ad039a07146c15257822637ba92ac0790006052a925c053231148f605182a90d7a1c963f98724a44701440414a4b813610f407a4695a47e0a4c03886610cbe197416d834f23e60d5c117835901c603c40d681cd038a007c01a81e103e610149118067149648f434a826104c634ea91ec0671bce492c91e4a4b8cd2069c32f8d411bb636846de8e211c4e09a40c684b51495488e0e480e324463602929d25301ad493e3f186da9b7f19742e38af49b070a146c18dbf1b46019c08981030296493c929c6db24931f8c3644009a49200226f7c0d70d9236e634c86db02a51cae350872a9afb001c1d948b18122024c6d04009852619a4332866100120d4c1ab82db06d11a963f886d68013002401181ad039a07240e286a501260a2c4588d7d1b3a36e46f78103087648d60339234a4a3019c01f80ff248b01e48fcc0d723f21aba458c0230526002435281e5038a07240e681ad01e219a4333827300e209844589244a49f360c71f80670876035a922c0970cbe19746c18e3d00ce1a548f08e38a4870a4c03888b185b608ba352c29300e208bc16d8e14801319a4333809704e6008c32f865d003e00c401a92290d4a491406e80f1035a073405d80b7080a101c0c48009039222c2004c0312452078400f86690cce09cc03880930516490c033924b00111ba63e886e8a497091413086950106347234ac28b0126197c32e84350b162dbc12b87130d2a1b1c06b81031b3612d46e740099b3a36e46f78de70226040c0045245852601c4330835705b647b40418ddf048a3432921c6690cce0a4c139866124460d5c16d82e91b05488e0189229006a197c32e80f1039a07242028d7d1af2363c6ca82610b1612d45b748b1a4463602352c6690cce09cc01186a505b608ac458924315b238528f6c6690cca198406e91eca48719742e58b2095b3198412685d115c922c632e8ac30ba22b02352c031245200d400f86690cce0a4c04b82730436198432f865d066a0d3c8f9835706b202ec05b80f1035a07340e48407031210143528d811af636546be8d791b1e0a140498103087612d413088b123f51a96334866704e619740339223247a162c3528ad8a47b0a2c0498de71b963a241308103087647ea352c6610cbe19742c58ac315ce2c541598639059e1cec3528743062212d41308deea44736f46d08e271c42040c14280910226002621d84b5001147fe29383b8a35746ac1544023a3fe008c334866704e5487e14080690cc2035c8fd86c906b2)) (q (ReplayFast.packedGroup 6 0x8ec98a86af0d661fc43f186d70e4e4c5c14082a904c2368298bc1ad0226053298ac065047600fc03c4455835a11549888455261a48940d680651b3e37f497786db0fc61d3c6fa828926270c2c1a044558292185c30582f5244a11546fe86690cca0d945fd92db0b8e384a96dc0f101de47ca95bc6910e4d115698680ff035a01941668da502261154918c18925b511561668454a44b19841ac92b705960d3c98982cd246211567298455261a369408980ff035a019498a807b244a1aba98ac0dd01c600e401d80411a8a4c5472452a383d2385a22ac3bb1ca6115472483c11c9911569868da50226024407f81ad01e20374032814d0dae1fc435d86f9262e076c2768455080e107c9518d44a62f0374071818b031a35ac6a28057262b107c05c5231a61a1984165834f059a369408980ff035a01940c493152462076a98ac669261a069c33082cb069e0b346d28113035a03c406e806509da053436b87f10d5e4c541dd8e4d07823924729841f08a94c5607f8065047e0202989c3590cc24adc165834f067a37f295bc0ff261a06b403293131b3e024497786dd0fa21b2c95b925901ad4ade95b8e0f039a0d6c6fe5313835a4c4607f823f05024862987c2911c59376e3ec8ddaa61b071c964c69525911f6607780e90fb14c2e1e083b2a61348046de521980ca49543d3870d043e00440029218a4ab019435b86df24a94c1e21d91f4a49349241124be38cbe198419d8be2a60b01940a853038bba374a980c4371b154bfe21980d6a5fb493c373469d802e035c34e86928e2f1e9c38b52fba5f636da6f3c4051bcd4bee1858e2c8ecb1f8c3b252f9822a482a3b8c7550ee149b693680d6a5ef1b1c06b47778616035c3bb816aa5eb35bc0ec524383e6490a979c06501f2028c03d92f18d221afa977c11302954bb61858254a5d7024c12a52d1a5a2035a967c623259d4ba640387438ff21d0a973c06501fe06c40ec814b258b493c37e51a9a58a19744e4866113d646a4334866506ca091419a91aaa5c719a43328368a58b46a432e824525ce27226d1c05d0429180e96291a90cd219943018cfb047e368c6cf82db1b4a0d9497146038c06356c0368051010604246d6522f80ba48ba971c65d0cc24b8a972c7170f4e1b0a96ac7e90eb5180e972860325aa4b9e32e866113d627e419d91aa8c0746a49728603048a33ea971c9eb067627e2301c1290c06197430a92e709124b8a973c06d0cd206a4933922aa5cb19744e452d58cba272432e866113d64b948d5833525a94b968d4865d040e28a2971ca15026225ea970c3c11b4d1a7e3d3869ea5bf193496ec6630fce1fe43fb52db83b248c691886fca5b3007402781ab03094b463e886caa58b4b44962865d067e276296bc0dd01d2488a96ac6690cca0d92969c5dd1b314b1696292d18cba19844f552c58cba4b144ec52cf8c621932966c031003a0852965c8070f331fe43cc52c98c16185424b52c5a5924b1439d52c9856618e41688149258e47349628806a58f182c30a84d1092d4b163fc87431c85472e31a864d04820b3a3a0d1cb0e811fa63f587e8a5871b3406b52c19b4a1a546c247858ff21e1295fc629055e0b128d4c65d132d1c4638891a905512fee32e866117f52d4e32e866116960cec5a94bfb98620cfc32e833b17f54af612e87150fc61c2495dd1fd2573149c2ec5291855e0b0a90fce4f086a397234ac1c30d2947be04c865f0cc2045c0cd81849c870acc19f83109c7b197414b880388821772369c8051006475a179c6d30fe61ac2067c65d05e6008c06792909bbf36842c58daa819f0bcc00480cf1bf608e411f82411bbe34347218e3d22ff03748f74e3da49638f2179c0cf052e4ae41798dfb047208fc6ef8d0d00a6487a394d17f19f50bce394860b0c2e0a5c3308357019e4ae417986950cbe197455d85dd088a11042238e911d0a12d46d644d982ce13646d952b98cc20a5c394835705d2182c30a849d255f197494ac4470bb94a2622080f4a4b309fc1408df484a7111c275421980ce389c92c81bf02a5033e067886b052e4a54957825325120b6c95c8d07048a375c02e8218a573014490f5289819e21ac14b865d0cc24a241ab52b7886e380a129c297256a182c3308615256e0b6c1298356a56f19a40d28dbb1b3e358c0c58962a56b19840e482dd06ad4abe43582970cc2071491483570062007416d921f1a0e083c1228dd6a4d704149355295819e21ac94a865f15760a5c332866101e21104223835709fa0b6c55e84d31c1d4a56067886b250f0a5c8f9c65d0bb9357608b92289a6b35748f98d33031634d28f9c191031a356a6aecd5d1b36063c69b51ab8c524a52067c0cf23e60a5c90f801d245225fc11c91aaa43f01b432e808301c217728d5c661133e197c4d4805324ce36740b28962819f033c8f98669251646ac00e922911624abc90f823f250e33fc02c805d034e33c467a819112c5482e03781c9241546ae8d59229116247cc94580cf255e487c10c9286a56719742ed52af9a1208fc4bf521f852e19740f48183243d46ae8f982970cba46ac944c0f10bb946ae01891f3052e4a2c067828100d21974330835306b2083c943887723f6060e21785dc819f47cc14b82810cd2197c33081ad01864ab41ab835305960b741ac9289013247940c18031004a007408b81ab041e) (ReplayFast.packedGroup 6 0xc2c21b84b50122019432f865d254611047108dbd24ae026c20080ff0076101c93792a584fa1772951c4b50cbe199c32e8e2101361114200840506f210b404e9256a52f1b24348807ca4c3354c8f08e909a97395c7298d45096a352a92bce271a82388c25a91e11c4101d60808074a44b366472e8113061605c26c2cdc71afa063494646cf8d9e035a676c30b0b1612d425b83e704b209741f58ced0cf63612904cd95096a363a8fbcdc31c2e0a2c72e51f5880e1002723c0650299379e8d48ddf9bbe36da6edc58b07dd370e144930e9b7f0b2c1174a6f831a29ba6c2c1f103de16ec8b943e785120c2c009801502e20f9c12e407581e203bc32e85dd00e9356e12583c70fb3019493045cf8d460eda03ac5cf00ea00246e087d900ea002439185cf261a22c40d680650cd2199432e86611ba6356c06b86c91b3636f41b287e3061630c43b5858b1b091f662e787d91ba536e61d883c11ce11f66032930d00ea173c00487231b8222c40d687d91b7a162c6ad80d70d921f8c3b58d849b0f0dac1bc92e1076136166ad80f101c6019432f865d0ba2372c2028dc706d60de41d983c11b851f6645886030fb236f2674d2971b011f660d6830b0fb21c4c3f986c71ab6035a3ecc65d0cc2096414e8ae68b9f01d407880ef01c619a432f86650cce19742ee800906ca1c8c67485cf06b60a8c72e8e171c621f6401a81f3080a09cc727858b15851f6603a930d1b4a22c40d680ef01d2019411782cb05be39346c2843924ad173e03a80f10cba03bc2ee80090cca19a41b28ce90e464c3433386610fb2173c6db8e2d1a8e09cc0f98075261a4bec6db81ad01de03a4032822f1c8e0b2c16f83411b321d3c0898db88b9f4c3403a88b1035a03c407780e901c6019432f865d0b9e47ec1228d87045e376c5fd803503e6162c6f34d87a61a22c40d680650b9e035c36587d10ea21b143f886f90cbe197416583410b8e180c63d816503b11f669868075116206b40328da51cba173c06b87d923f533a6078865d01de1774150829f19d236fc72e4ce9853e0a843308adb053e0a84078865d01de17749868dbf25f51f6612286c91bc233a43f187d91b0a1b6c16592ee9afb35f474084311d1935e636280d69a9747847274d4786b60c2c5a14ce99bc238c416f87d88e4709fc1418e1680eb03c4077865d0bba01d233cc8b11b4207a45f14375886e36a20a9c4371c9901d60a981c900ea0946128828f052237f2128ce13051a397203ac72302a6072412880751c26374c72e8ea11c5a4c346db8091035a01948fa80d70d8e1fcc38986e501e20374071865f0cba0c2c0f4825504be47dc0b5816f000612d47468401080e49bc186cd5723c23a5a03ac72302a60724128930d00ea383c72b8db31c4e0c2c18684391cf90c3671381e9261a36cc04881ad01e2038c032865f0cba035c36386c90fe61f8c389876b04ba162c74484051cfa0dac1bc852f261639aa03ac43b0e464c340d680f101c6019432f865d00ea46a44588ddf01ae1014364927f1b520dac1bc87e31b4e1dac985407580ea054c0e4867f1c2d01d621d8723035a019404880d70d921f8c384876b0d8e1fcc3ba87130d8a1fc435d8153039203c4071865f0cba0c342008405080e0dac1ba837923c219e467180751a9606349524ce38122380469e8041031a029203ac09100ca14bc8fe83b300ea0f049378d468cf301946dd8dc71b860fb6297930a86eb054c0e4867f1ca50c36048843b0cbe1974330867f1bfa4a8c6748e4f096a162c623825707da0fbc186867906e91c8e0a981c904a24c3432f865d0cc203fc07c8d9b1b82373c6e98d371b9a47846de8dcb0616162c25a8c4682a7054c3918d8097c74824110472382a603c4077865d25a6054c6bf828704a236549808723261a35e40488ce3035a019432f865d0cc22f8c6c784b50b16311c33c830d1af603fc06b86c70fe61c4c3ba825707da0fbc1bac5bb06ea0ddc8b94be3a61a35e404881ad01e2038c032865f0cba10146c5836b06f214bc6c383c107661dac3f186c901ae03fc6bd425182a64c3430b860b0cba19840e681cb05ea36146bc8d7f04a2360418592db1b322f8c10e85d117d52f8e0a981cb25b64c346bc81cd1b0a36041858be30c26182c32e86610a9a31525f1c1cb02a64b6c2e38d9884a3054c0e58d7f0e4607346c2828d01e203bc032865d04a2088429385e11b3214bc6c5472383d23602128c1cb02a635ec07f930d1af202446bf81cd1b0a0a340d680650e1a1e9c36680d70e121f8c38a80f101de19746c081e9061609742e992d282a70944391815317c5356e21c8dc697e703bc2ee4be384a22f8c6e78723047e4c346cd8091035a03c4077865d02024c0c21d86991b792f8e0e68dc08fbf1fe43ef85fe82a74c346cd82cd051a044c0d6806502a61b743e8870b047e4c22391c2511b751ace19e8be288ab197c3308bf3067e30a2128c455244a1acc0a480f101de197412885dd10d51ace07f80650e461bf43f186b30db6356c11f80789ab706b4032800302991c8e07f81ad00ca07640c48d5b0dae1b743f887d10d5e1c8c365870b047e01e401c8001000a00ec0d680f101ba03bc071865d05020aa406b822104be173405b85dd1aad356e0d680ff03b2062498c930d00ca4c5c6ce814d021a043c6ad805d02794c6607f930d00ca))) (q (q (ReplayFast.packedGroup 6 0x162c1f5825d1202096420385bb002207940f881ef04be19ec0b58189014245cc6708ce500b202fa285c1530cba142c2988e8d088e338a298c699051202440dc806501ae1b243f1876b0d8e1fcc38986e507ce47d414a8e9c8a171a6414480910372019406b86c90fc61c2436387f30e260c2c0a984d11c4a38140f4823f04ba09548fe85af0a16163c29887c78f8e1fe440386809c4b1a6414480910372019406b86c90fc61dac36387f30e261b9419a81530cba0f9c7128e4905324ae41dc51f58d320a2404881b900ca035c36487e30ed61b1c3f987130dca054c1f38e489d3b0ec41e28e9c9c93019432e8e2507620ee41e285270bc23a72712c43f088e3a5a34cc1530d32380604d865f0cba110c202837900ea13ac200833502ba19a43328e1f1c360f0471191e1089a35040d38dbd06ca06341ad8a7e9b730d6c6e34ce3852a177234cc28319c61a626a5c23f19db0b3490c4ce39c3e31562188e208d3306e4048806501ae1b243f1876b1c3e0194710837107620f147124227822605a61668dee82a7054c0b482271cfa31546a58ced1cae338c7508699051610e4048806503d214bc6a6c23f17c533b66a58091037233b26a5c0f924c133b6750828b0cba197c73e84390136019406b86c50fe21aec74891e1087a0fb46a94c5582d2389a113c169044e03fc6e744d98a9a14bc62a422782a605a47508e89086a089c72b8e270b16136434cc0091c1d13660a981691d42389c048815d0cba198411f869909b22b9a671c1af1b9d089e0a981691d4210d4048806503720a4406b86c70fe61b94389877519da389a10cc58722e505a60a981690432089c6a68ce301f200246a54ce38432054c0b482271a9a3974145809b260e06ec04880650cbe197406b86c50fe21aec0048e5319c6352a1f6c26307d935360dd80911b7219fc983828900ca035c36287f10d76026c32f865d061a3a5c671c263087a0fb68fa8e38844f04040a981690432089c6718e5d0136197c32e80f3080a0de41b5827d260e06ec048806501ae1b243f1876b07da3534970852f10d50fb60a98e5d00ca39346fe83ed1c91338e04d865f0cba03cc202837906d609f498381bb0122019467180d71b7303e433f830c99c719fc36487e30ed64c1c0328db91d01089e080821902a6495c72e828b0cba197c0b4809b260e06ec048806501ae1b1436487f10fc61aec3848d4d044e47848bd843d08021014203836b1c0214bc6718dba90d721ac6fd4d4d9cba35347014227851601d403286611c12394c0f4852f06ae0b2c113525782a605a410c81bb01220c2c33f925701f20c3292bce1303d20a2432e865f01364c1c03280d70d8a1b1c3f887f30d5e1c4c12a92db04c60de46ab841b0805086603a860b0cc2185495e82191c2e0a4c1ab82e9093939760118e5c84334af40a99307037602440328e2d1bea385c147926f24ae499410c526f82a638b46fa828f02d2026c32f865d01e610141bc926e84331b6c03a866106ae0b2c10c8d81256a385296dc0651c263a04738823f00820f0403e525781f2495a95ec1530cfe38b271cc03b014d05a625a8153260e06ec0488e8d02d2388495e8e4f052638e473552bd82a612d4904416982a612d47468e2105164c1c0dd809100ca05a406b8e3981fe372a0b4c153096a3a34710828b037601d403286610d921f8c36d87092412393c1ab82cb02d238e470252098cfe3a32735ce051a9b08fc34c416980ca08fc90041538122019432f865d02a605a46a6809b088a101473e8e2706f239ac02083c11d2247846a980f9241209f414a8e0f04c607a411f825500fa1c563488714a41311148f94d4d82d2054c04880650cba3a24904844125b609f414a82971c1e395c713810103d208fc0dc8d4d07ca4af26a6c44100ca19746a652db9c7e482294bc1010862356a904c1691d2138e617492ef241105a671c8169052a09f407980e5096a06ec048865f0cba4b6c2008415080a0dac937810100ca19742ec852725c24a5c70152e180ca10dc9328e0180ca1dac38483b3078238040f4823f044149be0dd809100ca495c70f8df51c3603e401d8437047e49ba96dc29504fa03cc0328e211c0a040494bc23f03d219742ec852709ae2f8a71cc169052a09f407980e5096a197c32e8e85080a0de495c8e38a4df0f048f6d29701ad38e60dd80911c1239dc732823f020210dc1e087d89a9b4ae45f141698cba200c0b446bd9a9a09dc127c2631a8d05a632e92d3096a3a120a9c16502d2093c0a98e39052e1af472b4e399b2a01d433086bd1cae0d5c1a982cb06b24b9c6e7415382ca059c048806524de38e413e82971a96385c0a980f90076098c93680a29c7f11048f94e398cba4b4c71c40cf84c2033a71cd26f096a093c0b4816500ea19849048e4f052e0d5c1a982cb06b24b9c6e5424f849e1af472b8297256a38fa35ec30b1c4d093e937824f1c9a0a5c96d424fa4de12d40b4816502ce0244032865f0cba10dc8f68e39088238f46a58e4f01f200ec04d8401080a101c1b580a50d7e1af43f187f30d2e1b1c00b824f01ad38e625a926f0cbe199c32e8e3901361114200840506f210b404e92db052e352a96dc65d096a38e4969c4450bb938e672782971c714a8e14b85dca3db01bc03a8e210136111470b8297256a47b407a4e39a56a38e2937c30b1c3e) (ReplayFast.packedGroup 6 0x94456f809100ca1c8c06b86c90fc61dac36387f30e261b9405f865f0cba19841858c4711ee05c40b78013002204440c4825504be098c1308583168a17462e883b8968b35dc6ab8df300ba35322c1c6610cbe197462385c71d2d054e70a81531c2e2b7c39180bf0cd219942c188f38d660d9422a458381220b2c16f8ce884a32b7c048806502a61c8c06b86c70fe61c4c372865d052a09442c18e5308821784293853d1c9a356c72d4583852a02fc048865f0cc20c2c47b817102de0044088818904aa097c13182611c7e35c46a88deb19c2017407080b684a30a5432e8e2308821784293853d1c3e356c715415395be0244032815304a2035c36386c90fe61f8c37287130e12160c5a28e4d017e13641288adf0122197c32e86610616311c0b8801104aa098c94688f32536384a479cadf012202fc1858171021a198432f88f300ea019411f920123fa0b2c2e5815b24492d1670f858395be0244032815304a2035c36487e30e121b1c3f987130dca1b143f886af017e160c5a28c45061637f472e823f0a5e47f2622c60b0c26153405f80910cbe19743308c4711ee05c40b78c45002204440c485d104aa35dc96d825f04c6017c6ab8d4d820e02da5a2c60b02a6184c2a680bf0cbe19745a28d4d1bf92d166fa80bf02a6182c309854d15be0244032825101ae1b243f18709047e197c3308e2d254214bc19f8c448b07182c309854d0cbe19747048b451d2d054e56f80910cba054c7308e0d04fe386c2c18e711bf9160e048806501ae1b1c3f987130dca398405f865f0cc20c2c47b817102de00440c4825504be098c1308dd70cba160a70dcadf0122383413f81531cc219747388e089c1b2b7c0a98e1e95bf06e40d78dc082a7054c56f827f017e0244032865f0cc2035c36387f30dca1c4c7068dfd061623dc0b8816f0022062412a825f04c609846ebcd3d24ee375a706c6c90fc61c2422080650cba08fc95d4adf817e197c3308e0915be394a0a9c0bf0122019432f865d1c4611047068e170372035c73486c707760f043f98e1b0dca1dd48bd81530bba388406f83e91ce7101c22b4adf847e2b7a435c23f10d539c60f485829cd3024432e8df5047e4ae41b94e6584a20a14011476780fa1abc3f8876707612b7e1858ade89b313647328e4d0cfe39f2732ce811cc3110473b4e55888e11047484e498b1639ca71bd2c503bd38961b88dda9b8f492406b4d85850e48026a6cb451cb9333632f842f00ea13ac05f815d0cd219746be8e77013610048f0917b089a069c7308d851cf60f245484b458a5e171c6664ae58ed21fcc3ba45d5813610021b9c06501ae1b143f886af00fa00145f14153837202fc048801306e205c41858e20817f04040a980bf15ca0a4c9578008817f0dcc05f8ae50c1618547018dc7093206bc2ea8e36817f2d1405f8e5d250e2b92675d2871cb92b961b980bf1c990dce5a280bf012201941b98ce11cba002421c8e551b820a141e281af1493035c36286c90fe21f8c357876b00f6001c1d84373968a02fc04880650c26182c3308a491cba153421c8373050a1dac3f186c901ae06bc0b38dbb0a5e08fc5724a49968a02fc32e8d4d168a3834675843102a6197c03a84eb017e057433486670cba47cc07282971ca6393c70b91e10802351413b81a71b8211340c682631491383632e92a499d72d1405f865d19d635361e292a31ca933ae5a2809100ca33ac06b86c50d921fc43f186af0ed60ec41b5800706e2339403e823f1c0933ae05f81af23e60a5c6e04beb8cba1dbc3d3870d257208821b9c43900ca2fac1b5837119ca4a141b983b699cb197c32e8ce3813610125f5c43900ca0ec41dc83c50a5e38325a2c15309b202fc0a984471cba10fc309860b0cba394c0048e090a9a14bc11f8b20948b172c93446998b162faa26cc43f1ced02fe08080be861b3a1474b858b0c26182c32e866109b2382205fc699061602fc18681530886057433486670cc24a3404e826304ee371c0d3818d14890c366728153017e110c34c830b0cba10e41868ce314df026c32f865d088610141bc836b006600a403a84eb08020c2c19a86690cca199c3308a6f23c2113413b836512022d141508c2294df0a24048807500ca382473281e9047e01041e0807d0d5e1fc43478705002e480408982cb02b6364a186c09b0cbe19740a98443080a0de403a84eb0802057433486611ce248ec1868e97078211346e981a714dd339632f8153017e110c04d865d080a0de41b58401080e1a6414481b90122019406b86c50d921fc43f186bb0ed633947308041251a098c0534ce580ca0ec4480c3c5078239a205fc153017e07c473981530d3202fc0f8830b07ca0cd433486650cba19846e383650a170d6c61841f18cbe01d421784eb09da06e403284311afa0dcc7428e3f1b960a54702823f06b602046b781de817f1a6414481b90122019406b86c70fe61b94389877503e2142c05f8e728a1707c40a9850b1d022404670c65d19c524060a9850b0d320a2404881b90cba380c0f48e810b071764298c0650a4e3532113c1b90122089a285c4471d0107c634c8289012206e403280d70d921f8c3b586c70fe61dd438986e50616054c268850b017e33ac1b981f107610dce1e28e8683e31c4c048801506e609742c19176817f0c2c14481b90122197433084b707ce)) (q (ReplayFast.packedGroup 6 0x49b405340c38cfa0c1c47b40bf831a351203acddf0c05008e185830d1ced00260a680230012030a011c0c300ea197c32e8661029a026c011818700661014079844306a60d5c1ac82cb0305008e05f8da1017e367c11f814d018646a4309860b02a6008c2a6927f15b22b0491f91e11b59054e061865d052e4b4a0a6c1530d2a030c1288023029a02fc8d492ad0b164ac2128c0c300ea1974330829706a60d5c1ac82cb252a060e32f8661013201d40c3810d243a062434a814d03064b9c0df8dce830735ec0da8d9482a702fc061865d09b20a5c35985dc829b030c0a68101030600260a980088307053404d80750cbe19743308251030e00cc20280f3085e1114732818284a3053406180bf00ca367c6d4823f0502094401184390a5e19e20a6c0c3029a01d4330829306ae0b6c9718352829b040492c814d018602fc8d483730b92008a1b9c14d085e4a1c061414d829a024c04a8e20829b02fc8d480c3029a060c14b802300ca035c36287f10d5e21ac2c58e6a8307197c330809900ea061c086921d03121a54061806506a60d5c1ac82cb0b06024c06b86c50d921fc43f186f90db607640a58d7a829b030c19a80bf1b56367c0a6842f086a33aa0a6c23f017e36ac04a80c300ea019433080d70d9213646d087e3052e1c249408356818702fc03a80650cbe197433080c31b4a4b0404c8695030e0404019810d0306393c202842f088a10f42218e1723ee395c04981bf029a035a0c1c0bf01864b046d2865f0cc2026403a8187021a00940188101235202540c18dfd1c2e1c8c2c58e5d052a11541b981bf1cae1b362238ce086e701941b980d688ab10c4726437380ca1b243f186db1b7e052a0c1c0bf01864b040c181b11b81060e06180bf2582369432f8661013201d40c381171ad6040455086af0fe21b5c0868e46818702fc0c180c30e46054c1b981b314de1a546cd43738cba197c04d80bf00ea182c330861506e61b746d443738cba197c04d80750c16198430a84550d9a0dca0a6c0650d921f8c36d814d1b250dce05f806506e5115605f80650d2a0dce4588db7020210e406b86c90fc61dac22a8d8719c9054e2228ce08187060c05f806506e6030c069815308863394537836b06f21a546d38da91b3e2404020823f0ecd0dce14180bf06e636a470181010d2a08fc58a43738306197432f809b00ea182c330861506e61b7634a86cd830e00cc202844309390dce1418251017e01946db8d9f24fe10e4080823f08aa33941bc8da707820dcc350800d0441115605f843d1b59094632e80bf00ea01942228ce500660de48f28da71b52367c6d080410782040411f807d0d5e1fc438292ba8307060c05f91a909b21a5408082511b861152298c35b03b1115626c865f0cc2026403a8187021a1a546be80bf2352019422a809501ae1b243f186db1c8e07c60f88d9888ab01947108d8f012648ca0c1c6cd19c21dd422a869514de1dd422a80990d2a01d4080865f0cc2061c086828300ca060c6fa8d7f1c0a024c0a686dd0fa21b2c47980d683071b3432e85d90cbe01d43ba845501321a540808661030e043414180650a4e08fc56f91fd012607a438685310f4e1b7c0c188f38c2e182c17a80bf235219a433283e511e52c566768d8a95bf33b46c04a91837a33b247bc4b122e51dd63668ce10eea1a545378101050623dc7028d4b1b1d29be0de81b31af523de1b88431012a0a0c32f8661013201d40c3810d0d2a019406b86c50d8e1b243f887f30fc61abc34986db0e1221ac47b814d1afd23de32f8661013201d40c38117021a1a5403281e9002e00f46ac823f059a4802435c65f0cc2026403a8187022e359c5508df48eeb1b3405f8dab19c20dc421880bf0506367c11f8da103d236c403283c517d60ec2366c447259202fc359c4411b59174e0498dee8b0736049738dbc89b302fc6f341838306363a22ac0bf1b5109460de8d991b1e07c62c58d8083070b340a5416fa4721aba0a9c1bd0382365434a8db2817f040405f815302de060c0118009253208fc128418382de054c217928682df054c05f86690cbe199432e866102de060c0f8830b188e174c1b28dd308030d6c61441f182a6060c9838e5d1cae10e4666418382a607c414a865d030507c60f88e4d03e205bc05f86690cbe1994330830b06ca36e461441f188aa05bc0a9842f017e057403a86690cbe1974218843703e2395c72784eb1b82026c8f0917b080211340d38d451202063454841f182a610dc21880bf0616136453781f089b319a432f86670cc23a248f082771aa6098c5a3445582de394c73b8153085e338421884371d0a29bc74843ed8d6611520b7c1531c2e387c21b8c551c02389a0a9c0bf02a605bc011800910d6094632f865d0b8e2c520b7c65d02a60a5c03a866106ae05bc13f825110060b2c0488e0905d2364c08981b71bdd09460b7827f00ea054c330829706ae0b2c04880650cba08fc900870d0f4e1b3406b81bb1caa17720b7c1531c7a388a0a9c0bf0122019456f872301ae1b1c3f986e50e2609440a983ed1c9a13643918adf0122197c32e86610616311c47b817102de160c00881110312095412f826304c24a347248b4487db054c1288adf0122019439180d70d8e1fcc3ba86c50fe21aec05f865f0cba31147298e5d1c4a393c04d91e1087a0fb46a24c4582a6) (q (ReplayFast.packedGroup 6 0x199433483650046020c04a869500124a2c67c8cff00ce06f41ad80c319ea043c0ee81c71a4a10cc91941dd80121a5467c806724624872061c0091a12337c334865f0cce19848f7811719e209dc8f2826316a62d3c0e38b430b0a16340618d24817f020c68840859a3a020e0ee80bf00da19a4041922b01ba02120eec11725ae479206bc0091a1902fe02880990cd2197c33092d8810b06ac90e4075840e45c2011c023010a36ac03a8da908620dc44588da51b3606cc6d4806b1b420a2408180d70d921f8c3b5835b0cca19a41b2829500e202fc0f991ff046102fe14a8da10cd2199c6ce827304c22ad495982470a7a36d2042c02300e2002433486670cba02146888e4f1c2e077472e858b0426042405f808700a2014c027926704e634ec69a8a4e817f39740048d1107aa02fa109c0851ca5077632e82951006394a042c6650cd20d94011865d0cc202146e58e2106b60c2c61886990d9a171c7464085804619943348365049a0214128822706160774109824d06160774038922a842719a433382770616042403886130c16021c1ea854504262914334866704ee19846e98d3b1a8d084e0f98212844f199433483650e4638b46de835b0cfe389c21f8103086a06e4458865f0c16185470f806b01ae1b143f886f904aa025c127822709d5095621a88b1037236f4081806b01ae1b243f1876b06e20d6c334865d034e35040c685d11519094601186650cd20d9412680851c460c2c0ee825100e2020c32f866501ba038418342519c4609441858dcf06b60952042c0230cba0a54401808483bb197c333865d0cc20144027926700aa34d42158a7514f60f8c538408580460a54332866906ca09340dc87231162197467080e1088e180c7118085009e101436386c90fe61f8c37287130ed60f9c2ed808500e2149c26c81dd076639da126c4010d9a0c32113c1cb093107762188e76810b01ac73b4023804636ac6d282831b36021403a8da51b3e07742188da883bb040c0d98069012a035c36487e30ed6111c32e85d90a4e360c6d44085804636946cf82831b36040c0d98db306ea36b4042807500d2197422085d90a4e19e2042c00919f6042411c82411b3a492c6da40238046393c0488dc1035e021490f8dc1020637f4034828101ae1b1c3f987131cba077470b41f18c7245ca0eec2810012344403681e90b16095c13082631bc248b46a240bf8bca396a042cdc11bfa02140f88455017d061e0368186817f385c08181af050201a404880bf01ad061e0298086817f1b243f187090d8a1fc437c8447020606bc0048d110cbe19740c385dd01ca03bc27584ed049e02fc0ee41f1888e19745f9865f0cca0c1a042cdc1035e199433483650122395c21984b51ca6110408180690502035c36487e30e12385c0428187850201a432e82a32575021670b80091a22042414080690cd2197c333865d0cc230a463d824d169e47ec13982412496396a011c0850cd2185c305866506ca008c0c38e8d1b960d6c9048e8903960bd42e38bfa830f008c04286b30396185c30582f50cca19a41b282830cba19840f88dbb1b7a374c6bd82cd030d07c61f681b901220d6c0818bfb07ca07c403380d70d961f443a882990b16089c6fa42998372384c71682cd2625095632f865d0cc230a461884b50b163a82011c0850046372c1ad8e8d0cca19a41b2865d0cc2388418585c71861093e2768105009e01b40ee81890dba02e2011c6650cd20d9404282990d660c34036824f012e041407a843f0046388a127c0850cca19a41b286670cc209dc0d38309049e1acc332866906ca0a0c32f84b7087e13ac2768254896f0214332866906ca069c01183098cd2199c13b865f0cba19847168ce71b7a35041ad818d150a291c5368a8d096e16bc184867b04310c36004865d0cc234b46848cff0b160c2c28540858cba02140788bf2849f36ec1278d3c810b0214710830b0012347403686690cbe19941b28dcb06b60c34082804f0d32111c27584ff010e184c305865d07aa160a34cc65f0cc230a43328e8909a613ec615430d9c4219a433386610d7902161868441050606e404880090cd2197c332865d0cc20d9434c8d071bea36ec036810906160d6c08188eb186230a41f183e5096a309406b8e0f0d8a13ac3f884ed089a1be40ee818b031a358c69e805701091a66332866906ca0c3422082830cbe1acc27584ed04aa1a6418583730db51b7622680868db7002432f865d0cc233fc691835b186230a41f18c25083e113468a8c23077a346234cc00906e6342212ac0690372024433486670cba198413b81a70db60c2c0f486990dba34dc13180fd169609541f292a88dbb1b7418586990cce1974330835b1a8e30c469d83e300a630948be842a8dbb00243308cff049e33c236dc1b90122197c32e8d411b7a063407e835b03ba2a3454286ff07ca4b4236bc6cb01ad1ace332866906ca10041b986038cd2199c3308277034e180c1858699096a373c1278d528d33197c3308c29168e0d6c1318d368c07197c6a08dbd1c4e06341ad84b515091006004865f0cc2342467f8729061610022c1c5490bb113661dd808486e7013c036922a861b197c332830d06e510166e68e9102064bfa1b9c60b0c2a124a186c447060f13fc27542518cfe3a5a0c3c30b0d31060e21f80f482a7009c00f8082829b) (ReplayFast.packedGroup 6 0x35fe3f3864e9afb16cc2084d7b870a14726bcc13b091535de0bd8d7188d6132a6b5c32b0ced359e96a835c9ac704c40cb4d5b8e021a7a6acc70d097d0c563fa82af25260c526abc2af0629354e04a808f082134f604a80931a7935463f487c89a9b4b743274d4b8122023c0cac1d50329351e3cd8d458fd2193a69ec5050b290c5e159833f062d34ee23084be8edf1b94379400d80d21dbc92e887324c600341104d37812a10d439446fb83b21bec0514d3580b602e2696c5d519c60de42164d2986e20f1c692c3b302de01f21a0c28306b60d02691c0410202092c1e5807c9a3b143c2ce4d1985060d6c96182130681345602083c1076634460b7807a9a1b013c05c4d09838604740bf4d078b8210aa2c1c4c30b051fe607080df0ff2340e28785dc99ff028c37d81da99f7070c0ad4cf9837a0b340a54cf588d6137426447d1850e07a43e843078a2e0c1a678c5190c3d33ae22680868eef024c14487768f5b0b3408787ad0cf533a6231848699cf078c98a9215043d338603781c901e9337e018813c999b01ec62ad2f10149311e0e5815a988b16f42d14c31803a46325fdc6a5246d2fce1a98355065a2f8a5f5c28b24c52f8e15b91a696a70d1c07a4b4b839a2a825a3c1db0d92005a5a2c5df0bba2d0e28785a2962b118c39f4adf86da0ec256cc5bf04f10f960e4806f07c91bee94186fa956b111c3fc4aa1852e4642546c6d50d7d29d6287854894df35bc0ed4a6d807601e2527c1092311291e1e98088948b04248c649018d4a09d247bd197042923ce137826d0ced23ae94987f48fc31f84357486b85960bea402c035074d04d68d58134900713bc0ed92c525392006387877107691ffe39492368ffb146c10647fb88f204da3fcc2970bbd1fde94e92fd02d91fce03e92150cf51fc62df827284eb06dc089929c84e309d433a82708fd716c435947e38d7e1a4403c47e18d4a1dca3eec107083e02ea3edc5bf04ed1f4605192e504ad0dd6049826103ca0dd23e5d24f25391c5638a807c8f8b198c391835c86f70df41bd861e8f8701e490b86788f830a5c1aa47bf80f21abc352929c8f730b3c39c872c8f6f479c340479581fa011413487948f5f1c1435e47ad8e16468c0a547a784be093a3cfd25b07650dd613f83748f2b023c91e414d811e05323c9c06917c51e460348dc68f17025494b46a180d61a823c0c1b124a11dfe04992ec8efb02546ed4779811e4bca32dc62b0cb51dd62a791ae8ee706c4723476b83624c423b3c08f1c711d8e143927480fb019403e407980ca01e203fc06500fd01ee032807a8103019404045218c4a1482291c6250a4505ae048816a843f01a410f40a7811e029a12dc09304b5095e049825682db02440b64171812205c21dac06b07690ece03583b28147023c05143eb812a0faa1d8c06b07610ee603583b8876f01ac1db422380d2088a110c069044108960348224829f019c0a7415180ce05420a5c06702950fa604a83e8814b023c05242c78c520b1a162c62905890b2631482c888ff189c23f44838c4e120a240c627090111f6313847c858718a4161425d812609721f7c09507dd1936311864c8ca3188c328447b8c4e11ea12cc09304b1149631285248a3b189428e451f8c4a147a3b0c62b23251d7e03792228eab1fac3f047538fd61f0239ec7eb0e791d463f587b68d671fe4359474b8ff21df238dc7f90e351bbe3fc86ee8d2f1f8c34b47378fc61e42381c7e30e051b563f186d48e531fc46bc468f8fe21a3a392c7f10ee51c8e3b0875e8e431d843a5471d8ec21cda389c7610e411bde3b086f68e231ebc3d6470d8f5e1e7a384c7af0f151c163d787808deb1ebc37a47018fb61f2a37fc7db0f851b963ed877e8dc71f6c3dc45ff900a17fa36ec8050f891b6e40287be8d9b1d543ca46cb8fa21e4a364c7d10dfd1a4e3f986928d8f1fcc3b146c58fe61c02331c8010cc51af63ff86628d671fdc331469f8ffa198a34dc7fb0cc517fe3ee85fe802f1a6c00b46978d2e005a349c693002d1a3e347801686c303fc03283608d330c2c0dc8289068119ee0348d848cf3044c033924c861306bc18446598c524a4232bc63d23b5195631f91de8c2f18ac8c743fd81360ff205dc097017508be038822e87ff026c1ff44038136100a2cfc65d0b3d08de0388236846701c4119423180e208c211ac07104690c8633083208c0718ac32a44898c5a1222265c65f0995168e32e85a2899b197c26644cf8cbe133a264c65f0991056e037815a811701b404540b9812e02e205bc097016d02f604b80bc891b18b424644878c5a121a245c62d0915168632e85a08b4b19742d2459d8cba1672043c06d010d174631586568b0b18ac32c43278cc20c9a18fc661063d160e04c9160830302640c0417f813205fa0c2c0990309142e084924a89b3002468c44b78012342222ac0091a0510160048cf88803002467a43ed801233ea1f3c0091a510f9614b928886eb1c4412b4367a32e085a1b0d2f500f1083e12f820e861b01bc9134309812204440c5816a860f145401b42f5883e115a14cc7db0e3909560808aa084a31704139424f8506040c1ad82a8849b1c94389422781be177a109c7a70ea507761b3866f06c1030e3aa8778817f1fc43714085811e03f413480450145020e00b869f0e19008e0118009017e008c00480850e46))))) (q (q (q (ReplayFast.packedGroup 6 0xeec07680db2632152c1e3845b203d0fa61f483b88a970eec07680db2635151e2a5860d0a8d4c6e22d9010a6330eec978857c88bb11743285115a22a0f34962c3c52231445688a83c72245416e1dd92c49f33068405b4a8d83222a327c3cf8720b6063c7cc4f878322062c7c353178c621a02989c2cd051a3812572c5c1016a10b2351c6a307710fa657283e8a6230cec8eb5235836e48d2987c0e9004a060495691e2a61b03ac074835f06a94c2e3f38ee38e5e0b0a75fcea91d823a940c68ebe9d533aa4755818f1dc53aa60c8818b1d512a360528a8d026d4c2600a80051a490e4e1c986c70d6148b62dc922ca60f1abc91c83b0a60700a400c83a8a477190417b923a9a2b0db468a50a580e201b478a824521494c0639982c2a5e703b4074806f25e54bfe31f92fb80de4bd62318498a5e7126423584ea9a071524681854aa5e3394c07680e900de13ac31f92ef88d61262976c68b0b094b9e012801902854b8e8b192e18b961a0296dc723101d4b66151881c9be70ccc6f952d78e5e0b12969d18f257d4b463c9801507714b2600c802704294b1607680db08b54b068c6801f045d0d060d98340a57b0a043c946a18d42088295dc6190c3a07f295cc36d077a0ec2147c28f04414ad61d980d504414a5e0279296a567143c2d252b188360de41fe52af850a03f493144c38986478a956c32d0ced4aa625a8170a54b11b41c0861ea543007c09e529b8336051a94cc1bd02951fde0db811303161fda94bc105010d4a460ce8146a51b0ccc0d381ab022e478a945c69f0e02163a944c7010f3937d61948df4a50f27144bb928582622842940c815107604c4414527f80e208c401680f4a4ef1f9c3da851ca4eb19841948676a4df118c8d2c6470c3d371e34691a48f1b0144044447f87161e3423f85f90bfa148c39982c48f1b1e243c686e30e3a371a936c5fb058d49a61c592678a0a14728c8c5f50bee4642932c5a909a649942fc85f50f8e163a932c4d30b52380492b526187ee10aa92dc7050f75496634f86e50825495e26984b8a4a70ccc2e080b504ed494619e835c9687026c5a151e18c524782926cf0f21a20f04869524ba19643542c590dea4931d443eb523f8d161d8291ec8a10ac6255a91dc68b0ba148de34d9233a37a0b0a918c2691f5948b61028524a457026c2d080e701ca026c5a2522786e21a72912c0e5005a08ba911c44d09fd487e8b18682a43b1c2423d52198b8a1a0a90bcfdd1f9e06347b05215858a1c743f7864ea413006c0169160a403025c7ca82708e671b8c39951ff8abe211a8fec2ad058947de09481a8a3eb190c24c51f39fb206347ad51ef8c460cfc8b451e1a3321962468c7e70e5e196244bc8d10406082444b48d191a221f28d7c623235d477e282851ea35f4b748d5c56d0c9920be41791a986624622468c20511a1464e2b1851e9cf7118423e483d813602648be482f9cf620ba40cc819105604c441e4e7b903220c4015801b027a03940718357067e39ea8c8c47d058a463e38e878ca313025c04c81a6a2fb119426745378a6e187a8bbc69f0d5217a28b0c21504f1416638087469fbf1a7c371851c9a5310c46944f95803600b410a4e7d9ab6164273dc097013239f473d8fdf031e3e5273ece7d20b140b62d986bc9d031c747404fd18d561fba7d3c2af23893e2626984ba9f0b026c04c8ea188d6133a74ec03b00f64bc43b34e97812e0264748c675034d3a3601580e302b5161631f85849d1306440c58f889d0f36fc23d4e859f7206348454e818fde193273ecfd103223e1273dc18b031a3d8a73bc18f1f3939c690b814a960f2c44583838915f539ae049827f258539a60f982309ccb370c19980b887df10c41b883b915ca0fba347c06903c61a3a730c43506e214bc1dc4e5d8a5e0eda72dc0fd02063aaa72bc6370d0537ae2d88dea8da71b4c3f24e5588c212ea729c06f0935393e28285229c9b02648d34e4986e210c41e28d119a220ec2366c5a50b7a0ff2256c4ad0d9a1ae2723c6890c7e0be42c24e3f83ca40b271ec27f05023e9a71cc05d02850fae2c583ea8ff7012c3fd4e2d852608ba715c3c908f212a2179c3c908f20bcc03d4e25821e044c7ab42f385e604da711c6930d61387e3ac835c9c37019c9194e1780c2085270ac061006d384e0f2826725d5383e28886450c3d383607080df0bb9093613f82a9049a4baa704c27f03ca098412b4e058362494c0a84e03866a0c7a700c70d101a1e7438085c70b1e37f62f986808eb746f43ad4df586860adc18f4df3816a06aa56acdf315aa158c5eb4df38ada157c5684deb8a06147a6f3c5331bc31b6c3d94ddf8d1619da0a3c11702fd05060a3801d0281376e2d887f49baf119439f4dd38e02164a6e7c465090d373608384589b9715e43014dc7858e17ec29143ad8c521a7a1d1c3a300420eb26e1c10701753706156871d058536fe38486bc9b7b1a246ddc4dd09f536e623284889b6f16ac69e4db58f0a1ed428e85f908f5164e2d485929b671194245431386760c4a6d8c5b30d3536b62d98d529b5705ec0d44da98c8e12726d3c2ad067a0b426d2c69f0e0216526d0c4630911367e1fb8cf49b3b1d146cdd1bd257d164e2e385929b330cd41904d9587ee13226c9c6dd0ef5363e3d484f09b1705ec2654d8789a612f26c2c79b0f0e11f26c1c6310c9d) (ReplayFast.packedGroup 6 0x2a32764c0ed01b6108422b4ead80e23aae32185489c7b0b343b54a6f94de01e2676c23f103922762e5833d1cad21d638e82c890d71874308849c80130024409c4d11ca51f8e32691d505891b063948e1b0d5e000c03c44b78d1a13ea1a6c34d22720f3489d434d87920f2c8a741ed87820f1c1e2914483430f141e39158801306840f68ec910d613fc0f68ec903421b0400483c5078201c4037834d2122443c82190e501fe06c43b5823f050233b4165930d225511760f48792869b07b476481a10d820f14004807100de009c1a6903b1b4608fc819845d1d5a3dec134887488bb009400c8e3c869b07b40d086c1078a11740388027020212dc8408da3036242a401f824500f21ad436481db03be0d641ad90e1069a0cac18c8ead20ca06347d5434d81d603a40389291069a419416587c2896f068436083c503da3aac20384151026107c12f87e3096e02547e14813834208fc0f6881311393ac639985249027204c7584eab87763aaa44ec23f10e91f8e140823f078a009c2038415096e3e747e18da308621e047d144b7847e105e080803b0fc6029a004c3bb07820f1420b886b0012227220bd01f1ccd00261e283c100120eec07680db00e201bc031867719ce410c872841702020a048488457227e06c4203842108623efc25b9104913b0f141e383c10776456498c91408d8307b40d0889d1fa60eec3604ebb850e49c244ec1a1113a07b484a80ff00e243ac22e80271d764c546d190be9d7701bc8239095036203fc03890eb01d603a435a86c903be0d643b5835b05960d54896489d83da06841dd889d0d824452755c0ed01b6115a673c0ed01b64052454c23b19cd22760d083c91d9207b4435845d07762274847806f208206c407f8e5f00e2438c06d80ed08ae00243b5823f05960b3489488a906b20d7c0ef86770dfa10843488a6d1f7922a603890e30502397c06d80ed08ae101c00480eb01d2018c1a687c1227a22a433b8417084244d47de8435220612de01d84b691530cac75688a92206098c7de489d81b60eec07684571d9207b40d0886b0012009c80f8da3083a19dc409889d1d560ccc43a8eb18542220a755c1ed004a006409e489d847e4292435c3bb01da036c038806f00c6009c080886b07820f1444e823f1522450c8ab904f1b46115c862909d080e107c01f81b11d563f12548c68d01d603a403784f72132412c3b582cb059a0d54897489da1ee13dc879486b80e2227443590ed09ee3f8244ed11709ee444a435c281047e3ac408086890d1a227484a886b0ed522761e68a910d12396c44e4eb180de412427b9044834307b40d0806d0eea0eec3608f4c9cb71b4c96746c1a5c64b9a0d0cec91ca601c403684f703423cac7878f31078616144298631259e128c3f2883b22c64c6c340852f109106861dd80ed01b6115c76481ed1ca611743608e5b03413aae14081e304d23aaa756c0db00323e62755c14d014e0ebc35f929f0441396e0368d211a2e0ef468941a1a592101c27b8351077601bc036806303423d1c76f8ef71e123cfc0d8804d1cb619dc20b84211e923af42188eab01f64c740a64e5b80da3c240388f1b004a006411c881311060a8443a8e3d866604f2409c02500323c620d0d2c909ee0d4403681a11e0601c40368f15047220720d0c3bb00e201bc03683bd07863c4c76c8ef31e023d040f181b1034219dc20b84211e7615e475b80950862149c07d86c384724af20d0c06d00de3b640d88f010afa1b0c0c481a11d6e03ec98e804519fd1b0e012801925fe0512360c45d03da3b242038415083e10741dd901f0d824c0c97f83028d830d4436186c086a301bc1a846c3804e371c8e146c186b21b04197827a8d833ac40368e5b00de018c4098e3d1d561b047818ed31dda3c140d88ead08624882360c07100de01b402280a70d821b0c364872b055208e47778ed51d5b06c40ef4eab80e201b4140827f1e1938f60368e5b00e201bc0318eb91d563ab475d8eaf1d4e38f40d88239086247ea758c06d263a3ab41308eb0915322a41518874a63f3a048fe531d84c609a477d5319a6064b8e98d92ff0ae9407e01480190c5a0ea280ac41d08ad12de131814c819f033c25b441781da036c20b8456a02317dc162500b8fce1cbc8fe4fe180e243a27e9d14b079a4532764c45d108107b60f6901100da07b476590150776416c80983c920163f8401480191b4213741d292e3083e3f4c0d18ec91ecd07b61dd81ed07820f1480f52e381da03a406d802523c6060419682f50355407e6d09303201d3b260c6881483db01b40f683bd1d920eec7a7cda1260507b60368ecc83d707b40f585fe91b31db492e91a324c6002c94e445d89da11741dd80ed01b601b446c845b1e893c66198813c91b311741dd80ed01b6116c46c495b8c32183424c48d9a5e203b4075807100da3c647a584a5263a256c29785df1e9d152e26284ea88bb407c2a788d9078a11742a548e78a0614722a5c8d9078a152c1dd92f101da036c038802708b643cc6d190c30476227246cd2f1263e4c64252849f12b624ec97d88d90c5e191c47391fd25c61cb298cc3bb26314c7e1dd92f126324c76252849f12764c6e32192faa63303b406d931aa03f0eec07680db203e4c641e6931b88b6452a98cc3bb01da036c22d914ca03f0f141e383bb01da036c22d91588a97)) (q (ReplayFast.packedGroup 6 0x157c4114fa3a016457a7cec5930b8e1c0440586829f3346f41624f878c46189c5e24e578b96395a7bdc1ff05913d3e2af8f498d661f9c9674e0580ce381264dc49f0942326a7a3c5b10c6246ba6adc5930b52356a6a8cd510b25247e004891e9e5718947954edf8ac23b7a7a1c1d503253d0608b81449e774afc8c54f2b8b563caa79cc47d0bfa0b12795c5051b493c6e3188d4c9e334b743284f158942272a789c5b10b522f52537c0ff14dd33fe07d8cfe900706d4401477783721dda17ac55105e903b62a980ec9e13023c9574f0581fe076a3d6c1bd0f59379e2d88de695f316ac57c494f812e253a1a6c0691e1107b60f6834c9de7171c9324ee983764aa276fc5ab24d13b4e316926e9c0316a47004e5d887239723bfc2890efd3b460a492c68efb10d43be477980761de2686c62322d107e60fc8d0c8a97071c2a54ec9838e0ad2727c5ab1c9d37ae2a88dea9d6f0cf48e64ea9839a1f02732c1071cc933ee08e8cfa8ecf03e43b34e778cbe19840c280330cba48140788ce3038a008a261c1c70985161634485848b07071c2c14e6b8baa0ffc232837909151a8629786a09aa717e425f4d3d8c3a469a3e4c0910126355a208c4110f92169c6a986e50c52169c34f488d841209aa43bc1f3045d1f263e486290b4e24ac2de89531ab6025404985928f93169c73588770b7e17044978d3d0a0a1f243a88de7111939ae2d38093011e082413587130c52198a43bc5a7115a16f445f8d3d0a0a1f243a888771bcf081c8c94411882223242e08de68823233c2d38095011e10443bd86dd1a7a235c2df8de791460a7c43d4d118fd24b3a524ca490002003c6884d89822a00740198da10751343616b823299ef07cc1194ced8c361522366c6cd0b3d339e08086a0993f0db41da4c9d84c2093a350d3090d412c0622381cd09d52be61c68e4e954316a42d985b1195d0e961d28e7720bd15be2b0856e8ab315842ac856b19b12a462e585c719391dd63ba85570ada2c023bacb050ab6327a0d0c1a10ee9290e7a681a183423f4a51ac56f193615b457f456f8ade15ac58f4a33871a0e2c57c44c3824a130a4a7c06d020a2a8249ac1e3051a087a420c1051a1920fe23284ca828f071c0a3483b8c3e0dec41bc513006d208e31891eb0d0120561ab83550652469a409c125098e478a2a5c4430a95204608e920a8fdb1fb44088a43040e2932408c203040a29623f6ca33147a082451a46fb822a0b640ad45db8c8615122ecc5d901e6176a18cc5cb0d06202439e8753059e17ec29942f58a0637ac2e58de6851f4bf40b841a38b6e1472076c6330a0649dc32640298a5e0a3a004c06f00e200a418c800901da0f14676903a81db01bc036812907763b7c1de8edd1db2339c17a8ea70346394c037806d19ee10148c18ed125920644769881504d20ccc41140eb81da03ac2ee46c388c211ea347c7ed0e2213d2286c68122ca193a27bc1e30d850c260948da0856b13140c0425583623b220f5d2eb0e2e39aa031c0fb0df500a627b831900520f14031807121e6204c8ab84ff06320f14548406389ee00240148319078200f41e2810f025201c40318811102609546d084dd107620fc313846108f61e0c3cb84b9097610c41b881b7253a1b6437092410d261dc41dc86370a1a07ac2ff9081056a0c221d2c19103163e2a12ac3bb06320f141e080090252450c1d282f50632002401e83c500e243dc7e29153011e0dc412a86af0d1e4b2486244f7877603b406d845b001200a418c83c1078a04a41dd9141260601bc24d80ed01d236e42754029863220dc1de806d0052362479e4029801220dc0148318834736849788935093e128c4a74029877a043c1dd806f00da126c1a8884109ee13740d18ef303624a7436c86e1249e4a0c3b886fd00523ada0d1d01f05ea339c98781a29083210497884a510a5068e094806d1d52068c40a4eb7877a0eec07680eb00e201b47898eb7109214bc2ef8f429d6f03b406d806d0a4e0ee422b800706e2101c7828f3b08323ada014c06f09360ef41dd80e900da00a400c80c7075e212498d86431076126424f81db0312062c2c183a91dd120de004810f063204a41dd806d1dee06c478a83af08623d2c424929d1e924c6c36c83a510764a0c79f8387009620dc78284191d793c56036800910223bdc0d8807100da3c6c08782811d93040c70d4d8980120eec0948f4e85eb03b406d82f4927706c43f0c10f253913660df929c874b00a400c841522f636e41d243cb8796397a18cc93b063201c4676907e86bf16c43314319863224ec004807100de43a4822810f0fc2095218cc0eb01d201bc78a81b1035e06cc81e9027207e13641af831906a5136678a81b100de06d48248d89001201b426c81290776416c8c18f191d9206ac40a4f15877603b406d845b1276002478a86fd0d2201c4037825520721f2e08787ca9e2b13b449d800901fe03a401281db03be06240c88f151f0e05fc78c831906b63eea78cc00912763c540c883bb1e32339c7de83c91f813c666a4806d09b2460c7294f158316062407480db004a006405c841f08323c5467a81809e2b41bc1e49070927701b4004893b1e8d3c160c88f049e13024c0f486929e0b03ec052493b927611d403684791e720eec981493b8252368441d4935926a129449d4f0188120292546c04301f6) (q (ReplayFast.packedGroup 6 0x379c55d4e038542316e4d089f9272e0cb45bc918913e6134c9788c5b0c4a171c62ec4d30d661fd440387970d0e3e2419a922098b72de462d8bad18e6082458a8ce918ba0e142b0919c98b7189431f862b065a171c9d08b1508c633a46d0813902760e64908883b1c064e7c5cf8c5b0aa247ea9d0cb4d0ac62bb29cfc5610bd12de62d48b78a73b0e1429151f7841247da9cdc5050b214e66314927d0bee47129cbc32d02f64e5c6bb846b09ce133c8d383ff057e00841bc81a519d2050a9cbc17b065a3e1423584cf25e20fcc8d392110162069a9cac20513014e4e39991dea603082498091de95f715842b18afaa7230e2c2b0846124391d6e3ad82c4a71f0874299538d865a469a825c4812096499a9c5c209246d4dc69b88e54a7130e146745387936245a44ec517d82f645f2657cbff16b232bc5d95385871649c29c1c20908fd3f061f1838d1f8205748d34b4d98de2e8c5a6862523f54e063129116a337189c8cd8af8a6ff06940d380570285459e8b3864e870711b41c15219a2c648629bec6231e354dee22185d4a6f311b430f5377887a17529bad2070ed14dce3cb84baa6e31e6c3c386c296734d5459c536f80b606a29b6c5c720dd380e3e991631c061a1a9b5c5c70c721a029b4c6390b8e1eda9b3c44307fd4d0626985c7268105ae15691c4802f05ac3748016a2eb45d472a4f8988c23e229b2c4a1094627fa9b1c5c722ed0c6631c8318999333242308cbea6c32894502849f142d20d60048834a6bf484418f535d8132038c072935b86aa0c8a9acc4d317914d5e31186b2a6ab171c31c87aaa6a70cb40d253518c463c629a7c09906454d360bb91a6a4230af415f8036a38b18a48e250a58baa429424e50e9a1d210aa09bc1372422076a8b5c7f50f2e45aa9a5c37907fd4d263189214a68f0f8c98a534587c63bca9a1c5f5066a488425d4b5d8b522d729a0d1e7262d425622f85fd21294cfe15582c2a67b080c161533b87c61a7c3fa870122c60c7c19a93369ef704a47bd5339839a0c8a98ac7f50f2e134c6c3925702ba17d498a927ca12b425424544bf82ba12fa99bc5c70b1e17cc34151f78c521a6c34f91bd05320b1c135809d23ed4cd610191649b7f18d46df483b8cc200dc15e883aa66708248ce4a03894a280a998cb7916ea334c997c2090abe4cb63188ee2a6570de4201517188c63f8264cc55f0ad632625bcc5b50b622de2771d2cf22e21f9c2fd8ee2a653134c93e4caf841232ba993c20926194c96104820715794c8e5b8916918254c868de926ca63f0824954531b8412081c5624f998c463e626a6c6231a992ba62b28ae8a633082455d52d782524b5a98ac33506454c3e30d831ea61b1a6c8de8751058e4b242914ab180ea2ac2985c129032d4c2623284871b724c0e1bc92fd80be0e9a7cccdbf0d3617dc7cc52e7870a04a497052e384062c62970d1c71c9d4b76321883aa5930e14094848aa3a31bd48e852c786920c7a95ec1d524a14abe23292ad80c201742454d99a3ae05746cc52a98c5232ba948c32901ea0d1c18f528b856e0c9a83fd07f09254876933921d0f754a2633092aca4ef081c23f527188c23a1a937c2ad1aff1f7c6bf5269840a45c2932c4a1238541060ea90409feb3f9c7fa852f1fd948860ae8322a3f7082488b51eb8c0218142a24b1184062c428eac2051595471e39982c8a38718c46df4e878c4e3a1a8dfc10f04a946be16482c50bfa17dc240851b0c99464e0ea89c2a27318cc89c5191894236fa8b4c20922cb0ab4161487590ea198a6e0c3291bbd32be6e0866296bb32bc2dc85b716b932be5bc85bb195d457e25081311e71456602c80b8a2af07543e25153867a1f128a7c733058d44fe3dd87bd0e3a1c2489f82c6a28b128479cd1911e71410619e9040a2871bdc195832502ba065404e8276a27f17f4240513d8c66157498f513b82ba35c289cc5530c9944d62db80ec9b7f18a46a644839b7e120a897c661056e383a896cbd50ace2b4a895c3d700aa0f72894c31f038a060288bc5050b5644568cd851ea21f02cc13b51058a0a16ac94551038c86187a6b5c6611ad543de21e845aa1e74afc16282ad17cd43b60ea8a22a1d7026c234848709120de409c8036a1d3338c21e842ca1cb288c871c4a5140143862fa868492f707544bd4d79874235e26a2c7450c623512862c32f1bbd42fe311862517ad248e0048922920b0024482492180122482852c0f102b540fe2d8903ea13b00cc0108142a12b04a4162508f8c561a2433b507f8c321512837c639067a1a0a82dc6430925413e321854c9f4f18a47d3504b8e121eea7e2d2bf1b4b47549674d539aa617b42f78595251212fa6a9c7f51b4a1e5c6a94d478c6212846a38fc4a093155c80a8d119a222022823c6190c1a124a822c1c3023a060279cc64f0fce1cbc3c28f38a0874c2c32850418d4e47f281fc55f1e314046359869b0fce46f4808864ca07b4a94671503ba37e120281ccdbf090140ce2d48da4a04f483480fc7d50bd1405631b92e0a01737ac11c85329fc318fc2494fd386fe00cc31586610c7e127495282b702b53f1623092569f8700dc15f8a4388de187a0d0c1a114853f062308d3b237e11ea7dfc61909393ef6098896a9f77134c72d40758ace01d27d5c0210429377e3158dde9aaf355c8e386588da71b4c32748238b8e) (ReplayFast.packedGroup 6 0x192e8758bbd13520aac32588231659192e28286250c62192c5668acb08c235fa852d37b214943ae4d482bd0c221874196817b1aee133c273931b157a04ec97d90eaa6374cf44d44ab18a0a16ac3188ab09c0718c470153158b5636fa986cb8f091148862d59220a5cf129497d8489090e26ec09d9269872e00da735c6252715335e28285ab196f18949934bbd843226a4155861d0bfe2ef498d85050b5618949864bbd8bfe272a55ec48b0352106c73549a98bfe26a45de8abd17c74cc466b4abd935226ac55e84630b56336c5de4b758c86187c41bc511106d2af65de89a9157a2dd410485b9043218c4771856716352af65f185050b5608645de89a90c6201d465b8abd18f716ac31282090d3646f43a88c7a996f01d45874be3977a08642d591c2977b26a45e889a9165e2ef43188b7796ee2b3a5dec9a90bfe2f4a4d4c32d17c626a465b8bbd09a626c431886250b72082493e869b0d7a0cd48de870d06420b0c0ae91f78bfa12ea62ec12918b945ce6df8b3e9b3336643274e0396ee2b2a6ccc7e70fca1e648b18d990975192e2d582050c95208e269882296ef14142d58b76996f27245dec5ab13520cb47014b618c4a40fa369c6310da526a61968b61234e05ec8b989a908c608246d0848725ce287a5b0cbe326462ef45b086310b72499425091f7196d49962dc92218c4a3c6a8fbc50500ea2c325dec625165a2ef42dc84a11e352d865b78b610b5649928b9d3231381336e312820919921a6a5f1cbe30bfe48dc196862515f31af43868af899931d448de82c9058604a42fd939d091531761c2848c97c717fc19691a702f628825bbc56724d108662ff832d16ee33545bd8cc319b616bc3138be30c3a0aac15b8c1f0c721acc4038c871996118498a821918b9321e60f8cdb1b1613449b54be396ee17fc66a8cc319b62dec2d7832d2646321c6654b778bfe48dc5f18b7717a6332410482b725523062664d1730bfe2f8c5e98cd70a0a48dc312932319921a6c6108df5183145ce2ff8be316ee0a846424c21855a18e43aa4be38bfe26cc99f85ff17c648dc31286630e3a4d0c15582b71842488431287f50f2e3e240ae8461065a14148b9931518ba18e42c591f717214d0e2ff8be3246e4cfc31287f50f2e4e340ae8f891441466e8cd820917954cfe991933d82f60cb415f937ea64705ec9c652ff8b8e158c8b7526f88da383a91bc5b90b562df25f1c5ff198a2dac65f832d17c6380c65c4be38bfe2f14196817b16d208245b592a917c6303a919c61b0bb548b66f38ac498432f6c8b48c20a44316e43128bcb23324c8a90fc2a11919463e3cb8e54a2df16e431287f5222e1b74130939a83d709fc0f5464b8ace192a641c63524dd31ee7278c1788f20b225b5c5b90b562d9a325c64b22de477a5b1d18f0901274e9b9872c8bff274c2ff8cd316e616bc5b18df5182a2f3431482ad0d3646f499e8b1896c7274c2ff8c7f05422dca3e9d21f0fa517fe4e985ff17a22d8c6fa8c1716ea08242dc82ad0c4a48da5b1c9d30bfe320c1508b749677171c88245ffa72e141431289d3245a37d463d9233165e2dac59d8b630c720ab423085ff0f664882919c9c30d1618949cf91faa45b274c9198b2f0a0a16ac312922ca467274c1508625174e47ec2b18af0a45b1a7c37192219bce2af26fec32d26992aee05881aa93a7274c55d8a28971f04a48e24abb93a62aec6fa868b0c564cfc9a18c7b171e37f263dc68b0c564bfc93a8c7b0b852e3e31486b3100e0cb450d84d3190e4dac6054ad3868a0c8a4e9cabb1bea1a2c315934315a6274c99f86251bea1a6c8de938693a716ac312832d0d36380c98c9233055a274a569d3430c4a2aec31f8df50d1618ac19693a117924d645998b8f267e18e434f927d0dc60cd49108bc319d2180c1c2854f245a2b4a910c7f50f2e48847c453a18b564d0c55d832d1c061a2c59693a1040a2b329d0c625222e4e7e2a78760a6872aec6fa832d02f635dc23584e9234e0afc0ad8c5aa633081c98c533f8b4e4a2274bc15d034937f6598829f15a131ee31592890c7e2c542318ce91af2180c6d083990af204e474b883a97ab081c5ea4c618b96431a5a7cacd0c7208145a74c5b8c7e12625eac639169f171c2b1868124f2477a55dc32d272e316c5ae8abb169e31842698dfd268a2f5431486b30fea201c3cb8eb718f630726fec4d3177218a435987f5100e1e5c75b8c0318f70adc57c45919bfa1642630c2a116d92d3e1968c8918c631dc9a3862917512aee62d8b5d065a2aec70189b10c4a198c3fa871d0f2e2724104933f15f3134c18f91a7066a057493e85f58bea12ea55dd39718b62be45ae862505422aea57ccb5d15f20cb470189f895f318945ae8c6118f62e945a782090d3e1b8c7278af9070a33a46354c878b8e317262dd397065a2de462d9189190e44be15089ac990f18fc315832d191231dc4878ba909a6171c31486b318ba201c637936b202a118c6748da1027204ec5fb8c87225e20ea62ec62718b9380e31286b30fea201c3cb934298b7380c62d8625065a2de435987f5100e1e5c9a184d3065a2de43598807202a3adc3fa879725e246249cf8a151f1205749c682b713b14e7e31f862b08c633a46d0813902760e6441d8a2ca687134c2e3868726861a02701c62516f24e5c7018abb965a2dbc282869f0dc6)))) (q (q (ReplayFast.packedGroup 6 0x171c89245af865a1874243873f1af20e64491935d2421163600b832d0cc2423c2e1868903e21076674841d09fd13f659a85ff1769138690f8b7c89bf42cc860858b218d113e5658b5e87af134475b41f196c20f5c2279237056e18241558625002e0cb433084fd0b8619dc34684df0962161c2309271071a32cc602850503e1137e00b868d056e1874196817b1b16133c27084df07fe069c9ad802101be02ea27ed237056e0aac00b8ab109fa1a3425892230b1a235c667458da46e005c558868d2446280a258d2370c4a33146078cb90a0a07c42e386250d66441440384b126d513f600b8ab1246e0adc3048625065a198423f858708c249c435e838507161c24386847d025206940d5815d097634ec26883df09fa19b4212844d16b6208c150884689fb19dc21084fc8b0f31f41508b7088ff48dc5b48bc5263e303a227c017065a198484785c3002e0cb4330908f0d120afc558844f0b1a13fc27d815d084213440d58129142a16bc50f444f802e0adc34486110c06153c558832d0cc2423c2d382bf0556163427384ff09f6057421084d1035604a42278587260211fa2c3c5871671113e55c8abd08c2192c2274abd965a2d3c5c44ab9a6aa2e1a2c3c20905862bec9c9444f8b0e2ca21ebc625002e0f5c2278ab115722af46598ccf071a1b0c3c38b5d0d352af600b83d7089e2ac455c8acd0d1a2d7431284fb09a24e340ae917515792b3600b8ab116ba0cb455e8fc116be0a846344acb840a2c2a55ecb712336329a55cc3d7089e005c5ae8cc5194a2ac465c8625065a4cea558c4dd1aed113e00b832d0cc2170c84743d7889e0f5c51848d7a70a32821ebc3d7264648dc00b88bd11ae1134501c8d508c2161c4d4cb5b25fe2c1246bc64f002d22f645e801691ab171c327844d192a3b7c2b088bf8f6a407a45ecb690b8e193c2268c930ac245ba327c68d09fd0f5e91b8625002e4c8c32783d7199e118434d87f524e21e1c3cb838b08fa3284094844d26a611840ae84bb09a213e21ebc505246e18941eb8851966a1a7c371922c87af4c8c3279237002e0a841eb484d89f213fc271866d0cd640f421443d78c4a31f45d7884708c211348fd8e870a9e0e141eb484798fa4e4462f4827a5fe2bda327cc7505462c4a2ffc5610b8e45ba227cdfd065a393400b8661211e1a242ff84fb09fe138c22784210356050c00c9291068a0c7a2ffc0170cc20cb45bc908f264617fc3278827089a10840d58129108e2d6459992771585211e15089f8904f005c3c1c68909fd193e00b82110cc20cb4344863f0c06153c5bc908f104e1134210841d09f6069c0d584d102ba04a4327847f88fe11843c1447f965a2d5c98c847e8c9f192c327884d0716211a426d1b52179211e1518afc8c971184325482789fe005a411c6251d0e0e2c65747899c8e005a3c1d21d08fa0e2c3c1937316ad193e5d2938318ad192e90e847d07161e243c186e30f2e477c25d8209176117fe2ff8c7305422d9a2ffc0170d1218fc301854f169a17fc1518ab88bff189488b91fb23a916be2308d850975164619681732671142631e85088b1b0cb49bf45878716158490e45098d12476a273c689244511268f3906e80eb113c22480f4802f005c51180171452139c308861d00ea005c284858721c6368424392fb108e04ec1cb92108b0f2de49be80748a13139c5bc82b7055601d431180170b1a142425093411969142628485af09a611842c3458da67a139a2c3c6310c46193c6a387e70fca48343ef91630b1a161c2c845af978236fc605450996da16bc6088dbf178d139e03a8017065a139c99185090c464df48718a1b162a4d1c50345098b5e26b2273c075002e0cb499184e70b5e2d945b684a108c218c42698d9889cf4df41c7c4a114210866156930c80eb005c2ff8b7b17ae18a42d780750c3a0aac15b8c1f0432332c26993688433005c2ff8219065a05ec6c58c87099e139c40392d7157901d600b85ff16f62f5c31485af065a4c8c57c8cca802f005c03a8bd10bfe2f8a03ac01713520aac30e80750912121c0948385071e2ac44d5438f802e270a03ac38f00ea005c4d482b70a12005c4d545098b5631ec98f8c08871f086400b89a9056e2cbc5c5863516ed01d69108218802f26a430e85ff00ea005c1c78489090e04ec5188a03072e21344289210871f26a403a838f0a120adc1558b790c4a198c38e82c3041245ca284c38f002e01d44d4861d0bfe48dc66d8b7c871f01d431285ff17b62ccc2dc8f1a802f01d44d482b70432005c2508bc316d6303498f8b66802f26a415b821900ea18c43128189060a192c98d926516de22fc45e8b67167e11842698c830c9e141c28487e70fca1e143cc91630d8611f47c491d7071e04bc00b464b9352086403a8631055618940c4830511ae23545998bc30b724c6c5e4935908c244b432887e70fca1e143cc87df1b6a458c23e8f890a0e14241c791d70222005e0dc801680eb26a415b82bf057a1844155861d177a192c03a8823094a4bec2448487025204ec1c28ab1104e49a44d14ab18412453c727482399ae2ac203ac64b177a14142d5882309422b2c318807515712b2e2d5932e9047192c5de89a9056e0aac4118ab1a62a2ac2411c5ab1cd5192e5de89a9057e0af4308861d0c96208c41592e6904748845de464b977a192c2508e031655) (ReplayFast.packedGroup 6 0x409c2c74da9a32a124a6ccc4191b99361634486029aff14bc295911899cf0a046734d6780ca47b26a3d1dd046534b604b827110f1346601e8111031603fc0b68bb500f51f860df87e09a2310dc95c4183821201b40e681829a0f10c41b883b099b704440d7816c999b0f242048ccc99af13bc0da8f04999f047476442f3807a0bca665c36d077a11e41c84cc5820e10f420c80b900420ff2652cca50eb132e62878934996f0abc9a44cb38dea3d0a657d1c9257d329e31f891a8b3b0f7c2ce4ca58e86324a64cc13123f9324e1578310990f0acc1674c8381fe07646b7807a98f7388c03e4c7385660cdc1674c6186560c7a62bc503100e20243da8753201530ce98789358b7e167a041c1e3010624d217ac63705e9307e05a8d06982f16ac933494f839a253a608c32b0fe130362de9260980b18a485f4b598cc22d625ffc62323952ff6034931297e306cc68c48d980ce23623cfc52f0f3e00a25f1c70b0d6a01e400282208907189c2414be180a2021a5edc131257d1bc637892be97af359c326475b8eb62cfa5eac4d323992f46055827a979301540444bc782ae256a5e2c15709312be65668af8824f183c30881269787184424c4bbd820a02ea5dad2410d612ece2a1861e97630cc40d54bad89a213ea5d2c33b13992e1e0d581a7022e38e25c1c64726f12df626e8d7096ef0abc5b54b718bee1a12521c64314852dbe33781aa96db48c48564b5d81362d725b5c33b0621033e067845496d30c0c177458782f2161a5b3c46b23492d8685b82691f712d7e0e291e286a30d440d381ab01322d6408b8d5d00be008c5aec379006d2d6e2c5825696b300d4018865f23c648a40788b5799ca008a5a9c37f07f91a9e35382c28fbf3cc411f90d889671d0c3ef84b306212d3e3148f86969b18e46d34b3f86760d7259dd367099d2ce60898254966f05d42654b33812a10d48df4abd8c8a2b3430f48d591aa2af2596c03d00f52cae0d88e1a95732ae477e823f21412ca60e6849a95fb037c06e835295f742dc130910095f3191c5214acd85722b323eec05b0fb92b3615d80369113002444449ff93fa12844ff4acb8c62459a286c6310a192b2623284cf033636e255ecc33067e2ff255cc24504723c3a558cf33047e4372524c64708de0aec30f4a1588d200dc09c848894070abc82149b1816a10a218ac629062926a62508be0917b41bc45e868292470b041bd492180d6292248fc05f0285235e613833f17e1235619e88bd86762fb2428c1591b51213663e84d31909209e39e88088233046408d861e90470abc1568be48f1323449674751822e069a325c61f023e12622ffc33b1cad164605581a68b0f11cc26544fd8482092c78744e19a224c5a26fd2130df112c61a28b52883b16fc32e8dc686cf0ccc055827683e30d9c6fa801703e20d9c34684ff16f2113420e84b109c218c464c84fd09462f0c26f8b6689fb2d645ff931f1765138600b868d09f6164426884ff089a10748d4832d09c215942518ab9123e01d41a2831f05564c0459c44e1802e1a3427d8ab109a213fc226841d065a161c18f82ab0c124a2421081a703560574094855f09c24c0427e45878abe161a2c6c5c70f55161e19a8e5a89630d9c25880170d1a13ec2c884ff089a46a4196892100ea0d141b244b1802e0d9c34684fb156213fc5bc84d1089a107419685870b1a0aac30484b1251223542108461034e06ac4d4815d02520e2c81d84ba8b1b005c558832d234e22f40ae88d508c226a425d879b0ea23b7a2c3c0170d1a13ec558859109a213fc226841d23520cb4330908f0c7e108430181a70356153c0ae81770252050c00c8075068a0c7c15584e1260226745ea897e89fb4d5459b44e18a0a189455e8ab908c212ec825879b07161d5431c8b8286cf0d9c27e84e1065a0adc72680170cc2368432391a725f6192a27ec4fd13622de423f801703e20d9c5bc864709fa28541508625175a323410486890c06153c34d919d237a305a27ecb7908fe14141b38b790c4a005c27e88510c8e1a24301854f0c4a4d8a27ec3670c8e005c27e82a1104d13f631286890c06153c8fd82a125fe2b22270c2b726450fc62148d2d07e246521b3c36716f211fe3128f4e8893269c25189a286cf2de4312878909c20d9c5aa844916810d9e2708505002e11fc1b384fd0b0e0ab42318cb68b0f17fc600447f89c214143128017156211fc2c6858708c21a6c61082a117f916365d78b910893171c22443679bae16320f8c017065a19840f8862d06ce1a3433b88230b85211e75882c2904707c41b3841d8cc2005c316832d0d1a107433b45af8932311c249436786ce18945bc85af1e31192e0b9819b258e208a2d7c55f06cd16361cd844d0e7e119c27f866d084a465427c44df84123b8a227c17b099d0d9e0f8862d002e0cb43308b790b1a16bc15b8e4d1bfa36842318ab10c8e04ec24391a725f60dec41d817303360d9c2ec831f0692208c201844f16fa2f6c66e820918c1113e31284df0c96113c104933b16e1208e03a884c8b5f16340f88017065a13842d78da108c62ac4094813b0272121c17e88230c220af48528217223a42dc22783e30b0d208e1c284e116f21894325858725c2113c1f18b3a8c972f2c99d8bba8b5f1384316832d0cc216bc7268dfd1b42118c58a813b090e0bf449192dd0bb2)) (q (ReplayFast.packedGroup 6 0x85c072895111a622ec10482311132090477c409f87ba3ae407280e3013e14b44a8895d11ca028411b89590b560fa425383550d164e7a253c8d324424c7c45d43e981ca038c1ab83e8846f026c2d0866d273d028607280e70bbd027e07280e70bbe0394016823701363c5c21880971d5e02647738f0d00d6038c2e88f1d0a5225642d085a50b7e16f430d88bb125a205425380a1013e1ddc78844a781323b9c071802b0226056c76a43e99d1a0394016823701ce15fc2f083e9094e174429688e5067e23f22e8cf0d0b163c72253cf1f0b163cda1f4c0e5005a08dc04d8f351db63c5c82b82cd11c90f7607280e3013220c41ee86110c8a20521eec5d107ba0fa40a4854f094e3efc2a244a78a9e183c41880e5005a459c253460f81ce039468145d19062026c04c854f099e183c30c861d0a8a1524253cf0301ce039404d854f168a19b42e8923c87d30fa47c283dd894e039c071854f09d6231c32192f512ae0f7449944a790623ae407380e501c6025c017801b0132153c2478f8509d6231c276895707ba24cc23a84871b420e9c97c83bb094e3af477b8eeb215a06345f98870894f026c253878f2472341c7964925831a076a1eec54f0ac2249422683dc926724fc4ab8eb9005e006c2a783ab12660f6c1c6892507863cfa1f4c3e90a9e20c4071802b02b6039c072864505d2340a1f4c5271d72026c04c8ecf1dc23b6c25a843706e20fa4770809b1db6026476784b51dba34b479089489a5b026c76d80971d4e039c06c802f0036101c2048ed9074e142422c4831906248f2463c0e701c639ac27548318a9e20c431e80e701ca4894681483181324a2c2a7923b1a5a20c4443c01b005a085404c833b1226231c44382071dc934b600d802d042a025c75a8f1f1dfe099c69682471dfd3b96772830b1df548a604c921ca443026490fc32b0645487619483229e43026c04c84cc9e070394071809905b6205275cc097003600b410a8f0304e2025c75c8f2104ce091c43c4f87899e3e1c26440ad815a0cac906c5c104f13f462b38fd0a3f70ccc1b2473f8e7e0e6c23390e8a3db0cac9af4ca58676329459f4e81936a27440988966829f043c0a7422383c608ec1114bcd8c6a3a048b24b2f959e2f341028b2ea3cf4c949718b72a3bf081c52044138b6e104c92d8524a3b717ec16151cb8c5615da813d02700f53d1e315857c9d2f48e43c74477a32a11dc31589cb0c5a285c23c8a2b1332081c8cf462193023d1c4e24477a32a11dc31091ca88ef465409486730c5a4a1c50884770942288c96787e70f32475426884dd14363a5c25d51d58c02181c24951cb8c6216c496f51c982de341a8dfc1e3236b0a0411051b382de01fa8d2c4ed08b134d620d83aa99ab107c69a4cc389ca13ea5ebc63517ad326e6618c9b19a9325e25191a49923325c64d8c90a34b129465d519b939608245155195a32a466c2af8992a33746543158998a32b158c315856d145545d63158b1c9997012c66551738a1e167a8b7c2070f11130631d938e86ff0dfc2608ce2828f133c0a384c8900b007c402516785c608ba7e8c20726592be657c8036990f0cfc31a855d190e3f449674b5388d62d4a643c21d190d0ac615882c4a2ab0194080914984fe1b5a3cac35b05061e52013c035005a009c00f832d26bd412e79382452095451e32f8676a25b134c98b4137821e06c409b4bbd809e2ef2892c0591b854476185858b13d544662318da1090e017c8d951179b42017c2435101867e0acc18750f18b7e0c8c18f861b02463b242d150ef888e4a8a81dc6270c5226fa7c1d0ef20763e0a08dc1170236132a3d5c5510b9618dc3d550ef83223e0a7bfc19103163dfa5fccc2f067e2fe2350c4390d410e4e020836f08120e4c07c807c8b1f16a487787010b1e4cdc2f691e6a1df202c34f85eb0d0543ae87590b904724372875c247048242822fac4d322c61e5c2fa8680a1cf0e240d150e3a5b64942863c6270d65430682b90ef228e14bc8aa5057a0ae439c29490f0a0af14b429591489fb73e4c7ae4a758bba29d42ef4fcd9eda3f5c0c68fe49f273f340c68fda8f3f3d947ae8f670872078c1b683bd0f3d3e0e7c9818b1f0540ee0c79056963b2c7481d8b1f0aa22c8a58ec56d0abe155c58e4b27964e2e341018b3c964f081c1028b26a077158c2ad8cd89e4f00fc81d4be3847e2f8a792cf251e420f0c79350bf8076028a85ed1971b4542b66d0868d09f6137408a81cb188e017c04e90ad027a42de19881a6a15b37d49014c838362320a852c3c5078e4082825d2b70551410e29c861ea07b0e9c019813ca077091403c50278d6a1b2c254501f86e210c41d9500b807601ea7e0c0dd01e2115a7dcc43d269538de00e8e369f130acc1884f87838e05fa7a7c09301223e02126c1e504c209321bacf5b06ea3d7a706c5bd1c1938de01983a6924700d40198922829706c471b814a9e93014c10a4f31866616fc8474d479a8e08d409080ef02b53c6e02891b29e3301440a14f05801a0ecc3c9c00f002a1e4a771c37926cd3b7e1fb84ce9cd71a243b043818c32132c267838126cd393e22183fc935726ac25089a68f4b136c0b692410f49388e2e5855723dd380e32e85bd1bbd37f6624833f182911a623484868dff1bfc40543fb87f613226f5c46f0931373672b92791bd536fe3118f489b6b) (q (ReplayFast.packedGroup 6 0x54403b8f5d0dbe21cc11f80771eba0b3433d8f5e82a7105422b40ef81aa01dc7ae852d086e08947b781cb039a3d541668f6281d3040c7ac40e382023c9a03bc3c300ee3a9475a815280ef038c1e18f5901fe07247b1807701de01e435b872b01d208bc0f98f5f193a3d6a074ceb50785038e1e180ef01d2038c6998d31007e01047ad8f6503e608c4117864505ce055470a43c38dc23d9c0a982cb1eb20f0c7b98f55020638143e1cea71ec51b867aa86e11eb11efe1e28f6687870f0c06e801f231a1efa3c0cf5f1eb609c41308ab28dc33a9403b80ff0dc23dcc1e181f31eb63d7c01f80790d5e1adc352872b0f0232747b14781835a24fa370cea501fe01dc0d68f4b0f021b84000800316511b8603b878101fe06b43708079001639c2370c06500ee06b407f87810f8649147ab8291038a3d8a0a9c0dd01de4b0203bc6e102a601da370c0ef045e07cc7ad82350dc214f41238f70927f4a740e28e248dc303bc117801f01ba01dc04381fb1f0608d20a9c1530dc203745d246e184563dc41238f491eb5054e06e80ef02a608c203bc0ef1d4a01dc73482351eb63b647aa8f6105b61b8203bc93f1ee23a9403281ad01de149c29e853f1ee63d9c21c80771eaa07240e18f631eae3d64148809101fe345497b8f6524e63c7c11781e11ebe0a7c3bf4f1f81d2038c6998d3104563b6417381551c2a3d6a03bc93f1ee214f47b98f6708723a9403b8ea501de3cfa370cf351eb101de7b38f730a4e06b416581510dc21dc41db83b900ee003c0098b299e3e37ba49fcea501de09247ad8f6110ee0b7c16d8f551e5a3d621e1cf6701de08c429e8f711eda0f0c11782cb0a4e03745948f851ede072c7aa8f591e5a24fc8c686e100aa1dc464f8f649f0b3d9c077822f086e3e140ac8f549653072459447bf9d4a06b40f98f5b007e3cdc7c78f63039207147ac8f551c4a03fc3df4f8f9eb23d7c75281f31e6e3d6c01f80ff00f21adc3958c9c9f1b10dc7b34f85835a03bc118822f0a4e14f41658f671ee205441e186e10ee20eda3c0c2cb1ebe0a2c04980ef045e07cc7ad81fb003e08d42e280dd0f02021c7c1cf6b07aa176a3c0cea50f023d2e21c8f669e7f21dc79b4f359d4a3cd479bc2451eb5381614884391d3a381279acf2d1ee23a9407f80ef03e639a47b385270a7a3dcc21c8d151c2e3d92796cea501fe3d8c0d680ef04963cd4165925504260d047af830b1ece3d5c79681c71edd3cd67528f6306b60a0c07f8ecf90ee3d6c767904a9e5b03fc0d683c7086e24841448f5e9e3f0a2c7af4f178a520f1c8d983b69e231c3c3b88c9e8b9f149c1dd8f6700d6173a55bc27104c2091455b4f0d86b61ca437c92c304260b2c16f83410d323d541828f571bde26ac0868edc9e1706c40d98f039eaa0ba47b1420d841a3a94362c1091ed508360f281ff1ece14f47b8852701ee038401f83c7049201f469486af0d623da490986c504c23824106857f01420de47b5841507fd3bfe0ad8f549def06d47ac4ee79ec2490c7ad4ee5878a3db2770c3051dbb06240bf4edb83660a0c3944287850e3d7a76cc23b1ec20b7c7ae4e1586f6385276ac0711a6634c479380791eb600e40f98041006e0dec7b24ecf84c23d7a75ecf5f1eb609c41308247157d3ae61ea808a9d6b0b7c7b04eaf88720eda1bfc44306fd3a9e16d8f6088bb024c22e4e9d81263d7a726c50b1ad317947b84d35848208e411f8f711eb63a942858f6a9a5b14bc21c925d253e0ecc00a80289a0710547dc4ced847209843b14c75838206e47b784c51ead2fe619681aa97eb07240ad801d1eda0f141e18f6b1d4a293c7b84be99eb206bc67d8f56974b022c1ea8f6a8a7714bc1b68439077114de29d8536968745041e08f4a93ff4d844ff9365094a283a558cf83242d273e4d48bf7067e30b24d4c33d06762f9a46bcbf9067a0cec5f448b991aa235c19d88b9067a26a246bc8d709422fd419f8c2a935703fc0ec495d84c2098c7ba495989422e9c2508131150d255e63a8a8f02622eba4a8c9ab1365252680b84091ed524fe0d88150926703e474e492d80ae051248bc05b0c5a0de469a49138c560c0c6b448fd93022634098896091f7348423b8cf291cb386c46c88d380260ec2121c2432172437411d8f328487234c121823d1df9234e85082491e1d13f627e8ab0918f2e944e748bb847a090c78548b986760cf45f248a19322261c0ea89609133048c0bf489782122f82443c5ad22d521f60ea91d890f3118c8814871826247121d2c3a51f99027e8ff809e9063438c75b47778b7e2d0a3adc62522091a762e091788c1f026c95945e183fe09c21f4c2af0eb5027e1f4809e8ba347cc7e544a79f1a41440c78fd887d3092c41041618862489a0afc15f02c21a721eec2b71c9908de0c78f8e842f184467640a19eb6146c7b2409f813e036400d918c813f027c1ee80e501c6153c050821712ba23f491d8353122e0cec072801b005a08c444c82151e2208f477f42178142027c1ee8eb90a9e14b410b855511420394071802d24760d4c1188881110e3c4210bc0e501c600b44ab88fb24760d4c489833b04623c42050c09f07ba3ae4072801b005a026415b8325042e028429682371172225c1188ef8846f3ae4296801b005a085c1ee855501ca00b4118887d10f2082477c40a1803600b404c82b7064a) (ReplayFast.packedGroup 6 0x9948bb400981d2110403b845b1116222427680f5052e3d8c0d9800881df110403b80ef1eba08fc49f8ea482433d74077c2950a7a49fa004c35b03bd000e7ac8ea50012000c06ac09b024d002607780c701a6009403b80711eba3d9c3b58e3d047e10c400482cb1ec63da40408ea90d6a0d6409083570d9238947ab830503be13b40b440039eb23a9407780c701a610bc0aa8f5d02923d8c1ad80d5059605c4276814b03be177c00186fd0a7a1a447b390a5100105c61658f5906b63a9406981b91eae4c1436f82130d323d7a06acf6306b63a9407780c701aa3b3a0a4cf591d4a05547ae80ef029205c40dcc54b024d05c603b80ef1c4a3d5c0b483051d4e0d5a0a4c149085e01dc03a8ab50a863d9c2188f6916a612620aac0ef018e034c06a80770ed638f41658f631d520d5c1ac830502aa38947ab816909da077c55a86c90a4e2f8a0b4c0d3160212bc147877282ab009409081279ed210c47b3412197623b22077c295052e3d7471e8f62804b01dc0158025006604847aa8f67024e3d5c077842f087210dc2188f731ede3da47b584c507fa152c7ac8075089a0a5414b8f5d1ec606b471e8ea481df3d640aa8e9d02e23dbc0dc81211eaa03bc0868b2a82ab05547ae8f6702d203a40f48f730a5e3d7c69a8ebb1ed61c3c3b88e610a763da48bd8f6483d305547ae81211eaa03bc08682971ec63d7c0de82cd0ba505a60aa8f5d02e23dbc0938f5702423d54077810d098a3da404a80e903d23dcc14b8f63037a05a20f4c1271eae05c47b784c51ed212bc0aa8f5d1ece14bc1f7858b1ebd05567ac81e902aa3d7c04980ef01d204847aa806705263d8c0de9263249e043400e87731d4a173c044415583d203a40908f5505263d8c0de8f5f012605520f4c1711ede06e40908f55004a00ac03b8f6b087e3d6407a81b102123a940b88f6f024e3d5c7b381211eaa03bc0868e1b124202541e08f691eca13148bd41b9804a00ac03b80f701ea10fc7b5417182423d540df80ef021a03a474e8e1a801b00343c983b8824f04840ae81271bd50556077810d006237bc165823282433d9c0dc81211ee60a547ae8f5f03d2007406f82eb023a3d5c14b8f630616047c193820d021a00c43c0815502e21bac38b820e82ab00740dc80df02423dcc14a8f5d05d63d7c12e81e901de08848c68ea500d203a4106811d1eae0244257853f0d624bdc21883af1ed23dac559917b02a914fe0dc81211ee60a5c08f811d064e3d5c7b18f5f0616007406f82951eba0bac3c081e9006249cc107c20f0efd0bae11f918d1d4909760dc81211ee60a547ae8069023a3d5c14b8f631ebe0c2c0f480e9041a03cc04880ef021a00cc383929f24e64904931825d02e210c42bf84af19c63da2090cf6705d63d74074859b1d4a00c408f81210a7e3d8408e8f57023e0484077803105be1504119453f9a6634c41258f711ec20b7c119853f2085166e0dc80df18610bae69a82ea88bb39347b542eb9e9603a400e82eb1d4a17947b88a4f1ed50bae1068069023a3d5c04880ef24c63d9c7728d2c841b04743c88f5683733d9c0dc8f730cfe00ac012807708ba03d407b820d1eba04747ab809101de14bc21c8f59035e003496841b988ba177c6988d3300ee047408f812103723d8c2ee82eb1ed2149c3858f6685d7166c175861e8bbb11742ee470b8cfe00ac012807708ba03d407b81b91ec608347ae811d1eae03bc218870b0f2306bc7ac470b81221e4478282cb17e919fe1068d351eb90bae175881488bb08347ae8d351ed603a47af842f01c206e47b1820d1eba04747ab80ef00560f9421f8f671ee63dbc29781bb08b906e608e8f57021a19fc38586e90372111c2228f6f1ed23ba41858f5e83731c2c374867f165204747ab820d1eba048408f8d331a622d6c29385371ece3dc41208f5f037203bc086803303d20c2c22e8ebb02e210c438384af1ed249cc671857f04b92d6e2ef867e8e1719fc08e8f5703720244077820d1eba01a459486d70056009403b842f01ea1c2c7b581091d4a08fc2ef85271d763d7a594c025005601dc07b8231846203d233fc025005601dc7b98b2901ee03d47b5843f0cfd2ca67b9811d1eae06e41068f5d00d202440778f4b24c649747b3853b1cba3d941dd8bc90f873b94752467f8cfe3dba106ceb5041915066988d330a823dcc21c85270122190c30f85391ee20f1c5f487d8841b00c411740ef81de09f4018822f01de08347b982910f850836106823188823daa106c0ef04fa0094015803100ee03d47af82891ec608c41068ee68a8315045d94361836204340018e251dba0d82559c23f00fd24fe11c82411eb6142c7b848d986da10e41de852707661dc435c804110e73d64400c0ff00f51b8638792470ee21abc1d9800700fd19ee1458b5a850f23641d841ad8212022a0aac0411ec901de03b8f6a81df0a1c7ae40778dc23dc40aa8ea51eb201dc7ae81ad04820a04081867b07760f447b38f650a5a0db4782880101dd19ee0aa867b1d491b860aa8ea507aa19ee06e808a82ab3d9c0aa8f63038a3d5c0488f5901fe07347b781c91eaa01dc7ae8437050e48d20aac1551eaa3d6407f81cb1ede06b41ad867b03be13bc7b6467b82aa3d547ac80ff03863d5c04881cb1ede01dc7ae828d00d206b437c8f8d0e510f0e2da917682ab01dc7ae82cd035a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ec78e82492155068e1c681a284630e8424542298a1e008400f854d045e03cc36642278b623f42112c37919c5088601980210279087e21e84190ba901de03b8fa504c23eda109c44d0859083e0e391e282ff0cc4194817e841b1a2c1b141e98b82115a0dfc5b10aa2140c2f492490a3905a68cc933482a716fc2d1410b981a0e6401b851701df0fdc62240b7820e02da074c5c1136103560818168817b231c19e833f13b902860c8879481030cc41b2407784d2098c85a402586de0faa006c05b16b9002620c80bc800f16f468e4003800609fc7af4003800e3d9c0048f55014210e421b8f6b00063dca003c00d004a3d740038ea701423a948f88f36804b34d4003ce9d00123d540038f59036203dc0508ea500ca1b02006c00d01423a9403b8245047e00947ad81f31eb901de00380f701423a9403280091eaa3d8c0de8e9d24c64a7c92780811eba0b3403b80112531020600680a11d4a020401f8f5b03e6001c06f822e810300247aa8f63037a02847528065000e03dc74e924480ef0b3410f4025800e037c0508ea5047e08bc7ae400d9ec63a7416580091eaa06f400380f701423a94032872924c61be492780091eaa06f400380f701423a94032802500ee3d6433c835b17e23d5c77089aa80133d9c0748f5d05020284752823f001a1abc91c9247010203540048221002a0ed206ac0a10216001a040c0a10f850036012807702b6028475280e91eba08fc00380f701b603640128d331a62191c0068f6f091e3db41e280d500fa3d6c0208081232e38547b2400d85020284752823f086e3bdc00380f7001a00247b540e9804a01dc75a815a800f001c7b34081804a01dc0ad82d91ec101a621e8152801314bc29680091ee5001e0508ea51dca3dac0348f5d05020284752823f01d21a847b980090a5a3d7c75d870f248e1dc435783b5000e2aca001c0031edd01a67b5806905263d8c7af82951ee609f407480a11d4a03bc1dd81bf1eb607a41258f711ec20f3c7b38f6d1eca236404041e987760a547b980e901423a942f28f71079e3d9c7b2843906da0104983807c837f024c032803f048a09840f2807d0d5e1adc909872b1c124bac15483390b921ca2077c069052a3dcc6b48f6700d23d7c04982931ec60a547b9827d01d202847528065087203bc0df8f691a060de420a917b0afe0e9c63a806125863d6c38b8e08837f01a47af82951ee6162c07782931ec603a40df812106ea0d6c7ac41bf81423a941228f5b024307cc70b40ef81423a947b283c102423d7c0778cf7156e3d6a077c0a11d4a01a47af82931ec603bc7ac412180d20a547b9843901e603a40508ea50a4e14e411481bf1ed2054c7b2804106da0f040908d24837f3dcc7af80a11d4a0f7c2c585a502422c0c1e08f651c2e3d6c1388261158504860508ea5048a3d6c70b8f6511b23db2034c07101d20284752806500ee3dac5258f69012a3d9c034843106e2092c12280091eb63d847b98e69248621dc16f82850a4e3d8c7aa81bd0d4501a67b5807101423a9403b81211ede10fc07a8f5f013e00247b9858b037e0eec0348f5b1cd2183c44d41bf81423a94772888a82433dac0508ea5004a01dc0df83c700123dcc090828506e210c404a80e901423a94032926324ba0ee414280e901423a940328d370d5e149c7348f271eb506fe21880951ed601c407480a11d4a07a40048f73050a3bdc3ec8d670a4e00fc7348f5a824304840df8efe83d302847528077013e03d42208f730a520a1477b878a8373115c22d85c11b8d054e1e781528297472403e40a19ece052c7b880a11eba14b41208f6b23d23d941df8f5f1e223aea0b8c055231902860508f7302963dc404f806d00ee0a5436282308143052c7b880a10a523d9a050c14b1ee23dac8f48f6d01423d7422e8f5b047a1e7a050c0a110963d9c21c814b1ee23dac8f48f65077e0db41d9877100d63d647af828b02e23c2c07486ce82e33d7c0a58f7119ee09c47ad824704c22b02050c14b1ee2171404f806d004a151c050805303e600dc28885da82d30a1493140a182963dc47b591e901423af20aac1f31e91052e7b5814987aa06b2093c055148d04860df81c11e0503be14480931e1603fc165807100ca009403b80ef048a3d847ad8f0d03e604840a5807b02923d940308126829701c4012803900823d94093cb5d024d04861ad86af02421d34182834082930f047b34121804a01dc35786b50e9a1b2434c89ab1dba3d5a077cf0b059603a401280771d4e3d8c1ad812101de3d8416f82e105ae3d5476a83611ce104867b18f5f01323d5c945830b110103be78582cb01d2009418282b706821d3c109869124aa3b541768f5481ab00fc439408188723db414280e9078a3d7c04980811eba34d435040819eda0f149218cf71ec60b7c7aa81bd11c901a601f80e900fa1abc9098e091ebd002606a8f6d1ee23d9c293800902123a9422080691eba08fc1408f5901d2171469787bf0102339c35786b71f1a491c395814b1ede08941ac835b05963aa47b140d580121104113406981be14f42ef400988823dc403b81211eda3dc40778eb91d4a0a040348f5901d2110403b87bf01021ad435b86c90e5600241e78f650082052440e80f501aa02640d78f5681ab110403b80f51d3a0354922414b87860aa20a4c5c51a5e0a5c7b18f5f049e) (ReplayFast.packedGroup 6 0x13440ae888b171a302c5338be70fa63052445ceb7100e1cbc3a18e43173630fc64c8a78911311ac637859b191230b45fb8ba902623b7c0ae8d9d1c850a366d0832b066611ac0a3828d07ee21ca43cc32f060521ce2d885a914510a3619585b30cde0a343b0887290ef16c45034873937a281c50589e10f26262a146c66f065e0cac19985b30a9e11ac6dc8dbb025221e4440828d10e621da440c63f2232126243ccdb908d6191c24c81150e0d21de5d08fc5184921ce4398a53170a2e545db833b03aa2f5a439cfc5186e2f7c8208a70851b2eec54b8c3b18d21f646554289851a0a24865484788d635c46848494906332bc98847f983162cfa369c33b0da51fde544813118dd1f660ea83e88fa72ddc0988cb30e91046e199811b0e0d1f465cd8c3f189229e48af8c528f8f3e24187827524363aea3e1c33f23991c2e0d7870a8d830dd436047bf835e3462176c04105d91eae31688788f3f0cac87847958b621eaa3c9c56722dd1e4604991548f1f0cc45e843518cc20d42132c65d04c91e2e32e8f308f0303e4805477f887a36623bac18b19b51dae0478f4e8e9f118c88b474d8386480a39dc10719a91cde313919886a319a41a847338c52308238bc5b911191c3e02e91ce8e1703ec4924707827a050402f8dce8dff098c85f46fb80b60de420d83a68dd71bac5a183c5077a3cf2375d14b226e0f247a246df827604e441b4293852608d2367c97b13f11b36311869f0d661b8c3f3864d0be617dc28e92c923891b161d786548d83005c2e092888d5b172c8bb46a38b82443c90846a18b9614fa34cc29510ed1a1e2e284e08cff075441846798b061262307c5b30bd108b611692948bbb18dc2edc5cb18ae40522e9c64320fd173e2e58d0c8b93190c23184928a3f17046b544c18a061302223d2d5167d064e0988192861b147c399844685d3171c2e58cdc83930724174830c8b3716c4544454789d22cda2a1c62b0c7e2d4c30f45418b62171c45f8c168a7f1f4c2f441bf8b9606fa29bc0932555144626e8cf51a0613e222ec499022a16ba228c5cb1cae1bfc2994447855e0b1a217c207238e379a0d1c50303450ebe2318da1090e017c1d3803306fa0de424984990396482c0ad86fb00463b4a1bac5bd25110d6e31192de86af081c2d886270d3e1a6c8cf86e3237a11e49368de685c7081c11e426788d6365212dc6290d6649ec8e1875909de0d72120c631055e19640a886a70e5a13bc356423d8c521a7c33186e30e3a476c28f4223855e4c320f6c639067a0ab431486b30cc649f48e2873b0eb21c842698da7167e1fdc5b54183962a30920a8c8d11b0503ae407868481b712946c140a38b8e1f1a00cc0db0c5a19c40518297039a10bc00c83310356045c04c80eb02a2152c48f842a82a319ac316867100ea488c1d7842c81d7036c3388297039a10bc00c83310356111c075854b168903ae3168671052e111c26e85111689036e051845d052e07342178019066206ac6ae815d066a171426880db06ae05ec18e8b010d1a2ad419386430b4e1fe430f845f09fe1144075868710161aa42f4854f0ec228d2075c68d04821a1c403880b0f321aa42f4854f0ac21d8425d8c9481b70a5c0e6842f00320cc40d5811706862d7c051845d1aba036c55a87f916ce0b8c10b40db8c8e0a5c0e6842f00320cc40d583430986357455a853705ca1262051c297039a10bc00c83310356028c6ae80db0a9e0cd42e2815081b7036c19884471bbe4bc43448ab501d614242de845709fd028e55a8297088e01c43218a7480330a5c0e6842f1d520d4c19681770356191c051801900de4bd40a141519a1a214a051cab508ba3aa40e6829706a6191c33082b70a7e19c43fc861f052e073421780991d520d4c330817b02ee0cb40d58b0108ba14fc15b867124de3834727866d01ee13b41828189091e118c27f818308a2247c877857f0b7e150401b803900ba054429e82db0a8607b47928eb301463bf20a8c52705960544111825b04ce08f40d88375263a33fa11ec23d06b6420a1bac1b1048a29ba133d0b11df642cc66690ae84b7028c12d82630fa1096e77c90a3214e333485440a384ce079405192e504b5088e1ba80a30d7e1aec94f921304461f4471f825a844740bc76b8223206905462a381511eee3dd46768f788a8f08f41ad8f9682a306c45fd81508a8727bc15089a28a8308ac71c92ba8a7f0a5c0e6842f06a605ec5808ea9088e0cb40d581770cc20adc04c90ef0a1e3b4c2d1851100ea247c216453b8362076a288d09d07f911760e6829716960264217d0b717e50886110851923764a821f7c2af108d0fae8eb83c3900e0ee63a1879923ee0c42112c44304490d868048fc91d9a3f9471e8ffa804b10d4012435b86b60d8458443af80be42741d44375813a2574134902e86c702741318b6c86c32c1c1ad838715fd0d6e5198b06868325e45098131138d0ce693c8c16864f1a3493a40c789521e3c39b92390dfa0ec406980c703b50c2e21b84ef07623a5c254424d82060d6c185824c85e710f41fe42ed8792335c6b7880085d7044417942e1834e015c0d24161812a0582147c4e3093509962df90c484bb045c0c0424f8b4609e422292b0849315643ba42418abe343211ec23d048a08e4777423d9dda08fc83b405380a6022211dc23d21f6432411d8f52847b)) (q (ReplayFast.packedGroup 6 0x118c8fa406d8cde33a427f873b1b421d3c09e811508c6220497a864705fa3a12024c21901da0ccc195866f04be05040d184e509c64814036806f00923f5c809809100d613fc1d28fe5198a09b439d81af20323ffc7f9900f08620dc413f81e5009a040c0af81ea80930cac19992050106044c0b2907106560ccc041811302ca20649028141065e19bc27f83a5198a09b408380f504fa417c839906b20c2040c02481e500d604ac4dc89bf039e04b40b0412b80d604c409589f1039e0582089ca0d02622702036c32b01da0ccc0d184e5240a050410c832f0cde19d4036834f06a60b2c13e829709fe0e9466285a10226020c12681650316287c842909f0b16425a089cfe51fae3f248119019012206bc0898103086a37ba036c1a309ca138c10c866f00da13fa041c88d136d01b619580ed066648140a08675074a025c662826d0e76041c03680f504fa020c14a85a1051a3f5c8049023203244747ff428d849a062c8469097210a447484f424da0be40a48398b3320e9020e1268083205241b4835906120ca08e43d640838122062c088902b211a425c83d90912102019c1b78049059a08e4041424d9fca3f5c8048ff31ffe3fec11c824c80db0504036807125020d8210cc333065e086212dc4630929086610c896a8447118c4404219854625820b3c10302cd07b69698e7a82cf0c44187816703ca2d1a0d1c66f09f5046e50b897d0262272a076c66f1b760cbc195833303460a3423584cb0c86191c12d81ed0bc2046c07684dd0446086452f44dd8c46455c6df88d70aa6273a076c623090e0e140769157067a0cec5bf40ed94b603b452c411b865e0cac199828d0346132c323825b03da188c31784dd17262e0419f927d1b72134408d44dd88d6137410c8bdc8bc30cac14684cb0c8e096c2f0832f06560ccc14681a30996191c0f686431045178623584dd04322f9226ec2af0d9d07b651288d5069e13742f089fb22ae07b22f0ca5d22ae2eba26ec2fd1c5d096e26586470c5e068c197832b06660a3412f87d3169e178426e887110ee096a438ca8f03db29f40f68a6a84b7096c250937c84b7096c54144dd8d661fd43ac9293111621dc93e84d11ae2057426e8c9326fa128461345e1969e21c42f0888ba2ae21de46a88b926f9178652e85e109422952438cbaf26fa12845d147d38656068c26586430c8e1f4c5e98823979e2e647118b8a8fa7132c323832b06660a3441187d314ee21c461e47d38996191c195882303460ccc14686430fa621c45548aa514ca321c51d47d38996191c0d18643197e32f46048c87161d1b3e5c78db889971f4c0d1832b051a21dc265846b13da088c4e544cb88d6132c0d1832f06660a3412f8b4f0d3646f444586cf2315222e1958333051a068c268888b12fa2d3c463488b969e1a6c8de8cbf17a631345ed8aa8911346f4367487788d61f4c26584d1051a188c44486b31b1e0cbc43b888b111212844f8488b90ee0cbc19589dd111604a46dc488b90ee0cbc4dc82af051a4712444c32f13ea21de43b846b0fa6132c268832b051a26dc19d927a90ef11ac3e984cb09a20cac146927b1b7e0cec43b856d15c121de235832b0fa6132c1468dbf09a2188c0d186b30d3e1b943f3927b0c623a841ef80db23220cec235887713c62c542438385081e46c243bc33b13bd211e98892e916ed1f4e19583331a124bba2fbc33b0fea49f494985f716d51f1619d8b7116d51b3e4ab92bf175d1a1607d80a68bc34df452e44f591d6390a26ec4dd17da235464944dd9c86462c95e8a7c870f0cdc7c441a386660cac0d1863f08d62df426e888a83470cac19986cf051a0cbc0d1838709072e4c1518ac6870f0cbc1958333051a1b3c0d18969070e18a4199832b108e0a34331871d0dee0cbc6138c3d03aa22340cc82c9013a17821c3c66f108e068c4b486290906309461586630d3e0e1c38e86a91846195c3b088770a9e172c307448383460a8c4c241a38cde211c3e989650346120c863875923262cfa241cbbf0676075459f87c50eb21d5c2f585f10e86458c342888916d5068e5d08ba71746189c34f86e3070e2e7c32b876117522eac2a781a2870f431c3d48627070e127c24184f5032249623e9c7d3108f11ac44047d3855e18a442388710fa5211e42389708d9f18fc33786cf0c05211e15788710c4e478433191c50e4625ac9438b3f040e22823e9c6630e4625c44f88a0f0eb7075459f46cf865e0cac199828d0c7e11ac45f8edf08d618fc42388bf1d420f7c3e984d10a9e1b3c4e488d10eb60a8c568475b8b8e1d6a468c8d917511b3e2a786290d9e4d8c64482e315e91b3e2a786290d9e234415188c7163123461518a3c8d9f234436788d98a0a171c6da46cf947e29ec5538207055e0cec36786a691a318a446888d903aa0b8c3e2833b15cd23661718b1a91a3141446882e315c20cec2e3920e91a318a4463c1d50e6121de6178c7117b62a2a146c333065616cc146864710ee21cc2358edf117f342424c48bb8b6228aa44dc5b310ed1bc66a28b76888f111c6c141938de2064a446c9690262278a3e9c4dd108d0a3614685b306660cac197866f0fa5222e68484969113134489d47d38b6216a43e98c031526318c5dc8ca3026241046dd8ca88fa722243e983f71e2630745568cc1026241046dd8cd28fa711ac26484cf19ea) (ReplayFast.packedGroup 6 0x584539418582660cac0968113065e45146134133865e0cac4ee832b066625a40968113026605867cc85e703aa1a3c328413386560ccc2528463090e0e146d0805f13be04f458a811513c2279c89a91f513d104b6096804901da0cbc089832b136e27044e189b902ca3d0c37a875d0eb504b61998964824b0614092819482270c2409980ed06660584096811314ad05860998309137d04b60248133138604b4324832f1e2a05844dc4195a40a071c4284133826604b40248333065e065423a895902621fdc51b8567040e280a0cac309065e04cc63785b11fa22bb2099c12d0252188c02480ed1b42065409881d103ae04cc0b28cb51fa22c320ebc195025236842d8928483a332ec1138b0e834718cc2ae864c832b06540948da1025a03b4199833b034612841208a3903a2134c54c41d18676091c72d41a3825a01241998a3b0f262a8a0cac12d055e188c02480ed0666097c0ca81a310ce0cec31884470da6360c56584d702a21bc40d787e70e861acc259830f03ce160413f81030a6d068e19980ed009204b40b08195855e218c4328a9f0676111c3698d8309aa1bc40e881d70fce04440b687430dd24524187416189a61b4a099d1e10cc607fc37b8271013a0652096c32b025a188c81f89e6825b0cac19981291b420124096888d172d04b62508a7702622e62036c5b118dd0126199816106a604b40368049025236845a78133066e068c33786b309f613441364167888a0ff2099c1291b42046a024c12d02c201b419b82b30cde0cac024835301da0ccc0998167058a1cb48b18739252645747c487c90c720fa445e8eb7169a10ec1458b3882cf2f2c52e81651c861c844078bad1d6d04ce096816100da19bc0b38635066e0acc27d84d1262220243f4873d17fe155c09941a38cde201c5d6931082cf18d432687e509f6458c268931082670acc40388090e861cf416787c705a101b6096832b0cde01241a9816100da04cc27d84d1067a475c72d88070e5e157c8798b9a82672e748fe872d09f6458c1eb406d865605841a9812d066604a46d08b4f067a18e403681330d06343440385e70d6504ce19e81a309a2179472d406d973a01b453e412d8cde13ec0b0804906560ccc0768353025a2fb4268828d02ce04cc3f34167865618c48d58ad682670cac5bf86290d6616c44d4412d8676068c268812d026620c45358c1302ca0b345bb4133867604b427681291b4204ca096cb8914a204b45c84133826604c41ab8c0f0316211a099c2af169e0cec531885b10b229ac5308631262211840978133100e202440787550e5e1d0c3cc8723058612e459f837702cd0d5e0988c0702ca32921a9c049065e391a188c3c9077a3b2a166c7490e421c3440790e109750ac6272885084db179c72d408385462902024c33302c2020c02481d304da046c0d184d106760a3672d85e724f509b60418161066603b4024866f175a09b43148831144222ec4be81650bed09b619d89cb12ca04b44e041d38e9e368409e81150c8e4bd2024c33304460ccc076866f009213ec2688e6b010605842a781d3049b0a8c4c041d383a625c44bb835712c1074e81d81d31436263c1ab8a0c83a70abc0b285f716d616c43a292871b35020e19589b7010639ac024833304460cac4c2854f13c60d5c4f341838abe28d20b1c5b10b6630e2041c8790cde330c19986730cd2020c3a78da1027a2f1c17e40838cde0ccc024832b01da48140b0814112d2020c7e781831d8e13fc032809106560ccc4b4808302823f740e9818d13c627b44f280030946058c662826d0e76400c7fe8feb20020dbc0f2804d048a31ea0c1c33302820cac076920501063f3c0c1804f000606347ee41838cde291427f41618cd20cbc1958161049a0a341588673066603b41118da102521d3c12f8183058a1cb438e92930fde0b341a98311151d0d4e6d282c4859b4b3c8c542b185560ab415782cc83070a34126816106560cbc33482b103060aac15682cd9da62f720c1c32f06560ccc0b0822304be0ac48c58da1025209348e28c2d0aca16dc0c18c2285630cbc195833301da05846d081290cd219cc111824d051a1d3c15792bf0e5a4a4c15882cd062331f40b28c9311aa0bf6524813c859b05846d08129065e093415791c5059a2c5417e85670b6e2baa17ec5b318c50b3616685670ae23162166cae915e50ac6199832f151e471454485650b6e29fc58a8a80851b0934197832b066605841118da1051a04a404f88ef1f8a2472146c28d0a2e058430692fb19d20df46d0874f006e04544ad428d851a058419982211b410a360b08ce90a020934197832b0666088c1c28da104be143c094828d185a322415785a923890a3631481290b621a7c33186e30e3a14742af8f3a849b0cbc199816104462ebc126855f175109366df85b1175107ae6378aed03bf16c4171416182c2068a0c9c1650262064a0b0c0ed06660cac19784d113e627c44b589dd08c2059425d879b237a2f6c4dc415f82ca274c95f412d82ca0faa036c1311881019e07c8a6c809313b40768333065619bc12f80490e9e3684674813d0252043408a811700da36bc814806709fe096c8bd91e90e7613448398eeb1f16417c04a80ff00761dcc0d886d9249e4a0c37e868503be102c2fb8663136e279438e83e105621a4a036c04906660864197806c8257))) (q (q (ReplayFast.packedGroup 6 0x341218cc21d0ab60c62113c84510a6089c414406fa5b201ba096c2ad025901c619980b5241901be1b0806f1ca6256c26892f300e2329a1b0c90500de394c4ad84d100e2246c73586890cae153c44189150bba243a038c07120922452038c0711d5a413c2a7868686af017c9b74353864a0c8c30d82b7039a1f0449a433785d244ca187c737058a17f481c430d8c5a0464242870e85fb479c59742e385c617420c7c2fd031e06347f142fd8006062c7cd42e3894e06440c58f7c8307060c2b78a350ac62c12143c04904f5003e472800f050d0b462e3858e859b191c24c895b0c2a187416642b386da0aca166cb8315f10ace035843924bd0a362398471006d084e2e0821285172b141508af684db054c2228934849b016410a42478eea2ed409942418b7e145c2cf422386561f6a10cc629026221d20f6c0dd01e2116a0f5c62d0ced075e194831e80ab01541d54199849215d48914197a24e35fc86e419384c6000a0c2c34f2422469a0a4c0e707f213342678b4b0c321692099c03d01fe01e2089c09304fe498a076c1c7088647940198ce4810702d42e090e880db081c2b183ee800f0fdc003404982260ccc0368049010604ca024c049022601b4512811300da0cac4f6806d022603b451081d7032e04ca036c13303ae0ccc195866f0cea097c111806d030a08640a489e303ae04cc0368185032e08620a4c1d5032604c423081d50c7e18a40f587350e3a1bd43848663033239ec240809d093e0e142068603126605044f08ec1029210b20f5c1310592261410389e6830b03b40eb866f0ec2153c4c781df143501b6076804906660cac036813303ae28641118185189629dc61e813115c231240f3c503085d061631f866f030a180c2a78aa303be28ea0c2ca0f02ca06145ed413383ae01b4089804906660cac197813318562a1c6428c81044631b40988c7f0a06079c578413381da0cbc19981d700da044c195813318fa2a1463c8c29044631ac0988c7715de140c0f3c2070aaa16c41864133865e044c4fd832f066604cc11189f082670cbc19981d7065619bc0f381eb0c7e180c2a789dd026605940c98bdb09de463c39641eb88ea044c02480ed06660cbc12f918b151e05944268e5511121e6a0f3c32f06560ccc0eb89dd1f7a07b20ebc32f02c309344dc412b9376270c24f89be824b18943f5406d82260124076806d024a2f4c5e584d3022601b41958125173a05840768bcb02ca0cbc5d7804917a6075409583b91c3d04ae5ce833b175d0496197811300da097c092918b02c203b463e81650092321409585b1191506568e08d8682570cbc12f918b0c520c5435e87f50e1a17d46c385c50b1632e4646412582c203b4089806d14420cac4f68165009204ac512406d82c2190c02480ed06660cbc337867503ae090412381250c06153c0368195025204c46d081e71976077c58741e7865e0ccc024816103ae0904123866f024a19d4076806d032f0594095c1d5194901b632186030a9e0594157865702564afc39687350f2e1bd48ec8197013a01b457881df18fd01b627791c51caa12ec25e845f07be01b488c86c5092e4604214412b825204c46d081ea824b091c120816103ae0ccc1978125025604a40988da113e104ae0f6812b13e104960eb8161048e09040ca81610482012409481311b42283c0948da10482058409881d7048e05940768333065607540f3812513a1091e120864306560cbc33786030a9e091c61681df15b5091e33786430c06153c12080490656091c57081df1891091e120816103ae0cac0ea862905462b8c2d884d30e610906195832f090619bc32b89bb065e0ccc024816103ae2714123826d051618942d886b304810a2e1518ace84db2e9c24f82231745091e0b2824d174e088c5d1838b09a64dc2095d11902550496092905e83cf0cdc3a0838683af03b419789f3009203b40b089c11432263c0ea8a1b06562794157820706761a9a0b0c0ed066625cc024833312ea19bc1958333022625940b0865714fa2abc2d891df23c10586199811312fa0ccc0b089710666088a0b0c47503ae05843d487850d8639ec4b6838b250d05860b081d7893e25b20b0c4d309e104ce51b859b05c62a22096c6350fc5044e096813302263f142b5812d02660abc089833302c2075c0f387d912da2c548e2896f0b6e25da120c7590eb5079e09681130266075c95f87350dea05840768333048221f40f34241822604b40b08333228a04cc15791c50b622a6a0f3d145257e1cbc3ac875b1531075e0b0812d02660abc089832f238a45140f381d700d9079e2d88c5883af04b40898133257e1c743f780ed065e0ccc15791c50ce619a4674839f1b422c540f381d713ee16dc2d5913918ce319428782fc83cf4afc39a86f50e5a1e5c15791c506660cbc31a92150b622a2463b8c6302ca47640cb84ef081612f20ebcbf70b6e2fba0b0c12d0266044c02480ed06660cbc0b08c7f1546331c0cac165257e0616396929316ed05862d8812d0266044c7d3413382c2118c096832b009204cc0c28c350ad6065462441d18c4640420cac5b10d9906162318b1502c631242af86cc82c304b419580490266044c61e81610b6231220b0c6230d661a6c3f391bd0f0e46bc6244133865604cc089812d066601240c281610942192456e82270fa10586199832b1e72) (ReplayFast.packedGroup 6 0x8249ca48498412189442449578b724cca252c65d094913563228da1027613542a4822b08d124fe084842c86ef19741bb48bd815e22f2416c0b3073a084a238d381139111a6238846887530ea44168aba872b02d41998df3127e069a146c58705190e0e1fa83950a2a0e0a424c69b264221224a4c1ff00e124fe08b891e89bb249426e444f87ee113a492c0351f550d9e1b38482924305ec69e8d8a923b23cc5c3491ba5f220440d24521870a148248ac2c903fe30422cec50f01dd0fa6896859d24ad0ee61fb83b907d10d5665c85d706a9239615e88e4921f1f9c3f7872f0e861c8c3fc487799d221dc769426b8c5e1592102c20504d5129628784a4920b172c26047c78c461f1c2f98fde91df122488b903d090d13062aa84c091cb145c0fe422788ce089a146cf2105190ee61dc826680db16c4036414981c2052218dc09906352366317889b1b7d235e0a9826d07f92346316841c917716fc45d48c78abe15b455f440f8c1e103c2cec5c50b3922fe8d48435886a193a45ec13b035522ee1998272917304c45b18c98911b27044db84f512c91f8e31a87e29117191c30f849905ba008a43ec68d228d0e1e32e8386851721f4145402f812e09c2016c02d005e1462444c37304ed21f6151887c9107158c5bd4881a32e33c243ec29f16a921e622682f28a231584288419383263fa243bc5011af5073618381cd006d21d61e9848690cf20f443348718b6216d45a44867860e1a4a1aac31f06aa218e18f81c5234d2136426897c8b2f145c2cb485b8b6a16c44d6442b885a43dc21545978b2e1682423c5150399177e06f80e10bbd165e2ec83070b2e039442348599922325c64d43378aea092419b4853945e373451548518b6616c4658484d944a07544fd48498c4a4452350c6370d41211e28a85a12342177a0e6c3f5188903ce0e680f309d521161749126907f176454891269077190c25f854c8a3b147459244bb8cba143c25d4837843a25e225dca43097600da41ac949201920c632e850f0f5517e676182391d89112622489b2806700cc1d4452b8a56265a296c5f9223d14ae4c8898b268a263a294c5290a5614b488d4529a1a614a486f45a18b3e168404d8306846f087411b482d80be0ea2414c03d0076000a40cd2c51e651c3e38791208a7f171c29f45f99e5e0f14889451d96160f8c58b40f381e64a3a288c6270d3e1b8c1c5851d0bf23a1a267c51119d11196232881906f2133a411ce0f097e12923fccb770ff24afa3d4c62f0c464b3c3f487a90d351f1e32687e90f8d12062fc8480903b025c13c45818b0233a240cc465167620fa407c7f713b21fdc317863513f219343f2916320de178c6df47f78c5e16a46df47e3855a0c243f147eb840e45923ecd2970f1a06aa074cae5090a03a23e9d19312c91f464bb90ed13ed1cfe6eb873e8d1f18443474591865e16422edc6370bb51bfe07c86fe87d30cac1f446698cd2199c13c424f849e167a106c2f704191f1e312869a8d8b0194922449f8cc2127a265c63f0d890c6e18d84ca8f8310e478b47a58ac6315a0ddc1bb0f49176e2b185da828f11ac0a347ad82063b6a085c83d0215129e91084a6892b4d3c24a47a98b6216a460e4793804202cc02f90e88f0f017c1d547738c86118c2d742258046089424e41a9870a06a23aec66d0cde09ca266c46b09991d6e3468dba899b190c2668cfb093905be0b7901e8eab0e6c21646338c6a18cc60d42379fb63dfc11b90528e8b190c3a0c46308ba3682236c03308da16ba39bc58309351a9e353827283d717040f5472d86123e8a387cf2f078e444a274c4630992133c34984e911311bc631886828dbf050400146d989462842369c05900ba06aa361c46f0d851b3e34691b88d9b037c05c46c38c8e2f12353d15904ed0e3e1c78a2288e30e5c23846a396622d948af8b728a8f11ac2a346938c5a197c232861e8697445c01b434986920d2c07a468f8c3a0b9c24e468786e60a1a342c61909aa1222126c273049a09da1d3c74f074e33a2328c1cd01e918be2af862e859b055c1664425872a1092317c56d132517d62b68b188bc315b451e45dd865630ca25dc46d0975174617f91228b37171c30743c3867e2f5426981650785163e19980b5034d16066cf851089eb059427a45718d1a02022b3ca051402157c50085658b6236fa2adc6251fbd108e2118ce88aa74c248be430da32e385a037c06f06190b3603782cc89bb01bc387414980de05220c2c06f0309135603786de899701bc35144bf80de20da25dc06f16e912e60378a4a801b01bc00644b180de3852253c06f23d912960378abc893f01bc7e1446980de11a224ac06f26bd12160378b5c890701bc258447180de285203ac06f00e9116e0378acc889701bc908444780de20ea222c06f169503d603780f4886b01bc225403780de00da217c1291be50dd628f837503e110362b181de8817170486241a9866602d460f81a907be12fa1fdc3311c050fae2d8831486a70cac1a943e9a61e054a1f0c32d02f60c8a1ebc0570461042e037810b074230321dcc5bd07ee03bc2d0850f15690a36037828d07f600da1d2c32d1b550e1e30f830780de0c1a1bbc5bf0ced089e1cc848680df089c1bb8e5309a239ac2a7806f0b0a0bdc41a882d103a142431c88490bb621121bbd2f1044f089c40e43618472)) (q (ReplayFast.packedGroup 6 0x4342023c24321b200ec0289037008e0294831803309da0f243c086b50d921c2c83e404780a240dc1c28189006613b401d8df91bf6067483e90d3077a011c203840921ae43543af8f0f05da1e0486d86af0d6a460c26292390d924ddc0ed859901a60eda023c047007604fc052c75f1e1d01460198189014a1db402890d2814b062401984ed0d9214ec83e405186da0ef402384ed0762034c83e84b119fd00ce01d80330776435c07b90d100a20c140c48109080e10647d48047027e3c3c3af90d3206e09bc05286bf0d76493c26c827505ca436a137d0d70212014420c8fa9048703ec83e413f8f0203e462a4109a1ae09bc028d0d9007601443af8f0f21aa00cc1dd90d30956435401990d721a610c407b90d1007601443af8f0f0082019404a83bb012e04240c4819b20fa418c07f880105da06bc35790db0e5210fc0e5811384fa03d2084c057022604fc028d0d501ee434486b8033077601441ea90d31e1e010468387710d72200483e4051a1aa03dc868803307764374084805700a201747d48f0f2142090c28d8392821340dc86a80f721a200cc1dd90d31a0e1da43b69283234609d483181090312066c83e8fa9008e03ec780410980660eec8698d070eda468c13a906302263d0207bd0d700660eec1e88f0f21a6105c81b810921aa03dc6838fa90eda1cec8d1819b0319042678790d321b2042413744ab81ee3ea220bc11300be04540a14013a4721a941d8801325390dc6268849a860b044c0a04033822600cc4ff90d8806700cc01d918721ad00ce324803b00662f847874033a1b6436401990d100820f2483e84ef095a2002019c0330609042620f84151f52042486a4033822600ca182c91f0227044c86b426f80760c12089c113007609bc182c43d08b109be13783bb022600ec86990d908ea435418290db087e1162182c371061641f215ace97095509be22981138226434a0e7c269082d044e67490d9083e10547d490d523d2044a0c6c27520c5044e7878109878a03de1b88431260e1e02053cf9509b9019e03590d28077435c07b810702123ea4787803b014e01ec03380d10fbd029e08480a71e1e4364068c3c521a5029e35892830d5e484c0e790df02123c3c0838fa9007641f407b8df91bf6044c06881b5036606bc0d890db219e418c81b80191a12333c18290cb014e43547098409214209bc86841138d624a0c0848f0f20fa041c7d4811313f23fda089d0d90d624a0c357923902123c3c0838fa920fa03dc06e8a0321a627ec08983cf21a2344486d87ad0312063483181170569044e35892830d223c3c03283db22f6432c08986ff13520634262906293f7041c7d481091e1e073c5028df713f6153c2d99176940b12c44994a03a1aa472486949fb89fa26224fcc1910f590b962a59062839f042478781071f5200ec07b81cf249a01ec869843913f2436c14281091e1e01940838fa9011e41f407b86af05ca1ca40d7906293f341f40da81071f520424787843b039e01947848691249a1e0478742e58d624a0c35781cf21a20a140848f0f00ca041c7d4803b011e41f407b82e50e5206c481b80a70812435466781890f5b1bfc86540a7814e12c613190ca85cb10e486941cf850a04247878065020e3ea401d808f20fa03dc6fc8dfb21a610e486c83c510021abc35886b70f5a1ca4941872b219e06d40d781b121b6418c81b826f2142021413481cf15720aa2137c11d01b2311c32382e504de12c2248c6251bb50e566ba8d730ced084e05a85c109220e5410949f382f627ca239c17908e63b7a4fac5a91cf925b666c896d17b127ce1a98d768d4f0f8c16845df8c52198c38e8df31ef601c2187c627061d0c6e1978c61108e0c6c191458d865e16fc2ee85df0d4d148e2d4863909a61632240c639067e4ca2163c2c7227e1cd42918709090125b62068b228fff03fc3ff491d93aa4d5451446d3a59a1b4c48e896d0429247648e821093e34a1c135811a92d3235413589ce8dc314f414a8e688ca31314727452f887e19420c9c1bf138900a64b48192802b007c66f4005887214bc3708029002a00148d983b293df024c5f549e5a1263bd41e29098876f2b7c1db91110a5e434228ec8d90a39209e31c82cf104e47324efd12f15e60a7c5a847f98e461c7439087f893b319b421647518ea206aa4e9cb6516222f024e8c62d1af212924d0c62f1b7d1d564a493808c330c94307c61b02a5113e1fb844f0c3231122aac5610712183c92485248a6b0d3c0114491889a1d52247c5550a0614d2137c48f0922465a02cc0591cca4494137918291a71f9c3f2879922c60fa226cc6a5247210dc46984d892cf0a7c15189a0906f20dc4b34033803a00ca4d8d2a507f91d463a88f189357466c4d949a9a1a610dc86d49a38c5e34324bec5cb06810bbe8c6815522fe0bba4bdc97f0542261a4bac44309d5063e0c7905d031e3a247ea49738cbe102a228c63708a125c62da8b3492df0fdc7c3496d96b24dfa4b5c5b9109111a630e82b90576445c2448469027925a6134800292bb262c1c6898c92b325644bf820713352266229914085e33b7c6ca8d09038e2264178420d86860ca41064683a54a100a33ac66d0cea0da2245c39f08d10d5e09d835709150e7e09d839f09150e761ce80b118190ce62e386830ac20ce2288c5b10a21256e15b8c6092b3) (q (ReplayFast.packedGroup 6 0x1965df8cbb081a2c3a02cc1651c8501562f189a280a318a40b4404b93be0a2c0258564809f26b44e282031325012e317828a808f220c562403b847a11c2019c02b00620b32008c01120f9004e1e2807b00261aba008c01121ad009621081e91b85004601d90d100663fdc86c84790022123401289fc8023011c86a803b21a200440198ff708f20dbc1dd830b21a500ee00881b500663fdc025803b206e24ec92791a30dfa1ad402780c503b247a4787829b0265013e008803b206e00cc7fb810f008e4354219809504a900ee02591e91e1e013c83180990386436407f8065008e43540088433036a025401d84ef031a044c3ff404f9e1e03fc0198ff700ca012c02390d5002210cc0da8095096a091c3ba86e9017e1b5c37c829b03b1012e0198ff70312064439d8fa88023011c86a80110862434a008d0d721b200440688f0f00a243640088025877a434a008c011219e06cc02390d5012a00cc7fb804b1e1e00f407f82890049012e00890cf0206019c1448011219e06cc86c804721aa02540198ff70076498c39487650df2012c7d4804f00aa062405c8407010e435c1e890d31996434202ac1b3008e435404a87290df203da025c1b300663fdc0c880f6804b01948fc88008023436486d804721aa00cc7fb803b21ae10fc865801121a2012c23c836f004a3c3c03283c901fe016435786b10d221c94363839108123ea404b844521be27bc3be81af036212bc83190370e9a04741a48c46804b00cc7fb90d90022434423c90db008e435401d802521be253c2228fa901321024546811120c5009600890db21ae10fc02390d52196162c868803b00aa0f5428590a11c121c640618e73004901562f290dc8023435c06990d901a200cc7fb803d21b6435c86588010d624a0c0088fa903221bfa008c6b1240e1abc909869101fe00cc7fb803d00ca00ec8658335008e435404b87dd0e761114297825f0312437c925827d0cf627bc12c8e09002206bc09a404780aa3ea4052804f0076011c05d80b8808f01e486d90d921a600cc7fb806920c6044402a8fa90312011c0c590d0814b01e486d806920c601547d490d900763c3c86b843d0832434c1e280c70312469405240c780663fdc39d88d921a211e415a8d1080f301e402a8fa90177106486b407980663fdc05d90d1088601a483180551f52436403c8021009e0ff478784af07921efc83e40798176434402a8fa9007602e40c4907d00663fdc86c806920c604443fd86d521ae01e40e58108817701540c58fa880d3435c02a8fa907be00ec6fc8dfb083202ec86d80c7031201a2063c0e3098e37ec6fc803b00aa3ea405d90db083243640638b3710821cec83e8f0f05da4342063cdfb1bf200ec02a8fa90176436c20c83df0972031c034c8411e1e040403440c781c637ec6fc803b00aa3ea405d90db083210f486c809b07be161c83e81b5018e0ffc07c8f0f01fe01a207cc57f04fa013c5de803704be078412090cb04ae137c0a240c789de00cc7fb836b06f243448698479077a031a071cdfb1bf200ec02a8fa90176436c20c843d21b200cc7fb92b107fa4344869836b20fa11e41de830a8177106426281c70ca2087c66280210a2a067c05d85bf126a460c1294055a1b200cc7fb809d008641f407d819100aa435c86d80e320c613148bd90d108f203e481b813709da152a07cc4c5022a333a071d07d00aa436c0198ff70322435c86c8109039601e436a80e280f31bf40b6405587be01e40198ff721b203ec0da819109de435c0ed80550dfa434492e8d1121a501e678780f900d3435486b90d91e1e00ec21e806908b200cc7fb803d080e106420a8fa921a20f2409f819120f901a627690d900663fdc787803d033a01e435786b50d4a1e8c36587e1206e01a471590d080d313b4787917b095e134404d80331fee00f401d806921ba434c4d487c109b6437c0e083e5219d0676787803b033a01a427e419d89da43640198ff7007a43441e48479204d06360198ff7007a10f486a8e4921a5062e0198da108360de402d83aa822b2fe43a640e380663fdc0c5811121b204543fd80e31e1d05b60d7803b0972051486f90d3035e0244035843901a9051614b80f7219d04560198ff721ae03fc17590d122f6434c25783c50f7d04260d780331fee044481b81091e1e03fc3e582eb0dce43440b684af22f5042601990371fee04448f490d10ff6240436840f7820614c2071d0d100ab0de48bd84151b720152052c0331fee044421b81bb095e45ec86880479a224dd43fd40338066011c674814080b301044004033a1ae434c86c91e91e1e0f1486b91e91e1e011c39d8fa900be1e0435786b50d4a1b2c0198475028a045408b818d206d00ce86c803309da12a2023d0d7014a43440238fa920fa066c83181af0066062427680591e1e010407f81db0dfa1a44926807a80b3011c7d48057006600ec8698ceb014a434486c80471f5241f40cd9063035e015c0c48033007602ec12f84ed007637e46fd810303b61bf492e87031a22436c02c843f2142115c02683d52196437487581e50ff902960238fa920fa066c83181af031200cc86b80a501a747a478740a589da03fc0ed86fd0d921a4405280e32141029620f8df91bf6016486589a90f21011e0238f0f21b2062486983c50f021ac494187ac808f435c0238051a3d2) (ReplayFast.packedGroup 6 0x67c4ca81d9130e04fc35989830faa076c2a7856109aa26220edc3330b361fc44cb41d9932606bc4c5819f132a1a2c32b84ca8397264c0d7898b0b6e001c31288210386153c2af85610aa226644c489950c7a195c28486170d0a1a2c17c869b08d23324349897b08ce235c29541c3932606bc4c585b7047a001a09fc6b3100e1d6434d873d067a0d74153813e838326444b0868b1142070a0d7c1af037707044cc41af835e261c00389930c4a18ac0dd89910d12072c28f898524a625843fc835e839706ec4c88007132625fc02785b9255208f44c1854f0c8236120ddc1af130e06ec150897e837706bc27681bb114225840e1c987132618942d8915722a60cd419d898312b626120ddc9930b6206bc00385df12f506be0e08999000e264c31281af12fe013c2dc86630e3a06ec8b489828377001c10681ba835f07044cc868b035e25844c98625065e25cc4c781c3132e16ac282869b0396474c4c141cb800e264c31284f50e662614230866103d626320e1c1c113320cbc70141c184d6264a0d7c1af13260fec1358998835f001c4c989970b5606bc02781f1037747844c241af9326265c0d78991042626242b08754835f264c4cb87550b82264c4cb85ab0c4a153c3178999247625cc0c88983131e12044c241a98a9e36120cfc5510b6e18943564069848a01a2033c33300cd067667b8270832f0ccc45e41938c5a371a004c107001106463308dc0831b176419b418b8a2607f20b6c5bf049d05a6287859682cb16a429f4161877611220aec3751401054631792ce828b4b340c0413f855a41bc75b92a9236e10ec0da84f6826b0c6c2c641338b661aa437286e321ce0e24280840e8257118c245411d8cc61c842fb8b6b0626135c2fe81ef110e14da08dc6290b6a1af208bc96712f5034e89380d31641045694b808b179224fa089c5b10ac6081c8a78524822331245cc840d15c1042e1c485b70ad2081c75887ea8213349c07dce7f078239b2052c26b250d00ce3148007814a001c01989c4800f03ec4e2826b139626fc00389bd071a06fc4e386570d16058207dc9c5137e001c4de838d13760e8c07d812b113103ee4e2826b13961a244df8007137a0e340df89c70ac215044e4862b0b6640ec4c080fb136e0a8c4dc91d3136a0a7c4cd85bf065e1e2c8a3896509ea2702003c0a50212042c4e280071301042e4c089c50ac6042a084c9c5014a042409586890b0a26ec31589bf207616c41c5816105ee26044da8111139219742de83fb1b3e370444641118c724bfc19c899b067e147c4db4109937e27140848511137504264e280a51302158c085800789ce270c08485630d16474c32b89b5138e18e410e85cb0bb6140c3d2845109a6001c4e0410b9392171c08540338066270c6748111070a14240c989c6806700cc4e084631056134c3ca89c7022a122409c81130ee615cc26a4115806627042698795138e16c4312863f12ca04544dc868b23a6180c4da854f078626dc19480fb137a148c70189c8822b13b43e98730822704444e189bb0ac218fc67483850a822724089845309960ebc33787d90a59044e2319117091204e467480331382134c3ca89c70c7e18ac4158227022a0fec4e88447017904464dd856108c618fc315882b0d1212242c28ce90e9e132c1c28227032615044e389c90cba143c252811905f20fec09e40338066045c08889c2806736e4315863f0cbe373c1c28193138e00cc4dd85610a82272428781190e0e0cd41f089b702260cec265868b1371045e6dc862b0c7e197c6e783850326271c01989bb0ac215044e4850f02321c1c08a8553022a18fc315811b0cbe373c6dc803325fa045c491411b8b62189408d403388c620ac32f8dcf222e0e140c989c70e8a00cc2348822823727044db8117090226d208bd1d302c104562d8862508c618ac4158227162a121c88b89bb070a15840c98541138e272441884a5089626d44db81150902270208ac5b10d42271c089cdcf070a15042ce89c8822309ac6de89ca8217272431285a922ed03ee4c089c50ac603ec084c2a3137103ee20380fb0d1604241948981138a0e242a089c9021607fc3f8804e821716dc2aa85c5053e32e44cd41098cae26ea07dc8d9139503e62608de111cd03de8f8827281c7442c88383c51e51034e294819681a326ac6ee404f92b2013a063c227069503163398609234d030e08d86de817f069c1708025820e009205dc32915a502e623088d280f3015c08b819b0279001e0038079136a0cf405c89b880f30fdc6fa82b7137211ac750864700f205f408583d710cd001e19a89b706760cfc4dc89b508d6191c6ca80bb09a2272c98b85c5000e40544e340bb87f60bdc17840b98b7a19746e080a58c42272a03cc46b1dbe05746ca84d100f21d2440687c5136e0ee4150899a80f3367c2358d9509a2270c1fb85bd10561c4403c847309e204ac1ce83070b4501e638889c30fa613ca02ac0550b62271202ac85b0b62226c03c89e700aa32dc943894902a101562d8807913ce21cc32e885b0b4e0e3c02a89f71b8e11dc3178fc480ab16c403c89e70676015203cc87310b616c444d80790db20e3c052882d14010296423832b092a0cd402a407990e6216c2d8889b14223ce409492870772360c50d87e708c21e143cc81a908f501a60808e09007e1c52033c0af04ed))))) (q (q (q (ReplayFast.packedGroup 6 0x100403a806d081613ec2688c47006200ac00e811f09762de448e406da3a61a2c31e8603007244642b9862b028210040408c47259a027403640818282280482d8a2308de056c0f689e5203613bc80e40758ae628041d1807508a61baa03ac63d0ae618ac0408401188e01d4966809d8a7206ba040c4f91f82056c2378fe0807304a46d092868027004c00140198232112c16040138c7a1a2c301854f03bd000e8e9863f0e82020431f800f23a618ac0a0800319f6004c1b9809d0422006401c8d611a8d0276054868b0ec2004c1ea837323a6000c67d809d001e050404081130c2a197c8c280b701e63f8205bc0490d160d9201cc0cf035225e200cc1a90fd9004e8e98003001e0504040863f0c5610046a38013042206ba009d2ed23a6000c040800f02821a2c02483650176482a001d1d3013a003c0a08081015218fc1dd8359026a001c085801304be00e40ce8003017e126424d813308be11ac26880191d8a3afc41b4019855e24cc3bc801902be283201cc14108021a2c31588f30092474c07c40138422013c7618ff31fb23f1c07f81b102ba3fc405b80091fda00e47f78431002505767ec83bb1052320c05f82e2826b003c0a080810d1602a43b0863f23a60dcc1ea80bf09321854089821103521fb47f84113833a3fe40c781c5043a29440f38a6681f306bc1198235033a094400f86cc817700c49668233035d02760078081015203e40a0811323a64bb404e868b0ec218fc315846d017e02ec09a83472402057460881af03960dcc09383d5241616bc0c8837f093504d6194863f23a618ac09a41c5953a2aac5348a5b055a00642058a948353084402782e28323109c41a8a0882271a2c3b0854f000e289c4b589ae81f3474c194800f0282020431f862b01f2044c09ad229026a11b40e585af0c3a11ac19090450e6d044e00780a90d161d8404092ed028203e400391d3013a18fc1a3834502260576966920b0b5e126c30e85831029044e0d78c1107aa17647fc8ff5043a081c4ea40f9a3a64bb404e863f042206bc1b980bf019f000c10880cf1fce0b8c41b40cf8fda2c9c10e8f92817f33ec33c849a813b07e414981d681031a2c3b0854f001e474c0948081091a0d0474092870b6225f448287530fae17a2040c68b0ec2153c00791d3070a0c241a08e81250e16c44be80f880eb11bc325403b8352050200cc2070b6e0e34163400f801e006404092530c564bb4198863f0d16195c3ec891b1bd646248e9846d0422033c6ef803b038a16bc24d846309860ea40ae86c1068a01d4375403ba6fe108c7484019813a006431f8dea80331a2c32b8019017e114c198803a817f1a2c26583310c5612dc32784e30eb61b4c9bf820f08ae064408382710b8502063458080813b1a2c19892ed12360202036c11f14850096108802480331a2c32b84cb0a1e006422983310d16195c01dc4cb07461f64375813e804b114c09f804f1e0e42ec1e490c28033197419884b70c9e138c8478571004a115c05f909d020e194400c85a4801f003c003803b144e474c4eb91d30386284c10385b10d1618fc301854f022604a4504838d00da149408587bb0f7a1c1438e9335135e456c209809d074a088c50e83e31459044e1568113071a282201dc03b000d07661b9875080770fec345863f0c06153c51382070b6200ea007c00f0a4e02a6345863f1b95009627183310c9e423c5d8845701520092007c007247e07648e983bb053e153c4ce800f1359076691f854f000e07643458319066a47ea0ecc1d923a627520ecc5031bce1ed43ea85b10b9617a2007c21d055a18ec2818de70f661ce436d82cf05a614cc24781bd05221734152800e839700c400e91bb093d070e31f874083834b3471c41bf837e25b20ddc2ff13e2401a0dbc2a313ed06be2fc8245047e3f9a0d4c46308b904ce5138977046e2752097c6590221045e15687b923f9042e0038085081a279a019c19f006614244f4810b23a62734042821d13ce04bc17a410b93ba0a8c042403393ce00cc003813f022e042c10485b9109246740948385071612344f1410b8216067a019c9e1027e279c1c485b70352001c01981170d3e255c4cf85bf026506a64f08033022e27ac2d69362822f045c4f3419f93ce16c423f89ec822f158c042410b821618ac344851f0b8218fc2c2804906ee423c8b691470b82021408a820708aa24949668da90046482c5af8497080a0fb487781b7254d042e344813f10b615844ac810b022e0e141c5819e822f18ac29283ef0f7a267c38e837512c608641648309134d042e09f808512b2158442d89a507120fbc4cf8117041a042c4ce419f99d2269a028c5b500a104fe0428a01081a001a097c207000d02164c981af131616dc042847f133102164c9819f035e04fc4ae898d131616dc0038625103e206c8ce855b041608041878507026204bc34b86bf010a49620cfc1af132604fc4ae898d131616dc003830f027e23f40948993035e262c2db86250a9e257431f860324b202745b7413f835e262c4c9813f0376067c4ca863d0386153c0d486030d1607044bd41c3932606bc4c585b70c4a04fc0dd86630386013c0ff8961000e4e242a0899704ca30444c387f9130904fe4c981af131616dc003813f1332157c0e88c5d0f8d04fe0e5804f03fe264c0d7898b0b6e001c312881f1042) (ReplayFast.packedGroup 6 0xe40cd801b005a01242ec85750492014c0ee880f1089014e19a827104ee07fc33a880f10a5010e00d82fe80733684024819b0fb500d68cb851702d900be426826b0fa100b600d8745005a09ac016802b19d20e140df402d80562c5400d8a2b140e18cc2d98b1d06b500ae00d81c2805300d42df851700c5008e22583248037118c00a8039003600a458a8ce9072e00ac32f84030046191c24c80610c8e055c03a82dd05dd00ae00d862d19d2191c231830c805318b42318647002a00e400d8029005600b4124857b00a60f9a016c925110100a63a784630c5a00a432388f7003500a600d8015007200ac01480351b463682014c463255a184c3168ce900522d5c672888b00ad00a632f86130c8e03840c380d700520b6c16f8224805315f42a4401b8072005432384630c5a00bc00d8097005a19a430f401b8052074c674839708c60e7c6d08139003600ac323862d006e010c8ee83030cce1a1c06b4043802a074c6748da1005e006c01580390c8e01241818b690086469c0cd827080872bf40b88ab90aee2c7403c402f8052074c674839708c60e7c6d08139007200bc01b822b0315006e6d08015003600e40218ed300522c541108df500ba151c1c0929b04e101762318647093218b400a80430c8e00a458a80390d06006c769802d044204ac6fa81fb00561d342c8875f0aee2c5403b4043802a191c23186670912121c88b804302721e3c24c875f00e9006e0148b1500720054231862d23ea17240ab801b0c26197c244937b1116008c02e917f0ebd006e23191f502ae00e43168da10036445c411401b8052118c8fa815902ae172400d80e501ce20f409e88bf09d500a66d08039002a191c231862d00da199c769802923ba020428c837b19d1020601c806d0cce1704231862d010100a603685c10cce00e4231862d0052020670783a680f317640694029802a00e403686670c8e00ac2e0857500f2133c229878d075e00a203cc62d0d0615d43c6807791b201da014c70f005101de2ec896d05d2430411d851c80eb197c02e83791b5101b6024827280bb035c905802280af035c8bf808680573684231911719d200e400a804300561994309865f0caa015c05a835080af118c316932b111500ae6d08ce908c6445c01c80430c8e18b41bd90bd00e24bf402e866d0c060f3c3c1803908c618b43238ce9222e3684021802b217a01c402e866d0c06126497c8c61002a3b4c8238ee30a9e2a84280812904e22b2402b8aa1070a01b47d3855b138901b6550855b187231449a28c4280bb012431684630c8e368485e827280af001c7d38110805700e4323862d19d20dec7698da108c6445c024804302721954015866d03ee09ca021c6c3027900e667482bb057200543a784850086025c01b8399072e4a5c02b805d23a6114c2be803903060b6416b82d51e9a4544898914d2136413487a80ff012a10c45fe405d80ae1d3c15c82bb0086025c01b839707320054323846300ba36848b8849900f2056417382d908ca094c41d85790cb501763a782b90576010c04b803700ae0e5c94b8399002a0c0c01cc4530afa1c3c01c802880af1d3c15c82bb0086025c01b8397252e0e6400a864708c6124c47783af09c602ac2c2845709fe14b401491ad0071010e3a782bb056e0054231804305623684267928d0279010e32384630e9e0ae415d8057006e126416c82e700860e5c229892501122ae4296898880af0aec3a78049231204f46d040438092118c2e09209018d00e610b9233045a1a3a014c2490aea20fa00ac0150072010c01482b90576026c49280368087183c00a4029808601742df8028808716fc00a861b00860084231823100ae018e2cf81670b45015e00a82b70086065c15d82b90c3616fc323804909d236cc957800d04f5010e00a82bb0572186c2df848d090a168a00ac0151b4100e602487f0805700dc8c4813c802b191c32e80150b7e0124231862d014e20741c3802980ae0a1a00ac65d178e3b4a009c04300560054009815500060dcc128806300da01d40b8812701b2037c06e81ab086a27c40dd80390052231a03ac01306e6077433a8e2d085a007c522406d86e62f240d689d906d1018e246839b1791010e001815506e609c446c8999053e26ca01cc9f1018640147f5826912a100ae197833124d60054009815506b200ac00f8031231a03740bf815b15621fb47f58fa1206241e41b180430362018a015c0131c5a077200ac01303ba00ac19880148057004c0ee867501ee004c0aa83690d1a086c0ee8335005600e4135806d071e2bea036c15500da2c542318bbd10ea18bc03b406da52e43945b040398026077401c8015802a38b201cc21b0026077419a83690d1a04a4001806d000e00e460c406d8026086c0ee833500560724094800300da2e442da8075182647149cc82af09a224845f6407589a64e62036c1290436000c31c811712e20dc48e68827100e17c4359402b8252000c0158b41166a00e631c8116805709ac4d6401380060bfa007c1d90281000e042800700061a2c31e86030ae6003c8e98013007200ac045878d0112014c0d680df003e3fc411782391ff100ae015806d0c7a4bd2036c03902821a2c31e8603005615cc50091d3142227544bb91fd0e6a1c248fa845f11720c4423e402b80721a2c31e86030a9e474c31591190282)) (q (ReplayFast.packedGroup 6 0x2bc199818901820004046809101260c942df86190052186c15b82bf001a252c2d0832320ce09b446f8007071a0a5c670905502d604dc81240998122024c04c86190efe41a204cc095013a249c779892e812f010c04b8091012641a204bc77f1d41022e0488093120e23b42d98089862a2312021c091012a024c044866d012e022c0bd817900860264486894d0222164c82c8312813305e4021817b016a0262021c0af0085022e04b819b016a097c0c48091012a023c049808b0e9a02f405fc0bf0ef635f448388f1124e065418940bf8122024c94980bf12160c4c47a40bf8f2e024404a8d86817b030400080c9019603340488095121a24a44a081110b6604743138dc91b1a04dc6b6408b812e022433680af02ee022c0b481528117024404a8093011625344a080bb8b261f343868d3b00560192045c0b50116027604e806d1289027604880951b0e1e743728dac812f022433280b50a96027404b40a982f6026204ec09d0112152c332866d015e02d40548587051a0fe40b481f50a8502a6044854b016a02a4332854b016f1d34315863f10d612744d880f1102502a605a8029015e02340b981771fa600da04ec75d0111025e04e808b012e05cc0bd8fd3080502763158091012a024c486894d0b261f3c380872110160c4c9b6811111be05ec32082b70d05026604580978122025404780931afa1dec949806d11fe0c4c48c408b812202540498907125e164c77987cf124e1c840bd831311e10226199862b010e104433b408181020ccc03b808791621a5404a80931b02388476880ed1c4d020602e883300f30a8441240778822423a031ce77116101760018955082201744af80631b6e1f3c3e6872100f2230403b8087120624f4330819280f336dc3e787130b56227c04780930409017646d80791182023c049841101020ca448187c90e8e0a6402e408180f22304040865d00c61a3433b4081811e024c31688db127a2554043871f0e2d01e603c886f00c61a340478093065e23442df893d010e1d2403b89030102451c0628d3f11b605f449681311ac902064378091012a023c4a38d3b0f421bdc040408780f221bc048808f0dea02066b188da80f3018c0468091012601e404088db010e257c20e89550c0a16c404483151205022613685bf06cd021e46d8079066a025404989551b6e1f3c39087c912060d0c47486391f39020644f829f118101e62b8806280ef1f2446d406380c6210c00188db128e024404a8d8709a61e6c3d0870d237a1c8440687c9120601dc4af8df511d218e45ea8681066a17142ee88c1266a227a03bc0951c01018e001806280eb374c3a3406f8e0a40b2036c095011e024c6be8d930b25018e46d862900da230403786630e26018a037c5b5118101b6314806d0ef61b94949869f0f92240c03789310b6e2552037c3b90b52257a036c629012a023c0498d7d126201b46ad895e80db024404983b912060c542d8895480c7023c049805d8e2e2552029c649005d00ee8ae8c7305461d8a01ac6490095008e2da8b30803300bc2c085c119d200b401186fb082a00641f884f88033008c04d802f044e16043a78da119d2006c02484630c5a197401d86430a1e20c401a8018807733a40178023082a00b404d8227007216043a78da1003601242ba824909f2139412e818506a60c044b4910c804700bc2e08da10072006c01185a30c1a00ea011c01b007200bc2c08da10046014c272825d00921d3c1138097030a487c674841f101e2354180910880a700bc674841f09f1008e00d805d005e17043a78ce9005a012431684292306096c0118d8900a6203a02ec6610a69008e01780390b021d3c674802d0036096c27d8d89208a19940298e8d005e089c2e0802d0036118c31680c700460d3c46a818d0c86465c14340538b82010e0b485a2805f006c17d8da1007200b400d846300a633a471b92fd26060df4017806310a2010c02e8566808733d4024815300da010c6008c5f192a328419e86a680db04a40368fc10302469c60282ab0d6647144038b9113924db45d7406d8a5a13e42728181234e3c6c5e1405d869e235402e406382a6203a02ec0e3112e4422017c039005d015e014821480a742248438da1005a422c44b8ef1078a159a021ca0104d6323a01cc043009200e40d240438056006c02182ff00d9010e00d805d0c5a00b401c802b00860124231835700a6121c02b85bf027205a4031882f0c86248c03788ba80db00b401c802b0092118c1ab80530ace15640cc85751031018e03180bd069e0c040948f29221604fc003819f079a3f12031c34f06022354071813e80af0174024802d0072118c1ab80530056006c0318301101e0d3c46a8f29221604fc51889db079a015a031c05d08c6121c024802d00720d5c0298043027200ac00d862d0b22018c11389230c86159c2ba81a11f8206e4229815b051d018e231804900720d5c09c801b00ba20bc01b8487005a163c402405d88c604e401c801b009216bc30891a680af18e40b24053810e04140d340438036118c305845c8073006c2318cfb18b6012400d8da10336010c04c813b0272014c25f803900ae203c02e80630cc2235471840638132368409d8139097e066c00d87ab00c60b040fa827080c7026409d864308da112a02ecd5d069e0c743d540578cea09da029cda10086) (q (ReplayFast.packedGroup 6 0x1cbc3778091012a023c69d805b03fe017401b80251ac60b242178864806f07fc024801d07720fdc3a1872f0f6a00041618037005217ec60f862f0a41017604a80910f3234ec3a186ef003a005c1ac808f124e23243e48d6311e227cc430405b8002236404a80910f3234ec02d800d1285016e00e83b9009200dc05a833315b1012609288ce8057005c01588af053a223a015c02b0e36005c047809300921c5c14e887a809322b4451809501221e6469d88b30e861bbc00e808f0f92358c453844f10ad010e20388d90001007600e8043012a024c7954043803a16c4000801706b2203c0a887e7218e24e43da809101261d0c18988ff056e18bc0438876802f000400b8150806f1d0c3778091011e1f2401b4029919e1f2447c4025812202540144017802e00943f3803300860004135874b0e86025404788e112a6016c47c8049044602d46be892a80b702440498316809321a43f387990dde00040488095011e233c6b1893711a223644a583b91b0e250a021c5a926ae000201bcd6310b900ce000826b005722dc000826b053e2252014c8cb1a762332012c0170fce04943f38743119e1f246fa88f8803b254c0008095012635440a8401792220036135800180ba20cc15088250002210c006804910aa1a243158376801b2154344800d0122025404980170f9a1c3400e80250b52354a012c00d012a024c7958942802f2154344800d012a024c00b8593003b024404a8945175a12f200bc09501261e5c2c9849112a5000600088170122025400b8d4b0dda1e5c6c386f7001a00ac4a1401780ba20ca006c8550c56000402e808d001a005c01283b907ee11ac0a38ea11b2a25bc6dc812309a200c400e89090976189c42589110b9618dc2d887b6804b005c02e89071b5a16cc3728024802f024404980170052352c376929306261bcc37286f7001a02540478d7d005624ac1dc88f8805718941af40298002205a00bc00d0b7e2154315800100ba0244047801710be24343448d6b11da23143e487490dea358c484930b1b71005e42a8dbd0546224a006c01700020254049800d005221b403a802a8053024404a80930052352c37986ed0e024a4c2c9831311fd00a602e8091012623b448c85a90111003600b800d005100ae000805d0122024c42e831310bd003604a80930b261f3c390802b00ba0032015c0950126164c3e7872101220c4c0198110805321546de894c802f215400080630656005c014802b006e01dc4a64037812a024c2c987cd0e0a36b441c402b806e16a4036802b10c100de436892f1a961dbc6d6402b812a024c6a586f30dee1c040154029802e017448c806d120d005e02e80950126005c48c85a90b261c04012c3ad1189005e235832b002e17cc2f588550002018c2e0908f012a024c8198024802f005c26888550002018c19585c1211e000404a80930086028c2c9401790aa0004031832b0b82423c2648029006e005c021c86d129a07546a586f70f6213ca01bc00100c60cac42a85c1211e024c2f585f3004a171c4fa4025800221b44a68d4b0dee0092014c00100c60cac42a85c1211e0254014867d05a221b44a681d523a2352a014c4c9002e213a012c6630b62254a00bc3f310aa0004031832b0b82423c04a80930b52164c7ce86dd066a129c00b903b0fe9005e05985c10e7e4abc1d080ad0855000642a805d010201bc0008017116a0a744494017800201bc0148017004a22cc14e8890804b00940488095114a01944614025867a024404a8d8725962f5200bc0010422010c19682b7063e0004014807905b6469c0bb8641002e1984315808d11ca00941838037254a10442d1402580860cb415b831f000200a403c82db0cc2023c0498025009e3e7a012c2cb0182033404a809306e602c402d8025219a3c8c45490b0804b008431582f3082219dc329912b004901e615b86410cc218ac04a808f012643f47d692a500f202c417990fe80f3024c04a90fd011e3eb400590fe8053010c0008017089e01bc15088a3115a18a4014406f8002010c00b88ab00de242c22789070b76231431487af1b5901be486800111562314048809500cb046c3868d868087000403c8001115623b40488093118a355c1018884805716542f68662801710646e140018002010c032800b005600049298093011e1dac6a080b680cb00041998065038e069a032c02b000225d4021400b80560004021806512ea002a032c091011e024c0b98f80801701942c7800103120304005808f012601bc7da8fad10223e447bc88031f6501be0138177000200ac032862b0d8201bc57280e900be2dba037c043082a088c7e9808280cb0194015800100de088c2ea406f8002023c049843d1f6101960008043811e0254037402b80020ccc015817b034d00ae0158043000240ec0328095011e024c1fb8fae80cb0194048809312a623fc1f589c880cb02540498d5a8087000419981a70056022c021806480df024c7d740658122024c494811100ca16cc189862711d5010e05480010b7e05e4015833304f238e40d5402980de36b2006c8ed0f922312000c0b504be030406480cb019a024404a8093012e0004006890d1252250408885b3062604743a485ef1ab100360488095011e024c05f40018086025c05a8091012a024c04c8929128216cc00080bb1299000605a89290156) (ReplayFast.packedGroup 6 0x4b3412f824d003e078400481011c0e0a048da929f248e1c9c35782a906b200f41dd856f005100f6316807d007a050c48940338002001468f823f1c0d00860028d1f0002001470380110c5600040108041007e149c8df92470d5e2acc2b78032808300146f440218042340411f8dd4804309141b04011800a18ac0084001800a18ac00080118aee002e58e8e928003001468f800b006600440028021000100ce002862b077600a62be8e9280430084315804b06b208442938e951cea37a41428245007e01ac35786b724721cac80f80791d06245c6a740018c56002c29380051d2614f42be83bb000239d2008c0051a3e001473a800b000a0044010c53d1d25004629380050c0a180431585450afa0eec0088001820218ac74a8e63050a000471d82ff05b60b7c72881bd1b2100463398671024209ec48b8de91d0600fc0b7806a8017153c2938005001239d41e3813f07b2048412581010ce618ac3388de9007e34a474189171a9e09ec13488c71355002668f8005806618ac0c180050ce619c4139801100820a542208033013e00143398671168a0114014810700121dfc00580f500420b840ba8878808b00cc317862b008e00ca014c0291a72098469f40418066153c30286010c56151458e40118066153c3028601002100de46c801680670104002862b00663a646f6808b0aed00ce00280410066011402f83cf009a0eec03086af006d01ae122807e80c319cc3388273079e0eec91c806b00c2386464f8e1c80d70eec6f28c9f1bc501861dd862b048a040413f826100fa1adc39582a906b2012a02fc3bb1be20f6c73f8245020200fc03e86af2472407c74580611a050116019804107760014339866b0ce201146f883db1cfe0914080803f08ee052c1ca8e8b00be0222022c527239500ce019862b1a4e15dc30388fb23ea4be46854041827e001431580410afa37c403982450c5a0e8c20f8407039e3552020c62b0afa349a019c0410a4e001402283bb006634046f88de5079e01346f18091006f040403d4033808a0eec02085270066349c6878d17079e01ac689836d011a08e401b8d04811b00cc0228d27079e344c0208d170776149c0468d051e2246fa046cd17079e344c1b6806b1a1e0eec29380378a7a34ac21c83b324ba023c01b8cfc806701141dd86730cd618ac01f80331c960914080807d0d6e1cac1b28dc50f4e012a019c045011a0f3c0198e58811b00fc02080450776149c1ed808d048a040403e86af2472491c8df8dff0a7a3abc737408d86da00fc1dd8527048a040403e86af24720ed2045c3bb0a4e3a646908e79079e00fc12281011cce01f41b686af2472491c1d984391d3614f470581e325690116002862b027e022c022857d1d31011609f80050c5a02346878d17050601ac1de8d130746105420f84071a3633bc218804501fa09a40a6808f836633f2046c13f0ce618ac316867107920f1472f83a3083e09ec6a4826902c1022e6808de5078a37b2034c47707290186714857f00d101068e58d27000a37c472c8041009a3744122810100e601f435b872b193a38a2026c08d1a26013468040418c5601041e78574808300146f88e591cfe00ce693803f048a0a0c339866b0c5a19c46e881b3006610c4745891706f210546aa878701420e52019cd27020200ca002c061232a0012008c54922e9001604583bb0ce619ac338808f002239b473f804106da024c1ca80051b2e025c70880950d622aca04bc6730ce207cc1268210812b0404339862b0c5a384411f8e290fe60d34165810d19f64dfc4f840938c5a48bc7088e3915660434358834d1c5100160808b2d0d5e1a9400282cb029d001673f8093000a33dc708400582022cb435784d91d3e1a94087823f000a33e47518ab51cb1024e302860123d61a642a440118c5600442bb92cd0ce619ac181809324160d92049c60723e9023e690862d08ee0704679408b827e3d1c04540898c5a0de420a83aa80230044719806180c219cc3168671042224941d5841f04ed00460ff862b0422342c02080891c8215f42bb83bb0a4e38d40478011156602463579239193d023e08086e11c8a10e468a408984be18ac316824b1a462b5435885e7250618bc58f8b13071a08645858767148202d46a1407380e6022407d408d808200fc6f1408b8212022604483cb1a2d02261df83c71a25021e315821101a1020e4d58d5e810302ac057895b056e0d24192826d02ee0c1a015c89d00550036269800c80f303f413482a880ef457c0988c15163244f4668407582a21f9c39780230cb221c2037c09b188901b615e91a680cb04942da8b6480c701549a8405d85fa04bc003405b9b421b62029c6490ba100ae8378eb708760cf415687230e3a1aac1ae9165236e040c0da802a80930cb424a404398de2bb42068ba2804716c4011400180020aca01bc00101a900ce00086c48057000427b402984d2098c6ec4025847e092c87c401d816a2ec200bca2b000e10344cc400d98c20cd48a180ea8003000400687e702a1003600380170e861f24006872f003a0094453802922ca005446e40298e861f2400b8029040e21fa012c7430e36023c04987170051005e019872f003a005c608801d06560ee40ff82c9058604a4155832510c637cc0a24017801a005c000835900a50036012800d126d0096021802b0f32)))) (q (q (ReplayFast.packedGroup 5 0x236403785bd0036017462281cd07ee002c34d83e90172008c03283a12129006e46c800f006e006c135864910b219242be80330b7a18bc042811522463d4416b8024806f18bc1358b15071e018a007c0330a1e19743d5800e80671fdc1358a288063243c61f401fa59e1f9c397801f11b100be2688267001500ae22683f5084900a63518a4c803b000c00e8036804305ec4f9921d0b22052424140118b82004200fc9490cb1000600080a680330004367401380020c9a008c0011b8d0036008800d1752004c09f8bf70ad61f8a006c00d002200d2006c0110c92004c09f801f000a299c5c6800d17ce243c06d801918290036002863111c6299c40785bf0c9200bc231801918220ee442392ad182a002c225800c803f00e4009c011027e1b6400f8b8d002204fc36c801f175204fc36c8d83067a004a00fcd830fde1f948b189d5005627da008c13f0022007c13586d90c62216c6a6401f800e09ac324813f003e016c4ea8129030604b200fc0070e5a09ac4ea4011802209ac32490e5030615f402940118022236400ec001083a1a3419785c1003a1a7405a858f10fa1e4c5ac91608023000400f862f0d1a0cbc003802111b21704008887d001600a496787e70e8601640854029803e1ea2010c62f04d6299c55682ad259e1f9c3f2916311b200043a186310d1a0cbc31185c1002221f453c800b23de1f0c19f91010b1212ca00fc0010839002e003800b0109004e31187e70fca1acc8b185e30de10046000851e801f01544d0400b881a286a004c51700620af403680ef2251001613589f7000a0b2c407857f04d618d432480090016003c75b867f100e20243a1873d163a277c2fa825f0b7e45cc0088ea90f3e15b401d8ae2801f09ac004800b001e4af426885f5002319240c184f9089a2362007c33d0c6a1d5c90c84d10a9e19242e98b1c801709ac2f04009867a18d4311864d1a1a1f9c2f186b2800b0cf42ab85ce800300043008607093100060008605000a004400486010c5619c41ea85770a9a0554005867306e610b413d804b0026236416f80868013002400280010ce619ac315862d0ce2003c8f58b1d00d1002e0088005000218ac1e983d123d6002a008c62b1e8e060c0008011112e0024339866b0ce201a2008c0050c563d1c8f582491d25002631580090022060c74c40119e8e0026000800907aa3a3a004c0051d36179474c4005800219c4339800511120842002c00508ee002400086730c5619c46f689ab06e609ea002c0010ce618b400786710ce6001413d80090c56020a004d1d509a2171431784e0800b0dcc000c62b006600442938001000a19cc33880210422) (ReplayFast.packedGroup 4 0x2c00c84a10bea37f4686401984d60a7c5b2400b802600cc2de800122e617146c187e522c609ac2868acb09a237f4133912d0015004e00486490096004c2ce8032802700cc00c800104d600342de8013162a0e3c1358001001a00cc1c18643001202146c187e522c615b400d8c15000e01445b9401b80163eec89683350b8a08a4024401984d600040068b15006616f40098009010a0a7c014400991b200cc287801902a60cac3bb826b0002003432e83f5001220b4008844b06a90026929803300320ee4005850f04d6000465c85c5065600240118eab0a9e13842698a22803300cc000826b003632e42e280850ada197446c8011259e1f948b180191bfa138489684d100160fdc26640238a1e08bc2eb89348037000413589cf0033021400c85c50ada343200cccb90065003e31181630d35000646c8033001e006c287806f0032009409f865d057618743228023016a0ccc0388001035500962de882d0056116a011c151001e0adc012801b0066197400c8011004609ac0218bc100622a6a011c62f0946018a00cc26b0066003c15b801b004a16f415581510fce1cbc32e8649009600644d0802300ea0b144e981310fd90096019850f00de003c15d82b90c3a031a00dc00f05760ae415b81510fca458c3f387990e5e1fa4019850f0c46)) (q (ReplayFast.packedGroup 3 0x19c02b400b80660014005832d07ba0204111400b9bea00d2002c00700120004019808504d6002c009800d000a306c008855d1f8a1f9c5f3872f12290046000808504d6068c60d400d80660024135800b001a00b432e8013000e00043248b1d025a07445338c0b0b6601dc0088c02802709ac004800b001a00b4052400b91b200cc00480150c5e0004324857704d64a1c0a08009006619743249021200e0e3c0088302801302141358009053e2cc2004c035009e02142b6826b0f122f3414f8b3d1bea2d22000c8d904d6000400680090c92002c226864f0095002e00980330b7a00241358001001a45cc2e28b15010a) (q (ReplayFast.packedGroup 2 0x2142b692cf0fca458c3f4800b04d6188c0078db1195a17fc6314011866602d43ed400d800202142b692cf0fca458c004800b000a00cc135801d11b2001c00f8c4f0222172c824912d005d002e0008005001600443248577001a021410882ff21d500461198293004d003601985bf000a48ac0108c1124a6) (ReplayFast.packedGroup 0 0x1c042840d036e000c00b8005001200cc00680110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32660 : (runProg 6 (evenMask 217) (s32660,get4 s32660 0) p32660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h40 h46 h56 h63 h64 h76 h80 h84 h85 h90 h99 h107 h108 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7129 u28 28),(R u1 Z4 1)⟩,⟨Z873,(R (R (R Z4843 u12 12) u76 76) u114 114),Z873,Z873⟩,⟨Z1921,Z5452,Z1921,Z1921⟩,⟨(R u121 Z2949 121),Z6420,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4136 u84 84),(R (R Z7419 u80 80) u108 108),(R Z166 u12 12)⟩,⟨(R u24 (R u7 Z1135 7) 24),Z4980,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R Z2161 u46 46),Z5633,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6652 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4408,(R (R (R Z7648 u28 28) u85 85) u108 108),(R u24 (R u7 Z340 7) 24)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5133 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3489,Z6798,Z3489,Z3489⟩⟩,⟨⟨Z647,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z647,Z647⟩,⟨(R u65 Z1704 65),(R Z5314 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2720,(R Z6188 u85 85),Z2720,Z2720⟩,⟨Z3677,(R Z6920 u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7168 u108 108),(R u65 Z23 65)⟩,⟨Z940,(R (R Z4881 u12 12) u76 76),Z940,Z940⟩,⟨Z1966,Z5504,Z1966,Z1966⟩,⟨Z2965,(R Z6472 u85 85),Z2965,Z2965⟩⟩,⟨⟨Z267,(R Z4184 u84 84),(R Z7491 u28 28),Z267⟩,⟨(R u56 (R u24 Z1197 24) 56),Z5032,(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨Z2254,Z5703,Z2254,Z2254⟩,⟨Z3326,Z6708,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),Z4498,(R (R Z7761 u28 28) u40 40),(R u65 Z428 65)⟩,⟨Z1496,(R Z5183 u84 84),Z1496,Z1496⟩,⟨Z2584,(R Z6014 u108 108),Z2584,Z2584⟩,⟨Z3534,(R (R Z6822 u85 85) u99 99),Z3534,Z3534⟩⟩,⟨⟨Z695,(R (R Z4771 u12 12) u76 76),Z695,Z695⟩,⟨Z1756,(R Z5341 u90 90),Z1756,Z1756⟩,⟨(R Z2769 u85 85),(R Z6248 u85 85),(R Z2769 u85 85),(R Z2769 u85 85)⟩,⟨Z3741,(R Z6949 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4022 u12 12) u76 76),(R Z7265 u99 99),(R u1 Z39 1)⟩,⟨(R u24 Z977 24),(R Z4919 u84 84),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u71 Z2013 71),Z5549,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3048 121),(R Z6562 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4247,(R Z7553 u108 108),(R u7 Z302 7)⟩,⟨(R Z1282 u90 90),(R Z5068 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2332,(R Z5775 u114 114),Z2332,Z2332⟩,⟨Z3376,(R Z6733 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4623,(R (R Z7808 u40 40) u108 108),(R (R Z489 u76 76) u90 90)⟩,⟨Z1574,Z5220,Z1574,Z1574⟩,⟨Z2652,(R Z6056 u85 85),Z2652,Z2652⟩,⟨Z3589,Z6861,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,(R (R Z5376 u90 90) u114 114),Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R Z6316 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3787,(R (R Z7018 u99 99) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R Z7316 u108 108),(R u65 Z71 65)⟩,⟨(R u24 Z1077 24),Z4956,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u57 Z2089 57),Z5600,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6604 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4347 u114 114),(R Z7601 u108 108),(R u71 Z322 71)⟩,⟨Z1376,(R Z5108 u84 84),Z1376,Z1376⟩,⟨Z2431,Z5878,Z2431,Z2431⟩,⟨Z3430,Z6761,Z3430,Z3430⟩⟩,⟨⟨Z605,(R (R (R Z4733 u12 12) u76 76) u84 84),Z605,Z605⟩,⟨(R (R Z1653 u80 80) u88 88),Z5269,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u56 Z2678 56),Z6116,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3620,(R Z6891 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z4815 u12 12) u76 76),Z811,Z811⟩,⟨Z1876,Z5421,Z1876,Z1876⟩,⟨(R Z2877 u127 127),Z6368,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3837,(R (R Z7075 u80 80) u99 99),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R Z7141 u108 108),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4854 u12 12) u76 76),Z882,Z882⟩,⟨Z1931,Z5466,Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R Z6432 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4142 u84 84),(R (R (R Z7448 u28 28) u40 40) u80 80),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R Z4985 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z5639 u114 114),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R u126 Z3302 126),Z6664,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4431,(R (R Z7736 u28 28) u40 40),(R u71 Z367 71)⟩,⟨Z1459,(R (R Z5142 u84 84) u114 114),Z1459,Z1459⟩,⟨(R u57 Z2516 57),(R Z5984 u85 85),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3501,(R Z6802 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z652,(R (R (R Z4756 u12 12) u76 76) u84 84),Z652,Z652⟩,⟨Z1724,(R Z5319 u90 90),Z1724,Z1724⟩,⟨Z2732,(R Z6206 u99 99),Z2732,Z2732⟩,⟨Z3712,(R Z6927 u40 40),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7184 u108 108),(R u65 Z27 65)⟩,⟨Z956,(R (R (R Z4890 u12 12) u76 76) u114 114),Z956,Z956⟩,⟨(R Z1974 u110 110),Z5513,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6486 u85 85),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z284,Z4202,(R Z7497 u108 108),Z284⟩,⟨(R u24 Z1203 24),Z5040,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z5732 u114 114),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3335,Z6715,Z3335,Z3335⟩⟩,⟨⟨Z440,Z4527,(R Z7769 u99 99),Z440⟩,⟨(R u126 Z1530 126),(R Z5196 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2619,Z6024,Z2619,Z2619⟩,⟨Z3548,(R Z6839 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4776 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1762 u114 114),(R (R Z5346 u90 90) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6268 u99 99),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3759,(R Z6961 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4030 u12 12) u76 76),(R Z7275 u99 99),(R u1 Z43 1)⟩,⟨Z986,Z4925,Z986,Z986⟩,⟨Z2058,(R Z5566 u114 114),Z2058,Z2058⟩,⟨Z3071,Z6572,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z307 7),(R Z4271 u90 90),Z7566,(R u7 Z307 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5075 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2342 u110 110),Z5821,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3385,Z6740,Z3385,Z3385⟩⟩,⟨⟨Z493,Z4644,(R Z7822 u99 99),Z493⟩,⟨Z1590,(R Z5229 u114 114),Z1590,Z1590⟩,⟨(R Z2663 u99 99),(R Z6074 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3595,(R Z6870 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1833,(R Z5393 u90 90),Z1833,Z1833⟩,⟨(R u56 Z2828 56),(R Z6325 u80 80),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3805,(R Z7049 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4099 u114 114),(R (R Z7338 u40 40) u85 85),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u24 Z1088 24),Z4961,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u121 Z2119 121),Z5606,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),(R Z6616 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4363,(R (R Z7613 u40 40) u99 99),(R u71 Z327 71)⟩,⟨Z1384,(R Z5115 u84 84),Z1384,Z1384⟩,⟨(R u107 Z2440 107),Z5918,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3446,Z6771,Z3446,Z3446⟩⟩,⟨⟨Z618,(R (R Z4737 u12 12) u76 76),Z618,Z618⟩,⟨(R (R Z1658 u80 80) u88 88),Z5275,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2682,(R Z6130 u28 28),Z2682,Z2682⟩,⟨Z3644,Z6895,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4821 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5426,Z1893,Z1893⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6382 u40 40),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3860,(R Z7083 u85 85),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3895 u12 12) u76 76),(R (R Z7153 u40 40) u99 99),(R u1 Z15 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4862 u12 12) u76 76) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5482 u114 114),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2957 121),Z6442,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4159 u84 84),(R (R Z7464 u80 80) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z4994,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2234 107),(R Z5666 u114 114),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R Z6680 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4447 u114 114),(R Z7747 u28 28),(R u1 Z392 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5151 u84 84) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z5996,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z6809,Z3517,Z3517⟩⟩,⟨⟨Z663,(R (R (R Z4761 u12 12) u76 76) u84 84),Z663,Z663⟩,⟨Z1734,(R Z5325 u90 90),Z1734,Z1734⟩,⟨(R Z2741 u61 61),(R Z6214 u40 40),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3727,(R (R Z6934 u80 80) u85 85),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3996 u12 12) u76 76),(R Z7205 u28 28),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z4899 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z5517,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6536 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z291,Z4221,(R Z7506 u85 85),Z291⟩,⟨(R u57 Z1244 57),(R Z5058 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,(R Z5741 u114 114),Z2306,Z2306⟩,⟨Z3352,(R Z6719 u85 85),Z3352,Z3352⟩⟩,⟨⟨Z459,Z4547,(R Z7789 u40 40),Z459⟩,⟨(R u126 Z1542 126),(R (R Z5202 u90 90) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2633,Z6030,Z2633,Z2633⟩,⟨Z3566,(R (R Z6844 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4780 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R Z5355 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6280 u108 108),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3764,(R (R Z6977 u40 40) u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4036 u12 12) u76 76),(R Z7293 u80 80),(R u65 Z63 65)⟩,⟨Z1038,(R Z4937 u90 90),Z1038,Z1038⟩,⟨Z2074,(R Z5573 u114 114),Z2074,Z2074⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6582 u40 40),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4292 u90 90) u114 114),(R Z7589 u28 28),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z5838 u114 114),Z2401,Z2401⟩,⟨Z3412,(R Z6749 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4676 u114 114),(R Z7835 u40 40),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1602 u127 127),(R Z5241 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u56 Z2667 56),(R Z6084 u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3610,(R Z6879 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z768,(R (R Z4803 u12 12) u76 76),Z768,Z768⟩,⟨Z1857,(R Z5399 u90 90),Z1857,Z1857⟩,⟨(R u63 Z2836 63),(R Z6342 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3823,Z7059,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R (R Z7379 u99 99) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1123 u85 85) u88 88),Z4968,(R (R Z1123 u85 85) u88 88),(R (R Z1123 u85 85) u88 88)⟩,⟨(R u121 Z2126 121),Z5612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6628,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4379,Z7622,(R u71 Z331 71)⟩,⟨Z1390,(R Z5120 u84 84),Z1390,Z1390⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5956,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3454,(R (R Z6783 u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z625,(R (R Z4741 u12 12) u76 76),Z625,Z625⟩,⟨(R u1 Z1672 1),Z5290,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2686,(R Z6152 u40 40),Z2686,Z2686⟩,⟨Z3651,Z6899,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4828 u12 12) u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1898,Z5433,Z1898,Z1898⟩,⟨(R u57 Z2937 57),Z6394,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3866,(R Z7090 u40 40),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u12 12) u76 76),(R Z7159 u108 108),(R u65 Z19 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4876 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1954,Z5492,Z1954,Z1954⟩,⟨(R u121 Z2961 121),(R Z6462 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4172 u84 84),(R (R (R Z7479 u40 40) u80 80) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1177 u85 85) u88 88),Z5013,(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z5694 u114 114),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3322,(R Z6694 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),Z4455,(R (R Z7752 u28 28) u99 99),(R u65 Z421 65)⟩,⟨Z1476,(R (R Z5172 u84 84) u114 114),Z1476,Z1476⟩,⟨(R Z2556 u114 114),(R Z6004 u99 99),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3525,(R Z6813 u40 40),Z3525,Z3525⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4766 u12 12) u76 76) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1743,(R Z5333 u90 90),Z1743,Z1743⟩,⟨Z2748,Z6232,Z2748,Z2748⟩,⟨Z3735,(R (R Z6939 u80 80) u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4007 u12 12) u76 76),(R Z7220 u99 99),Z35⟩,⟨(R u24 Z971 24),(R Z4911 u84 84),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u7 Z1996 7),(R Z5536 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6548 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z295,(R Z4232 u114 114),(R Z7529 u28 28),Z295⟩,⟨(R u121 Z1276 121),(R Z5063 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5766,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,(R Z6724 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z473,Z4575,(R (R Z7799 u99 99) u108 108),Z473⟩,⟨Z1556,Z5212,Z1556,Z1556⟩,⟨Z2643,Z6046,Z2643,Z2643⟩,⟨Z3572,(R Z6856 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R (R Z5367 u90 90) u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2790 62),(R Z6296 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3780,(R (R Z6997 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4061,(R Z7298 u80 80),(R u65 Z67 65)⟩,⟨Z1047,(R (R Z4946 u90 90) u114 114),Z1047,Z1047⟩,⟨(R Z2080 u120 120),(R Z5592 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3120 u108 108),Z6594,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4306 u90 90),(R (R Z7593 u28 28) u108 108),(R u71 Z318 71)⟩,⟨Z1370,(R Z5098 u84 84),Z1370,Z1370⟩,⟨(R u63 Z2417 63),(R Z5855 u114 114),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3424,Z6756,Z3424,Z3424⟩⟩,⟨⟨(R u107 Z538 107),Z4696,(R (R Z7844 u40 40) u108 108),(R u107 Z538 107)⟩,⟨Z1606,Z5254,Z1606,Z1606⟩,⟨(R u56 Z2672 56),Z6104,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3615,(R Z6886 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4809 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1867 u99 99),(R Z5410 u90 90),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6354 u85 85),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3829,(R Z7068 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4124 u84 84),(R (R Z7401 u28 28) u80 80),(R Z162 u12 12)⟩,⟨(R Z1127 u85 85),(R Z4973 u114 114),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2151,Z5627,Z2151,Z2151⟩,⟨(R u63 Z3228 63),(R (R Z6638 u99 99) u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4399 u114 114),(R Z7628 u108 108),(R u7 Z335 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5127 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z5964,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3469,Z6793,Z3469,Z3469⟩⟩,⟨⟨Z632,(R (R Z4746 u12 12) u76 76),Z632,Z632⟩,⟨(R u65 Z1692 65),(R Z5299 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6172,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3670,(R Z6905 u85 85),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4834 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨(R u57 Z2945 57),(R Z6410 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,(R Z7102 u40 40),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R Z7131 u28 28),(R u1 Z5 1)⟩,⟨Z875,(R (R Z4845 u12 12) u76 76),Z875,Z875⟩,⟨Z1922,(R Z5458 u114 114),Z1922,Z1922⟩,⟨(R u121 Z2950 121),(R Z6424 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4138 u84 84),(R (R Z7426 u80 80) u85 85),(R (R Z188 u76 76) u84 84)⟩,⟨(R u24 (R u7 Z1137 7) 24),Z4981,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R Z2162 u46 46),Z5634,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6654 u40 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4415,(R (R Z7660 u85 85) u99 99),(R u24 (R u7 Z342 7) 24)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5134 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2509 57),Z5976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R Z6799 u99 99),Z3491,Z3491⟩⟩,⟨⟨Z649,(R (R (R Z4753 u12 12) u76 76) u84 84),Z649,Z649⟩,⟨(R Z1706 u99 99),(R Z5315 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2723,(R Z6196 u28 28),Z2723,Z2723⟩,⟨Z3707,(R Z6922 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3982 u12 12) u76 76),(R Z7169 u108 108),(R u65 Z24 65)⟩,⟨Z941,(R (R (R Z4883 u12 12) u76 76) u114 114),Z941,Z941⟩,⟨Z1969,Z5509,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6476 u40 40) u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z268,(R Z4191 u90 90),Z7493,Z268⟩,⟨(R u56 (R u24 Z1200 24) 56),(R Z5036 u114 114),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨Z2256,(R Z5711 u114 114),Z2256,Z2256⟩,⟨Z3328,Z6710,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R (R Z7764 u28 28) u108 108),(R u65 Z430 65)⟩,⟨(R Z1497 u85 85),(R Z5185 u84 84),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2585,(R Z6016 u108 108),Z2585,Z2585⟩,⟨Z3545,(R Z6823 u85 85),Z3545,Z3545⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4772 u12 12) u76 76),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1759 u114 114),(R Z5342 u90 90),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2770 u85 85),(R Z6256 u28 28),(R Z2770 u85 85),(R Z2770 u85 85)⟩,⟨Z3750,(R Z6955 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4023 u12 12) u76 76),(R Z7268 u108 108),(R u1 Z40 1)⟩,⟨Z980,(R Z4921 u90 90),Z980,Z980⟩,⟨(R u71 Z2018 71),(R Z5560 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6564 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4255 u90 90),(R (R Z7557 u40 40) u108 108),(R u7 Z304 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5069 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,(R Z5777 u114 114),Z2334,Z2334⟩,⟨Z3378,Z6734,Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4627 u114 114),(R Z7812 u108 108),(R (R Z490 u76 76) u90 90)⟩,⟨Z1580,Z5222,Z1580,Z1580⟩,⟨Z2657,(R Z6062 u28 28),Z2657,Z2657⟩,⟨Z3591,Z6862,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1826,(R Z5378 u90 90),Z1826,Z1826⟩,⟨(R (R Z2821 u114 114) u120 120),(R Z6320 u80 80),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3789,(R Z7023 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,Z4089,(R Z7322 u28 28),Z88⟩,⟨(R u24 Z1079 24),Z4958,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5602 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6610 u40 40),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4348 u114 114),(R Z7605 u99 99),(R u71 Z324 71)⟩,⟨Z1378,(R (R Z5109 u84 84) u114 114),Z1378,Z1378⟩,⟨(R u107 Z2432 107),Z5886,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3441,(R Z6764 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z606,(R (R Z4734 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1654 u88 88),Z5270,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u56 Z2679 56),Z6120,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3633,Z6892,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4816 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5423,Z1879,Z1879⟩,⟨(R u56 (R u24 Z2882 24) 56),Z6370,(R u56 (R u24 Z2882 24) 56),(R u56 (R u24 Z2882 24) 56)⟩,⟨Z3854,(R (R Z7077 u40 40) u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R Z7145 u99 99),(R u1 Z12 1)⟩,⟨Z884,(R (R Z4857 u12 12) u76 76),Z884,Z884⟩,⟨Z1934,(R Z5467 u114 114),Z1934,Z1934⟩,⟨(R u121 Z2954 121),(R Z6434 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4144 u84 84),(R (R (R Z7449 u28 28) u80 80) u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z4986,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u110 110),(R Z5641 u114 114),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3303 126),Z6666,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z4439,(R (R Z7737 u28 28) u108 108),(R (R Z386 u80 80) u88 88)⟩,⟨Z1461,(R Z5146 u84 84),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z5990 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z6805,Z3503,Z3503⟩⟩,⟨⟨Z653,(R (R (R Z4757 u12 12) u76 76) u84 84),Z653,Z653⟩,⟨Z1726,(R Z5320 u90 90),Z1726,Z1726⟩,⟨Z2735,(R Z6208 u99 99),Z2735,Z2735⟩,⟨Z3713,(R Z6928 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R (R Z7198 u80 80) u108 108),(R u65 Z28 65)⟩,⟨Z958,(R (R (R Z4892 u12 12) u76 76) u114 114),Z958,Z958⟩,⟨(R Z1975 u110 110),Z5514,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6488 u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,Z4203,Z7500,Z287⟩,⟨Z1235,(R Z5042 u114 114),Z1235,Z1235⟩,⟨(R (R Z2266 u12 12) u43 43),Z5736,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3339,(R Z6716 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z446,(R Z4531 u114 114),(R Z7772 u108 108),Z446⟩,⟨(R u126 Z1535 126),(R Z5198 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,Z6026,Z2620,Z2620⟩,⟨Z3550,(R (R Z6841 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z4777 u12 12) u76 76),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1763 u114 114),(R Z5347 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 Z2777 62),Z6272,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3760,(R Z6967 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4031 u12 12) u76 76),(R (R Z7283 u40 40) u108 108),(R u1 Z44 1)⟩,⟨(R u24 Z989 24),Z4929,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2061,Z5567,Z2061,Z2061⟩,⟨(R Z3092 u64 64),(R Z6574 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4275 u90 90),(R (R Z7568 u28 28) u85 85),(R u7 Z308 7)⟩,⟨Z1341,(R (R Z5078 u84 84) u90 90),Z1341,Z1341⟩,⟨(R Z2344 u110 110),(R Z5826 u114 114),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3386,(R Z6741 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R Z4651 u114 114),(R (R (R Z7823 u40 40) u99 99) u108 108),(R Z514 u12 12)⟩,⟨Z1591,Z5231,Z1591,Z1591⟩,⟨(R Z2664 u99 99),(R Z6076 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3596,(R (R Z6874 u40 40) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,(R Z5395 u90 90),Z1834,Z1834⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6328 u80 80),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3806,Z7054,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R (R Z7339 u85 85) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),Z4964,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5609,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),Z6620,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4369,(R (R Z7614 u99 99) u108 108),(R u71 Z328 71)⟩,⟨Z1386,(R Z5116 u84 84),Z1386,Z1386⟩,⟨(R Z2451 u127 127),Z5930,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3447,(R Z6775 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z620,(R (R Z4738 u12 12) u76 76),Z620,Z620⟩,⟨Z1659,Z5285,Z1659,Z1659⟩,⟨(R u56 Z2683 56),Z6136,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3645,(R Z6896 u40 40),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4822 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1894,Z5427,Z1894,Z1894⟩,⟨(R u57 Z2933 57),(R Z6384 u40 40),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3861,(R Z7085 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R (R Z7154 u99 99) u108 108),(R u1 Z16 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4863 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5486,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2958 121),Z6448,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4163 u84 84),(R (R (R Z7469 u40 40) u80 80) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5006 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5670,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3319,(R Z6682 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),(R Z4448 u114 114),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5155 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z5998,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z6810,Z3519,Z3519⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1735,(R Z5327 u90 90),Z1735,Z1735⟩,⟨(R Z2743 u61 61),(R Z6216 u40 40),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3729,(R (R Z6936 u28 28) u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3999 u12 12) u76 76),(R Z7211 u108 108),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R Z4904 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),Z5519,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6538 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,Z4223,(R (R Z7508 u85 85) u108 108),Z292⟩,⟨(R u57 Z1248 57),(R Z5059 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,Z5748,Z2308,Z2308⟩,⟨Z3353,(R Z6721 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z460,Z4548,Z7796,Z460⟩,⟨(R u126 Z1546 126),(R Z5204 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2635,Z6032,Z2635,Z2635⟩,⟨Z3568,(R Z6846 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4782 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5359 u90 90),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6284,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3775,(R (R Z6978 u85 85) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4042 u12 12) u76 76),(R Z7294 u80 80),(R u65 Z64 65)⟩,⟨Z1041,(R Z4941 u90 90),Z1041,Z1041⟩,⟨(R Z2077 u120 120),(R Z5575 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,(R Z6584 u40 40),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z315 7),(R Z4296 u90 90),(R (R Z7590 u28 28) u99 99),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R Z5084 u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2404 63),(R Z5839 u114 114),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3413,Z6750,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),(R Z4679 u114 114),(R Z7837 u108 108),(R Z519 u43 43)⟩,⟨(R Z1603 u127 127),Z5243,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2668,Z6092,Z2668,Z2668⟩,⟨Z3611,Z6883,Z3611,Z3611⟩⟩,⟨⟨Z772,(R (R Z4805 u12 12) u76 76),Z772,Z772⟩,⟨Z1860,(R Z5401 u90 90),Z1860,Z1860⟩,⟨(R u63 Z2839 63),(R Z6348 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3826,(R Z7061 u99 99),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R Z4121 u84 84),(R Z7384 u108 108),Z141⟩,⟨(R (R Z1124 u85 85) u88 88),Z4969,(R (R Z1124 u85 85) u88 88),(R (R Z1124 u85 85) u88 88)⟩,⟨(R u121 Z2128 121),Z5613,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R Z6632 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4390,(R (R Z7623 u40 40) u108 108),(R u71 Z332 71)⟩,⟨Z1391,(R (R Z5121 u84 84) u114 114),Z1391,Z1391⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5958,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3455,(R Z6785 u80 80),Z3455,Z3455⟩⟩,⟨⟨Z628,(R (R Z4743 u12 12) u76 76),Z628,Z628⟩,⟨(R u1 Z1674 1),(R Z5292 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2700,Z6162,Z2700,Z2700⟩,⟨Z3661,Z6900,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4830 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5435,Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6400,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,(R Z7091 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R Z7163 u40 40) u108 108),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z4877 u12 12) u76 76) u114 114),Z917,Z917⟩,⟨Z1957,(R Z5494 u114 114),Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z6464 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4176 u84 84),(R (R Z7481 u40 40) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u24 Z1187 24),(R Z5015 u114 114),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z5696 u114 114),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3323,(R Z6698 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z422 65),Z4462,(R (R Z7753 u28 28) u99 99),(R u65 Z422 65)⟩,⟨Z1479,(R Z5174 u84 84),Z1479,Z1479⟩,⟨Z2576,Z6006,Z2576,Z2576⟩,⟨Z3528,(R Z6814 u108 108),Z3528,Z3528⟩⟩,⟨⟨Z683,(R (R (R Z4768 u12 12) u76 76) u90 90),Z683,Z683⟩,⟨Z1749,(R (R Z5334 u90 90) u114 114),Z1749,Z1749⟩,⟨Z2757,(R Z6236 u80 80),Z2757,Z2757⟩,⟨Z3737,(R (R Z6941 u40 40) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4010 u12 12) u76 76),(R Z7223 u108 108),(R u1 Z36 1)⟩,⟨Z973,(R Z4914 u84 84),Z973,Z973⟩,⟨(R u7 Z1997 7),Z5540,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R (R Z6550 u28 28) u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,Z4236,(R Z7541 u40 40),Z296⟩,⟨(R u121 Z1277 121),(R Z5065 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5768 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩,⟨⟨Z484,Z4582,(R Z7801 u99 99),Z484⟩,⟨(R u63 Z1557 63),Z5215,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2644,Z6048,Z2644,Z2644⟩,⟨Z3574,Z6857,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,(R Z5371 u90 90),Z1818,Z1818⟩,⟨(R u62 Z2792 62),(R Z6300 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3782,(R Z7002 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R (R Z7300 u80 80) u99 99),(R u65 Z68 65)⟩,⟨Z1048,(R Z4947 u90 90),Z1048,Z1048⟩,⟨(R Z2081 u120 120),Z5593,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3121 u108 108),Z6596,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4307 u90 90),(R Z7594 u28 28),(R u71 Z319 71)⟩,⟨Z1372,(R Z5102 u84 84),Z1372,Z1372⟩,⟨(R Z2423 u43 43),(R Z5858 u114 114),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,Z6758,Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),Z4702,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u24 Z1614 24),Z5256,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u56 Z2673 56),Z6108,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3616,Z6887,Z3616,Z3616⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4811 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5413 u90 90),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6356 u85 85),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3830,(R Z7069 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4127 u84 84) u90 90),(R (R Z7407 u80 80) u108 108),(R Z163 u12 12)⟩,⟨(R Z1128 u88 88),Z4975,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2157 u46 46),Z5628,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3229 63),(R (R Z6640 u99 99) u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4400 u114 114),Z7632,(R u7 Z336 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5128 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z5968,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3470,(R Z6794 u85 85),Z3470,Z3470⟩⟩,⟨⟨Z635,(R (R Z4747 u12 12) u76 76),Z635,Z635⟩,⟨(R u65 Z1694 65),(R Z5301 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6176 u80 80),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3671,(R Z6913 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4836 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z5439,Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R Z6412 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,(R Z7103 u108 108),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R (R Z7133 u28 28) u108 108),(R u1 Z6 1)⟩,⟨Z877,(R (R Z4847 u12 12) u76 76),Z877,Z877⟩,⟨Z1923,Z5462,Z1923,Z1923⟩,⟨(R u121 Z2951 121),Z6428,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4139 u84 84),(R (R (R Z7430 u80 80) u85 85) u108 108),(R Z189 u76 76)⟩,⟨(R u24 (R u7 Z1139 7) 24),Z4983,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2171,Z5636,Z2171,Z2171⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6656 u40 40),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4422,(R (R Z7663 u85 85) u108 108),(R u71 Z361 71)⟩,⟨Z1447,(R Z5136 u84 84),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z5978,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,Z6800,Z3498,Z3498⟩⟩,⟨⟨Z650,(R (R (R Z4754 u12 12) u76 76) u84 84),Z650,Z650⟩,⟨Z1712,(R Z5316 u90 90),Z1712,Z1712⟩,⟨Z2729,Z6200,Z2729,Z2729⟩,⟨Z3708,Z6923,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3983 u12 12) u76 76),(R Z7176 u85 85),(R u65 Z25 65)⟩,⟨Z942,(R (R Z4887 u12 12) u76 76),Z942,Z942⟩,⟨(R Z1971 u110 110),Z5510,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6480 u85 85) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z269,Z4195,(R Z7494 u99 99),Z269⟩,⟨(R u56 (R u24 Z1201 24) 56),Z5037,(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨Z2259,Z5715,Z2259,Z2259⟩,⟨Z3331,Z6713,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R (R Z7765 u28 28) u108 108),(R u65 Z431 65)⟩,⟨(R Z1498 u85 85),(R Z5188 u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2586,Z6020,Z2586,Z2586⟩,⟨Z3546,(R (R Z6825 u85 85) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z4773 u12 12) u76 76),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1760,(R Z5344 u90 90),Z1760,Z1760⟩,⟨(R Z2771 u85 85),Z6260,(R Z2771 u85 85),(R Z2771 u85 85)⟩,⟨Z3752,Z6957,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R (R Z7273 u40 40) u99 99),(R u1 Z41 1)⟩,⟨(R u24 Z982 24),Z4923,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u71 Z2019 71),Z5561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3059 121),(R Z6566 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4263 u90 90),(R Z7561 u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5071 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z5784,Z2336,Z2336⟩,⟨Z3382,Z6735,Z3382,Z3382⟩⟩,⟨⟨(R Z491 u90 90),Z4635,(R Z7813 u108 108),(R Z491 u90 90)⟩,⟨Z1581,Z5223,Z1581,Z1581⟩,⟨(R Z2660 u99 99),Z6068,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3593,(R (R Z6864 u40 40) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,(R Z5380 u90 90),Z1827,Z1827⟩,⟨Z2825,(R (R Z6322 u80 80) u99 99),Z2825,Z2825⟩,⟨Z3801,(R Z7031 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4091,(R Z7328 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 Z1080 24),Z4959,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u121 Z2115 121),Z5603,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),(R Z6612 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4352,(R Z7608 u108 108),(R u71 Z325 71)⟩,⟨Z1379,(R Z5110 u84 84),Z1379,Z1379⟩,⟨(R u107 Z2434 107),Z5898,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,Z6765,Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R (R Z4735 u12 12) u76 76) u90 90),Z609,Z609⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5271 u114 114),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2680,(R Z6122 u85 85),Z2680,Z2680⟩,⟨Z3635,Z6893,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4818 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z5424,Z1885,Z1885⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z6374 u99 99),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,⟨Z3858,(R (R Z7078 u80 80) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R Z7147 u40 40),(R u1 Z13 1)⟩,⟨Z887,(R (R Z4860 u12 12) u76 76),Z887,Z887⟩,⟨Z1943,Z5469,Z1943,Z1943⟩,⟨(R u121 Z2955 121),(R Z6436 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z194,(R Z4147 u84 84),(R (R Z7457 u80 80) u108 108),Z194⟩,⟨(R u7 Z1146 7),Z4987,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5648,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R u126 Z3306 126),Z6672,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,Z4443,(R Z7739 u28 28),Z387⟩,⟨Z1464,(R Z5149 u84 84),Z1464,Z1464⟩,⟨(R u57 Z2522 57),(R Z5992 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z6806 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R (R Z4758 u12 12) u76 76) u84 84),Z654,Z654⟩,⟨Z1729,(R (R Z5321 u90 90) u114 114),Z1729,Z1729⟩,⟨Z2738,Z6209,Z2738,Z2738⟩,⟨Z3715,(R Z6932 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3990 u12 12) u76 76),Z7202,(R u65 Z29 65)⟩,⟨Z961,(R (R Z4894 u12 12) u76 76),Z961,Z961⟩,⟨(R Z1976 u110 110),(R Z5515 u114 114),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6492 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,Z4211,(R (R Z7502 u28 28) u85 85),Z289⟩,⟨(R u57 Z1239 57),(R Z5043 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5738 u114 114),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3341,Z6717,Z3341,Z3341⟩⟩,⟨⟨Z447,Z4536,(R (R Z7778 u99 99) u108 108),Z447⟩,⟨(R u126 Z1536 126),(R Z5200 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,Z6028,Z2623,Z2623⟩,⟨Z3563,(R Z6842 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z705,(R (R (R Z4778 u12 12) u76 76) u114 114),Z705,Z705⟩,⟨(R Z1764 u114 114),(R Z5348 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2780 62),(R Z6276 u40 40),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3762,(R (R Z6972 u28 28) u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4034 u12 12) u76 76),(R Z7285 u40 40),(R u1 Z45 1)⟩,⟨Z1032,(R Z4931 u114 114),Z1032,Z1032⟩,⟨Z2067,Z5570,Z2067,Z2067⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6576 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4283 u90 90),(R Z7572 u85 85),(R u7 Z309 7)⟩,⟨Z1358,(R (R Z5080 u84 84) u90 90),Z1358,Z1358⟩,⟨(R Z2345 u110 110),Z5828,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3388,(R Z6744 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4659,(R (R Z7825 u40 40) u99 99),(R (R Z515 u12 12) u43 43)⟩,⟨Z1600,Z5237,Z1600,Z1600⟩,⟨(R Z2665 u99 99),Z6080,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3606,(R Z6876 u40 40),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4799 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R (R Z5397 u90 90) u114 114),Z1838,Z1838⟩,⟨(R u56 Z2831 56),(R (R Z6332 u40 40) u80 80),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3808,Z7055,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4107,(R Z7366 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5610,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),Z6622,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4371,(R Z7615 u99 99),(R u71 Z329 71)⟩,⟨Z1387,(R Z5117 u84 84),Z1387,Z1387⟩,⟨Z2454,Z5942,Z2454,Z2454⟩,⟨Z3451,(R Z6779 u80 80),Z3451,Z3451⟩⟩,⟨⟨Z621,(R (R Z4739 u12 12) u76 76),Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5286 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2684 56),Z6145,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3647,(R Z6897 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4824 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1895,Z5429,Z1895,Z1895⟩,⟨(R u57 Z2935 57),(R Z6386 u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3863,(R Z7088 u99 99),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3974 u12 12) u76 76),(R Z7155 u99 99),(R u1 Z17 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4864 u12 12) u76 76),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1951,(R Z5488 u114 114),Z1951,Z1951⟩,⟨(R u121 Z2959 121),(R (R Z6456 u28 28) u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4167 u84 84) u114 114),(R (R (R Z7470 u80 80) u99 99) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5007,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z5685,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3320,(R Z6686 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5168 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),Z6000,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3521,(R Z6811 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4763 u12 12) u76 76) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1739,(R Z5329 u90 90),Z1739,Z1739⟩,⟨(R Z2744 u61 61),Z6224,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3732,(R Z6937 u80 80),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4002 u12 12) u76 76),(R Z7215 u85 85),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z4905 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z5525,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R (R Z6542 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z293,Z4227,(R Z7510 u85 85),Z293⟩,⟨(R u57 Z1253 57),(R Z5060 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,(R Z5762 u114 114),Z2310,Z2310⟩,⟨Z3355,Z6722,Z3355,Z3355⟩⟩,⟨⟨(R Z461 u12 12),Z4562,(R Z7797 u99 99),(R Z461 u12 12)⟩,⟨Z1553,(R Z5206 u90 90),Z1553,Z1553⟩,⟨Z2637,Z6040,Z2637,Z2637⟩,⟨Z3569,Z6850,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u43 43),(R Z5361 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6288,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3776,(R Z6979 u85 85),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4043 u12 12) u76 76),(R (R Z7295 u80 80) u85 85),(R u65 Z65 65)⟩,⟨Z1044,(R Z4942 u90 90),Z1044,Z1044⟩,⟨Z2078,Z5577,Z2078,Z2078⟩,⟨(R Z3118 u108 108),(R Z6588 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4297 u90 90),(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨Z1368,(R (R Z5086 u84 84) u90 90),Z1368,Z1368⟩,⟨(R u63 Z2409 63),(R Z5841 u114 114),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3415,Z6751,Z3415,Z3415⟩⟩,⟨⟨Z531,(R Z4687 u114 114),Z7842,Z531⟩,⟨(R Z1604 u127 127),Z5245,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2670,Z6094,Z2670,Z2670⟩,⟨Z3613,Z6884,Z3613,Z3613⟩⟩,⟨⟨Z774,(R (R (R Z4807 u12 12) u76 76) u114 114),Z774,Z774⟩,⟨Z1863,(R (R Z5404 u90 90) u114 114),Z1863,Z1863⟩,⟨(R u63 Z2842 63),Z6350,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3827,(R Z7063 u40 40),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z157,(R Z4122 u84 84),(R Z7394 u108 108),Z157⟩,⟨(R (R Z1125 u85 85) u88 88),Z4971,(R (R Z1125 u85 85) u88 88),(R (R Z1125 u85 85) u88 88)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R (R Z6634 u40 40) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4391,(R Z7625 u40 40),(R u71 Z333 71)⟩,⟨Z1393,(R Z5123 u84 84),Z1393,Z1393⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z5960,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3456,(R (R Z6788 u40 40) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z629,(R (R Z4744 u12 12) u76 76),Z629,Z629⟩,⟨(R u1 Z1677 1),Z5294,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6164,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3663,Z6903,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4831 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z5436,Z1903,Z1903⟩,⟨(R u57 Z2940 57),(R Z6404 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,Z7094,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7164 u40 40),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4878 u12 12) u76 76),Z926,Z926⟩,⟨Z1962,(R Z5495 u114 114),Z1962,Z1962⟩,⟨(R u121 Z2963 121),(R (R Z6466 u85 85) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R Z4182 u84 84),(R (R Z7483 u80 80) u108 108),Z247⟩,⟨(R u24 Z1193 24),Z5016,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5698,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3324,(R Z6700 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R (R Z7755 u28 28) u108 108),(R u65 Z424 65)⟩,⟨Z1485,(R (R Z5178 u84 84) u114 114),Z1485,Z1485⟩,⟨Z2581,Z6008,Z2581,Z2581⟩,⟨Z3531,Z6817,Z3531,Z3531⟩⟩,⟨⟨Z684,(R (R Z4769 u12 12) u76 76),Z684,Z684⟩,⟨Z1751,(R Z5338 u90 90),Z1751,Z1751⟩,⟨Z2766,Z6240,Z2766,Z2766⟩,⟨Z3738,(R (R Z6942 u80 80) u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4012 u12 12) u76 76),(R (R Z7250 u28 28) u99 99),(R u1 Z37 1)⟩,⟨Z974,(R (R Z4915 u84 84) u114 114),Z974,Z974⟩,⟨(R u71 Z2007 71),Z5544,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),(R (R Z6552 u28 28) u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z297,Z4237,(R Z7542 u108 108),Z297⟩,⟨(R u121 Z1279 121),(R Z5066 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5769,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,(R Z6727 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4583,(R Z7802 u99 99),(R (R Z487 u76 76) u90 90)⟩,⟨(R u63 Z1560 63),(R Z5216 u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2646,Z6052,Z2646,Z2646⟩,⟨Z3575,(R Z6858 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,(R Z5374 u90 90),Z1820,Z1820⟩,⟨(R u126 Z2806 126),(R (R Z6304 u80 80) u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3783,(R Z7009 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4067,(R (R Z7302 u40 40) u80 80),(R u65 Z69 65)⟩,⟨Z1049,(R Z4950 u90 90),Z1049,Z1049⟩,⟨(R Z2082 u120 120),Z5594,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6600,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4315,(R Z7595 u28 28),(R u71 Z320 71)⟩,⟨Z1373,(R Z5105 u84 84),Z1373,Z1373⟩,⟨(R u107 Z2428 107),Z5864,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3427,(R Z6759 u40 40),Z3427,Z3427⟩⟩,⟨⟨Z599,Z4704,Z599,Z599⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5264,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2675,(R Z6112 u80 80),Z2675,Z2675⟩,⟨Z3618,Z6888,Z3618,Z3618⟩⟩,⟨⟨Z782,(R (R Z4813 u12 12) u76 76),Z782,Z782⟩,⟨(R (R Z1869 u99 99) u108 108),Z5418,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6362 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3833,(R (R Z7072 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4128 u84 84) u90 90),(R (R Z7413 u28 28) u80 80),Z164⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R Z2159 u46 46),Z5630,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3230 63),(R Z6644 u99 99),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4404,(R (R Z7646 u28 28) u85 85),(R u24 (R u7 Z337 7) 24)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5130 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z5970 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3471,(R Z6796 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z644,(R (R Z4749 u12 12) u76 76),Z644,Z644⟩,⟨(R u65 Z1695 65),Z5308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6180,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3672,Z6918,Z3672,Z3672⟩⟩,⟨⟨(R Z859 u85 85),(R (R Z4839 u12 12) u76 76),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1919,Z5441,Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z6416,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,(R (R Z7108 u28 28) u85 85),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R Z7135 u28 28),(R u1 Z7 1)⟩,⟨Z879,(R (R (R Z4853 u12 12) u76 76) u114 114),Z879,Z879⟩,⟨Z1924,Z5465,Z1924,Z1924⟩,⟨(R u121 Z2952 121),(R Z6430 u40 40),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4140 u84 84),(R (R (R Z7446 u28 28) u80 80) u99 99),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),Z4984,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z5638 u114 114),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6660 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4427,(R (R Z7734 u28 28) u99 99),(R u71 Z364 71)⟩,⟨Z1458,(R Z5138 u84 84),Z1458,Z1458⟩,⟨(R u57 Z2515 57),Z5980,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3500,(R Z6801 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z651,(R (R (R Z4755 u12 12) u76 76) u84 84),Z651,Z651⟩,⟨Z1723,(R Z5317 u90 90),Z1723,Z1723⟩,⟨Z2731,Z6204,Z2731,Z2731⟩,⟨Z3710,(R Z6925 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3984 u12 12) u76 76),(R Z7181 u99 99),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z4889 u12 12) u76 76) u114 114),Z943,Z943⟩,⟨(R Z1972 u110 110),Z5511,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6484 u85 85),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z270,Z4199,Z7495,Z270⟩,⟨(R u56 (R u24 Z1202 24) 56),Z5038,(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R Z2263 u43 43),Z5730,(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3333,Z6714,Z3333,Z3333⟩⟩,⟨⟨Z436,Z4523,(R Z7768 u28 28),Z436⟩,⟨(R Z1499 u85 85),(R Z5193 u90 90),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2613,Z6022,Z2613,Z2613⟩,⟨Z3547,(R Z6827 u85 85),Z3547,Z3547⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z4774 u12 12) u76 76),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1761 u114 114),(R Z5345 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2772,Z6264,Z2772,Z2772⟩,⟨Z3756,(R Z6959 u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4028 u12 12) u76 76) u114 114),(R (R Z7274 u99 99) u108 108),(R u1 Z42 1)⟩,⟨(R u24 Z983 24),Z4924,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u71 Z2023 71),Z5562,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6568 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4264 u90 90),(R Z7563 u108 108),(R u7 Z306 7)⟩,⟨(R Z1312 u28 28),(R (R Z5074 u84 84) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,(R Z5817 u114 114),Z2339,Z2339⟩,⟨Z3384,(R Z6738 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4643,(R Z7821 u99 99),(R (R Z492 u76 76) u90 90)⟩,⟨Z1582,Z5227,Z1582,Z1582⟩,⟨(R Z2662 u99 99),Z6072,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3594,(R (R Z6865 u99 99) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R (R Z5391 u90 90) u114 114),Z1828,Z1828⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6324 u80 80) u99 99),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3803,Z7039,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4093,(R Z7335 u85 85),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4960 u114 114),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z5604,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6614 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4362,(R Z7612 u99 99),(R u71 Z326 71)⟩,⟨Z1381,(R Z5111 u84 84),Z1381,Z1381⟩,⟨(R u107 Z2438 107),(R Z5906 u85 85),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3445,Z6766,Z3445,Z3445⟩⟩,⟨⟨Z615,(R (R Z4736 u12 12) u76 76),Z615,Z615⟩,⟨(R (R Z1657 u80 80) u88 88),Z5273,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2681,(R Z6124 u85 85),Z2681,Z2681⟩,⟨Z3642,(R Z6894 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1888,(R Z5425 u114 114),Z1888,Z1888⟩,⟨(R u56 (R u24 Z2891 24) 56),Z6380,(R u56 (R u24 Z2891 24) 56),(R u56 (R u24 Z2891 24) 56)⟩,⟨Z3859,Z7082,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R Z7148 u108 108),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4861 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5471,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R (R Z7461 u80 80) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z4989,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2228 107),Z5661,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,(R (R Z6674 u40 40) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z4446 u114 114),(R (R Z7744 u28 28) u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5150 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z5994,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3506,(R Z6808 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z657,(R (R (R Z4760 u12 12) u76 76) u84 84),Z657,Z657⟩,⟨Z1732,(R Z5323 u90 90),Z1732,Z1732⟩,⟨(R Z2740 u61 61),Z6212,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3725,(R Z6933 u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3992 u12 12) u76 76),(R Z7203 u85 85),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R Z4896 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5516,Z1977,Z1977⟩,⟨Z3018,(R Z6533 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z290,Z4215,(R Z7504 u85 85),Z290⟩,⟨(R u57 Z1242 57),(R Z5045 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z5739 u114 114),Z2295,Z2295⟩,⟨Z3351,Z6718,Z3351,Z3351⟩⟩,⟨⟨Z450,Z4539,(R (R Z7787 u40 40) u108 108),Z450⟩,⟨(R u126 Z1541 126),(R Z5201 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,Z6029,Z2632,Z2632⟩,⟨Z3564,(R (R Z6843 u28 28) u40 40),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4779 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z5350 u90 90),Z1771,Z1771⟩,⟨(R u62 Z2781 62),(R Z6277 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3763,(R Z6976 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4035 u12 12) u76 76),(R Z7287 u108 108),(R u65 Z62 65)⟩,⟨Z1034,Z4933,Z1034,Z1034⟩,⟨Z2071,(R Z5572 u114 114),Z2071,Z2071⟩,⟨(R (R Z3094 u28 28) u64 64),Z6580,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4291 u90 90) u114 114),(R Z7588 u28 28),(R u7 Z311 7)⟩,⟨(R Z1363 u28 28),(R (R Z5081 u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u110 110),Z5833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3390,Z6748,Z3390,Z3390⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4666,(R (R Z7828 u99 99) u108 108),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1601 u127 127),Z5239,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2666,(R Z6082 u40 40),Z2666,Z2666⟩,⟨Z3609,(R Z6877 u40 40),Z3609,Z3609⟩⟩,⟨⟨Z761,(R (R Z4800 u12 12) u76 76),Z761,Z761⟩,⟨Z1856,(R Z5398 u90 90),Z1856,Z1856⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6340 u80 80),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3809,(R Z7058 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4115,(R Z7370 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,Z4967,Z1121,Z1121⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5611 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),Z6626,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4372,Z7621,(R u71 Z330 71)⟩,⟨Z1389,(R Z5119 u84 84),Z1389,Z1389⟩,⟨Z2461,Z5954,Z2461,Z2461⟩,⟨Z3452,(R Z6780 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z623,(R (R Z4740 u12 12) u76 76),Z623,Z623⟩,⟨(R u1 Z1666 1),Z5288,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2685 56),Z6148,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3649,Z6898,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4826 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,Z5432,Z1897,Z1897⟩,⟨(R u57 Z2936 57),Z6392,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3864,Z7089,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3975 u12 12) u76 76),(R Z7158 u40 40),(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4866 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1953,Z5490,Z1953,Z1953⟩,⟨(R u121 Z2960 121),(R Z6460 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4168 u84 84) u114 114),(R (R Z7475 u80 80) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5010,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5687 u114 114),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3321,(R Z6688 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4452,(R (R Z7751 u28 28) u99 99),(R u65 Z418 65)⟩,⟨(R Z1473 u61 61),(R Z5170 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2551 121),(R Z6002 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z6812,Z3524,Z3524⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4764 u12 12) u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1740,(R Z5330 u90 90),Z1740,Z1740⟩,⟨Z2746,Z6226,Z2746,Z2746⟩,⟨Z3733,(R Z6938 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4006 u12 12) u76 76),(R Z7217 u28 28),(R u65 Z34 65)⟩,⟨Z969,(R Z4908 u84 84),Z969,Z969⟩,⟨(R u7 Z1995 7),Z5535,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6544 u28 28) u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z294,(R Z4231 u114 114),(R (R Z7527 u28 28) u108 108),Z294⟩,⟨(R u121 Z1274 121),(R Z5061 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,Z5764,Z2313,Z2313⟩,⟨Z3357,Z6723,Z3357,Z3357⟩⟩,⟨⟨(R Z462 u12 12),(R Z4567 u114 114),(R (R Z7798 u40 40) u99 99),(R Z462 u12 12)⟩,⟨Z1554,Z5210,Z1554,Z1554⟩,⟨Z2640,(R Z6044 u80 80),Z2640,Z2640⟩,⟨Z3570,Z6855,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),(R Z5366 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2789 62),Z6292,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3778,(R Z6980 u85 85),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4055,(R (R Z7297 u28 28) u80 80),(R u65 Z66 65)⟩,⟨Z1046,(R Z4944 u90 90),Z1046,Z1046⟩,⟨(R Z2079 u120 120),Z5590,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3119,Z6592,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z317 7),(R Z4299 u90 90),(R (R Z7592 u28 28) u40 40),(R u7 Z317 7)⟩,⟨Z1369,(R Z5088 u84 84),Z1369,Z1369⟩,⟨(R u63 Z2415 63),Z5848,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3422,(R Z6752 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u107 Z535 107),(R Z4688 u114 114),(R (R Z7843 u40 40) u108 108),(R u107 Z535 107)⟩,⟨(R Z1605 u127 127),Z5250,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u56 Z2671 56),Z6100,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3614,Z6885,Z3614,Z3614⟩⟩,⟨⟨Z778,(R (R Z4808 u12 12) u76 76),Z778,Z778⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5406 u90 90) u114 114),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2864,Z6352,Z2864,Z2864⟩,⟨Z3828,(R Z7064 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z160,(R Z4123 u84 84),(R Z7398 u80 80),Z160⟩,⟨(R (R Z1126 u85 85) u88 88),Z4972,(R (R Z1126 u85 85) u88 88),(R (R Z1126 u85 85) u88 88)⟩,⟨Z2140,(R Z5626 u114 114),Z2140,Z2140⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z6636 u40 40) u99 99),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z334,Z4392,(R Z7627 u108 108),Z334⟩,⟨Z1427,(R Z5125 u84 84),Z1427,Z1427⟩,⟨Z2488,Z5962,Z2488,Z2488⟩,⟨Z3458,(R (R Z6789 u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z631,(R (R (R Z4745 u12 12) u76 76) u114 114),Z631,Z631⟩,⟨(R u1 Z1678 1),Z5296,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6168,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3666,Z6904,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,(R Z5437 u114 114),Z1905,Z1905⟩,⟨(R u57 Z2941 57),(R Z6409 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,(R Z7097 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7165 u40 40),(R u65 Z22 65)⟩,⟨Z938,(R (R Z4879 u12 12) u76 76),Z938,Z938⟩,⟨Z1963,(R Z5497 u114 114),Z1963,Z1963⟩,⟨(R u121 Z2964 121),(R (R Z6468 u85 85) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z263,(R Z4183 u84 84),(R (R Z7485 u80 80) u108 108),Z263⟩,⟨(R u56 (R u24 Z1195 24) 56),Z5029,(R u56 (R u24 Z1195 24) 56),(R u56 (R u24 Z1195 24) 56)⟩,⟨Z2253,Z5700,Z2253,Z2253⟩,⟨Z3325,Z6702,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z427 65),Z4474,(R (R (R Z7759 u28 28) u40 40) u108 108),(R u65 Z427 65)⟩,⟨(R Z1495 u85 85),(R (R Z5181 u84 84) u114 114),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2582,(R Z6010 u40 40),Z2582,Z2582⟩,⟨Z3533,(R Z6820 u85 85),Z3533,Z3533⟩⟩,⟨⟨Z686,(R (R Z4770 u12 12) u76 76),Z686,Z686⟩,⟨Z1753,(R Z5340 u90 90),Z1753,Z1753⟩,⟨(R Z2767 u85 85),Z6244,(R Z2767 u85 85),(R Z2767 u85 85)⟩,⟨Z3739,(R Z6947 u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4018 u12 12) u76 76),(R Z7258 u99 99),(R u1 Z38 1)⟩,⟨(R u24 Z976 24),(R Z4917 u84 84),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u71 Z2012 71),(R Z5545 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6560 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z298,Z4239,(R (R Z7548 u99 99) u108 108),Z298⟩,⟨(R u121 Z1280 121),(R (R Z5067 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5772,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,Z6732,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),Z4584,(R Z7804 u108 108),(R Z488 u76 76)⟩,⟨(R u63 Z1566 63),Z5218,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2648,(R Z6054 u85 85),Z2648,Z2648⟩,⟨Z3579,(R Z6859 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,(R Z5375 u90 90),Z1821,Z1821⟩,⟨(R u126 Z2807 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3784,(R Z7012 u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R (R Z7303 u80 80) u108 108),(R u65 Z70 65)⟩,⟨Z1076,Z4952,Z1076,Z1076⟩,⟨Z2083,Z5596,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6602 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4343,(R Z7596 u28 28),(R u71 Z321 71)⟩,⟨Z1375,(R Z5107 u84 84),Z1375,Z1375⟩,⟨Z2429,Z5874,Z2429,Z2429⟩,⟨Z3428,(R Z6760 u108 108),Z3428,Z3428⟩⟩,⟨⟨Z602,Z4715,Z602,Z602⟩,⟨Z1633,Z5266,Z1633,Z1633⟩,⟨(R u56 Z2677 56),Z6114,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3619,(R Z6889 u85 85),Z3619,Z3619⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4814 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,Z5420,Z1871,Z1871⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6364 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3835,(R Z7073 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4135 u84 84),(R (R Z7416 u80 80) u99 99),(R Z165 u12 12)⟩,⟨(R u24 (R u7 Z1132 7) 24),Z4979,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2160,(R Z5632 u114 114),Z2160,Z2160⟩,⟨(R u63 Z3231 63),(R Z6646 u99 99),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4407,(R (R (R Z7647 u28 28) u40 40) u85 85),(R u7 Z339 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5132 u84 84) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z5972 u80 80),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3472,Z6797,Z3472,Z3472⟩⟩,⟨⟨Z646,(R (R (R Z4751 u12 12) u76 76) u84 84),Z646,Z646⟩,⟨(R u65 Z1703 65),(R Z5313 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2719,Z6184,Z2719,Z2719⟩,⟨Z3675,Z6919,Z3675,Z3675⟩⟩,⟨⟨Z864,(R (R Z4842 u12 12) u76 76),Z864,Z864⟩,⟨Z1920,Z5450,Z1920,Z1920⟩,⟨(R (R u57 Z2948 57) u61 61),Z6418,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3878,(R (R Z7114 u85 85) u108 108),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32660 ok32660)
