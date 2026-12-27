import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35028 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126453166161944) (lf 8191327236412815376420) (lf 155653)) (node (lf 125355869642884) (lf 1008900880973856812) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679437) (lf 1032298) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 7969669054559328321544) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 442379) (lf 972886383511928902) (lf 1663115)) (node (lf 8707709976289488437388) (lf 1035933474257109044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 1103473178103300116) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 1032203) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 1117009263874179126) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15034212558) (lf 1103512761596231716) (lf 15034212558) (lf 15034212558)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 86322065875085) (lf 15033171992) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868503918561476612) (lf 126456722931776) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143297191) (lf 134706147819630) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 828755799991205910) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 85771235967004) (lf 1044936279760633894) (lf 1204363)) (node (lf 7046832167) (lf 837764095804915756) (lf 7046832167) (lf 7046832167)) (node (lf 130306155323533) (lf 1103472077786349576) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 6494001586253917896712) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 12885426187) (lf 1071984267011932264) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 1117009263874179124) (lf 11745452199) (lf 11745452199)) (node (lf 7986733145) (lf 1130493676490096662) (lf 7986733145) (lf 7986733145)) (node (lf 3227913) (lf 7231799293808627335180) (lf 3227913) (lf 3227913))) (node (node (lf 117108525670533) (lf 954857684640038936) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 868406) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 1130517866820010022) (lf 15101272273) (lf 15101272273)) (node (lf 3309887) (lf 8560027921910960783380) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 8412490002516081475612) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 1130525565549002822) (lf 16712016101) (lf 16712016101)) (node (lf 3482023) (lf 7969849206241004863510) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 999900283755282474) (lf 4630814725)) (node (lf 102815948431523) (lf 116559775957036) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1130514566271811592) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456441) (lf 8191147077034557440008) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695879) (lf 14228217940) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 16643981364) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987481624) (lf 1130493676758532122) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3227925) (lf 6494001588452941152268) (lf 3227925) (lf 3227925))) (node (node (lf 13745439023113) (lf 8456142872) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935583390) (lf 918836587021303866) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731139264549) (lf 1130522265135022122) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342663) (lf 936849887495585812) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880251736208) (lf 954848888547098652) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15638143175) (lf 9150611997831264501844) (lf 15638143175) (lf 15638143175)) (node (lf 7315693613) (lf 1130531064717836382) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 828755800259641370) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122439) (lf 136348770959412) (lf 8191264192615101841456) (lf 1122439)) (node (lf 97318390292621) (lf 11543756844) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 1103473177566429196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105589) (lf 8191246156226359771144) (lf 2105589) (lf 2105589))) (node (node (lf 1187977) (lf 15435874315) (lf 1187977) (lf 1187977)) (node (lf 34638307680279) (lf 105560230330422) (lf 34638307680279) (lf 34638307680279)) (node (lf 761933) (lf 1130494776941264932) (lf 761933) (lf 761933)) (node (lf 3440925) (lf 936849886958714892) (lf 3440925) (lf 3440925))) (node (node (lf 102815008776339) (lf 105560230330392) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953526449) (lf 136351925076026) (lf 12953526449) (lf 12953526449)) (node (lf 9003074085041038983332) (lf 1103509463866605616) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 6125012669280108625942) (lf 3424599) (lf 3424599))) (node (node (lf 15235113123) (lf 9150539909450900865052) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874094915720) (lf 15033253984) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 131407076245678) (lf 6124985639985762959368) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235328024) (lf 828759099465662500) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 548883) (lf 196619) (lf 7305703377987562766374) (lf 548883)) (node (lf 6912598055) (lf 94566456131628) (lf 6912598055) (lf 6912598055)) (node (lf 42336231399437) (lf 137999716098084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7010456377123196321800) (lf 1728691) (lf 1728691))) (node (node (lf 81000833945388945089052676) (lf 918836583665713163) (lf 936859785516154954) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 954875276826345524) (lf 4228259887) (lf 4228259887)) (node (lf 12544308438262509764628) (lf 1130500273425743892) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 85765531074584) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 123152416636982) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123160269275294) (lf 1103478676869480486) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 7674521155976508391444) (lf 3522869) (lf 3522869))) (node (node (lf 846763051944411276) (lf 15301640216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14295802051) (lf 136352327729216) (lf 14295802051) (lf 14295802051)) (node (lf 8781695141208057757862) (lf 1130514569895690302) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 7969786155846221561878) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 94567328546860) (lf 8560181054193896308774) (lf 1597587)) (node (lf 7046733833) (lf 864785693569187884) (lf 7046733833) (lf 7046733833)) (node (lf 1062963875027697804) (lf 1130494775062216712) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1040503) (lf 7969741112153366380552) (lf 1040503) (lf 1040503))) (node (node (lf 647199) (lf 954875276826345483) (lf 8781560015069509140550) (lf 647199)) (node (lf 16040452263) (lf 123152416636980) (lf 16040452263) (lf 16040452263)) (node (lf 1540295950055702550) (lf 1130500273559961622) (lf 1540295950055702550) (lf 1540295950055702550)) (node (lf 3195149) (lf 6051225687487578062860) (lf 3195149) (lf 3195149))) (node (node (lf 116558232961156) (lf 11543085080) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 1032246) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 1103509463195516966) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 8191102047635353419796) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 85765531271196) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1026932873683042380) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 1130522267282505802) (lf 59930565173323) (lf 59930565173323)) (node (lf 3473779) (lf 7674755344256643710998) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 9328574516) (lf 8560289142783976652842) (lf 13221568645)) (node (lf 837764100167843978) (lf 123156845821996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966989007) (lf 1130522262853320712) (lf 14966989007) (lf 14966989007)) (node (lf 136904835801273) (lf 891813890416492552) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7600842271574581133446) (lf 123154362876000) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995944592) (lf 1008908577555300406) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130500273828397082) (lf 16711950553) (lf 16711950553)) (node (lf 3227927) (lf 8560036924712169029644) (lf 3227927) (lf 3227927))) (node (node (lf 1261021641035644936) (lf 123151745204248) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581121) (lf 8412724206189379584058) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280612) (lf 138001058758704) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178833) (lf 1071957876316946452) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 8486340029205837201436) (lf 2617548835) (lf 2617548835)) (node (lf 15638077637) (lf 1117009263874359380) (lf 15638077637) (lf 15638077637)) (node (lf 15906480301) (lf 6051162634893771505672) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 999900282681540634) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 112155286749191) (lf 8781695110963702595632) (lf 1122313)) (node (lf 130303739125901) (lf 125351036895284) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101206735) (lf 1130500272888872972) (lf 15101206735) (lf 15101206735)) (node (lf 2007229) (lf 7969903241739952013320) (lf 2007229) (lf 2007229))) (node (node (lf 1712273) (lf 126452293746699) (lf 1712273) (lf 1712273)) (node (lf 11437512784544503578646) (lf 954875276826345526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321693) (lf 1130500274499485732) (lf 6510321693) (lf 6510321693)) (node (lf 3309863) (lf 7453367388276404027404) (lf 3309863) (lf 3309863))) (node (node (lf 837755303000948874) (lf 1008918473160097816) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 918839884214009920) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 138001461477438) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391835) (lf 8559982887014198624278) (lf 3391835) (lf 3391835))) (node (node (lf 3557138469) (lf 9150593952646429409308) (lf 3557138469) (lf 3557138469)) (node (lf 5302231115) (lf 1117015861346893920) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 7010429355525432049672) (lf 811059) (lf 811059)) (node (lf 9060139032) (lf 8560081973902582349860) (lf 9060139032) (lf 9060139032))))) (node (node (node (node (lf 1138821) (lf 85771235524636) (lf 8781442903887011250214) (lf 1138821)) (node (lf 1035923583015338118) (lf 1026915279751790636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 138001460928574) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958565) (lf 6125057697579801018376) (lf 958565) (lf 958565))) (node (node (lf 112710479126669) (lf 1026922976333217803) (lf 999913478834339920) (lf 112710479126669)) (node (lf 7449468971) (lf 13690830900) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1130512368053829652) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 46731190542357) (lf 1035913683047514136) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 125351439925302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517712) (lf 1103486373450989606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522871) (lf 828747003763834900) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 126452293746712) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 8412670172889455689804) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 1103512763341062206) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 882806692101259286) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 8191291208715307974694) (lf 872488965)) (node (lf 58827831877675) (lf 8265060173910305767468) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 134702523547656) (lf 5436465227) (lf 5436465227)) (node (lf 974903) (lf 6494019600652427411464) (lf 974903) (lf 974903))) (node (node (lf 1302673) (lf 13691347020) (lf 8560289160376162697290) (lf 1302673)) (node (lf 3288719405) (lf 15301640244) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 1130511268676403222) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 7010456379322219577356) (lf 3326221) (lf 3326221))) (node (node (lf 1677910035) (lf 112155286732824) (lf 1677910035) (lf 1677910035)) (node (lf 69823216672799) (lf 8412580091001303466042) (lf 69823216672799) (lf 69823216672799)) (node (lf 6913024067) (lf 1103478677137915946) (lf 6913024067) (lf 6913024067)) (node (lf 3195205) (lf 7969759133148945661972) (lf 3195205) (lf 3195205))) (node (node (lf 15101075615) (lf 1026906483658752028) (lf 15101075615) (lf 15101075615)) (node (lf 1035941177349128326) (lf 112158642618444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535475786) (lf 1130525566220091472) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408249) (lf 8560262110191096102934) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074183301) (lf 123154362794036) (lf 972878686393663536) (lf 11074183301)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1130531058946473992) (lf 16040714443) (lf 16040714443)) (node (lf 9187586568371679461560) (lf 1044936277747367944) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5435957261) (lf 15033171979) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 12482723894) (lf 3959873587) (lf 3959873587)) (node (lf 6241738779) (lf 1130512368456482842) (lf 6241738779) (lf 6241738779)) (node (lf 3490073) (lf 828759097855049740) (lf 3490073) (lf 3490073))) (node (node (lf 1269787) (lf 8456159256) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 125356808634426) (lf 12953575613) (lf 12953575613)) (node (lf 130307766132933) (lf 1130512369932877872) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375445) (lf 8191246162823429537812) (lf 3375445) (lf 3375445))) (node (node (lf 6644129827) (lf 8265060165114212745244) (lf 6644129827) (lf 6644129827)) (node (lf 15637979273) (lf 1117009264277127252) (lf 15637979273) (lf 15637979273)) (node (lf 69826438291535) (lf 7010393326728413020168) (lf 69826438291535) (lf 69826438291535)) (node (lf 3383707) (lf 6494001601647080685604) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 116553870131211) (lf 999903583229689918) (lf 1138699)) (node (lf 130304007577741) (lf 8456159284) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206673) (lf 1130514566540247052) (lf 15101206673) (lf 15101206673)) (node (lf 69826438225983) (lf 8560262102494514708488) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1812111379) (lf 136348770959466) (lf 1812111379) (lf 1812111379)) (node (lf 16644571321) (lf 112157300195382) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7969903243938975268876) (lf 3195179) (lf 3195179))) (node (node (lf 51129237069845) (lf 1026937269984591896) (lf 51129237069845) (lf 51129237069845)) (node (lf 13624713411) (lf 116561118134336) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 138002266783818) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539291) (lf 828752501456273430) (lf 3539291) (lf 3539291))) (node (node (lf 55528894341157) (lf 10469851164) (lf 55528894341157) (lf 55528894341157)) (node (lf 7181262915) (lf 125352782151780) (lf 7181262915) (lf 7181262915)) (node (lf 2007267) (lf 5682272789415183171592) (lf 2007267) (lf 2007267)) (node (lf 112159514787864) (lf 891813892295540772) (lf 112159514787864) (lf 112159514787864))))) (node (node (node (node (lf 1138823) (lf 954848891969896476) (lf 909828290939273254) (lf 1138823)) (node (lf 3288653861) (lf 94566456148012) (lf 3288653861) (lf 3288653861)) (node (lf 114912724082829) (lf 1130480481410842632) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 7305649318299359805448) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 12482723847) (lf 1044953873154637912) (lf 112711552966797)) (node (lf 11879702699) (lf 1026937269984591924) (lf 11879702699) (lf 11879702699)) (node (lf 9002984002601856041108) (lf 1130531059751780372) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 6051207673089068548108) (lf 3547567) (lf 3547567))) (node (node (lf 46732801122309) (lf 85770362912792) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 126450951569462) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 1130512369261789222) (lf 15101321433) (lf 15101321433)) (node (lf 3522875) (lf 828752501322055700) (lf 3522875) (lf 3522875))) (node (node (lf 1302683) (lf 1032216) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 8412724216084984234060) (lf 15369674949) (lf 15369674949)) (node (lf 8121032805) (lf 1103509465208782916) (lf 8121032805) (lf 8121032805)) (node (lf 3506539) (lf 999900282413105174) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409392645) (lf 1035922481624170540) (lf 8781650069469870669862) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 9150503889449974857772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 1130511267736879112) (lf 5302214727) (lf 5302214727)) (node (lf 13872496543863466164312) (lf 828759097586614280) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433739) (lf 1035944471588290644) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 126452293746740) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769429) (lf 1103500666028621846) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 8781343810401557757964) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 126450682724376) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251522628260181950494) (lf 8486421110491804434490) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1130511270018580522) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 855785094202769428) (lf 3162439) (lf 3162439))) (node (node (lf 15101075601) (lf 1116978477548339228) (lf 15101075601) (lf 15101075601)) (node (lf 13356277897) (lf 8412724220483030745172) (lf 13356277897) (lf 13356277897)) (node (lf 7315742821) (lf 1103503968992739416) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 7969732114849716273178) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 9329000500) (lf 8191237171017337569328) (lf 73735)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1130484879725854732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 208914994790492) (lf 7969849198544423469064) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 9731940489) (lf 123154631475296) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 954868679756480566) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154291318810) (lf 1130525562596212762) (lf 1558297154291318810) (lf 1558297154291318810)) (node (lf 3277083) (lf 8560081960708442816524) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 102261695397912) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575601) (lf 126456320278586) (lf 12953575601) (lf 12953575601)) (node (lf 9003074085041039229124) (lf 1130517867491098672) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 7969930269934786052116) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 15638143113) (lf 1026943868799320160) (lf 15638143113) (lf 15638143113)) (node (lf 16040902862) (lf 8190984947447971807240) (lf 16040902862) (lf 16040902862)) (node (lf 3539327) (lf 8560036937906308562980) (lf 3539327) (lf 3539327)))) (node (node (node (lf 614411) (lf 126452897726518) (lf 936856486981271620) (lf 614411)) (node (lf 8707709976289488486564) (lf 102263037575220) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 116562394103954) (lf 1130534357749841932) (lf 116562394103954) (lf 116562394103954)) (node (lf 17249018081) (lf 5534689831825006821388) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013707411) (lf 16643981323) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 1026937269984591926) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 1130517866685792292) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 6051207677487115059220) (lf 3457325) (lf 3457325))) (node (node (lf 1279072873654419468) (lf 1117009263874179096) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14161633475) (lf 123158187999296) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 134705074077790) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 7969741119849947774998) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642914) (lf 837764092583641132) (lf 125355869642914) (lf 125355869642914)) (node (lf 927853687049044106) (lf 15435907174) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023651) (lf 6493929528659879837704) (lf 2023651) (lf 2023651)) (node (lf 116557561364504) (lf 1044936279626416164) (lf 116557561364504) (lf 116557561364504)))))) (node (node (node (node (node (lf 286725) (lf 9060565016) (lf 8781695104366632828964) (lf 286725)) (node (lf 1368103) (lf 94565113954348) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 136347898544234) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 8191029983444245594120) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 1138742) (lf 999907981276201030) (lf 1155085)) (node (lf 1433647) (lf 105560230330420) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1130494775867523092) (lf 51132995510293) (lf 51132995510293)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 1138814) (lf 12013756563) (lf 12013756563)) (node (lf 1414162721943142426) (lf 116556688949302) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 1130534359360454692) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 7010438369321756573716) (lf 3424565) (lf 3424565))) (node (node (lf 10537312397) (lf 123153758814232) (lf 10537312397) (lf 10537312397)) (node (lf 11953940561512599404548) (lf 1035933475868033088) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805189808295) (lf 138004682702958) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 7969759134248457289750) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 10469212171) (lf 1071957877524906022) (lf 1335435)) (node (lf 7046750217) (lf 102266124582956) (lf 7046750217) (lf 7046750217)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 828753600028393480) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 12886040640) (lf 7969885257028256448574) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 116556688949300) (lf 12819226795) (lf 12819226795)) (node (lf 6376071191) (lf 1103473178237517846) (lf 6376071191) (lf 6376071191)) (node (lf 3260681) (lf 7453160222693544607756) (lf 3260681) (lf 3260681))) (node (node (lf 85771907383428) (lf 1008900880973791256) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 136347495776310) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821465) (lf 1103500667102363686) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 6494001592850987663380) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 774704904928591900) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 1008918475173527628) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355080093924) (lf 1103509465343000646) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359091) (lf 8191210135125922136086) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 94567329153068) (lf 1044936280029069354) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 954857687458938924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 1103496267042521096) (lf 7449862223) (lf 7449862223)) (node (lf 136905775325369) (lf 8560081958509419560968) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433759) (lf 116557293273172) (lf 1433759) (lf 1433759)) (node (lf 105564995961004) (lf 1032244) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101272277) (lf 1130494776270176282) (lf 15101272277) (lf 15101272277)) (node (lf 3277077) (lf 828753600296828940) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 102258474139672) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299262110) (lf 954865382698156090) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930430971941) (lf 1130525563669954602) (lf 59930430971941) (lf 59930430971941)) (node (lf 3195211) (lf 972878684514615316) (lf 3195211) (lf 3195211))) (node (node (lf 123158188507280) (lf 1008892084880850972) (lf 123158188507280) (lf 123158188507280)) (node (lf 14564253833) (lf 126458065109076) (lf 14564253833) (lf 14564253833)) (node (lf 7315497005) (lf 1130534363252768862) (lf 7315497005) (lf 7315497005)) (node (lf 3391869) (lf 7453250302382673575962) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 102263641554998) (lf 7969930285327948841008) (lf 1237127)) (node (lf 130304007577771) (lf 1116987274044571692) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513262256791076880) (lf 1130494775330652172) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2105581) (lf 8560181037701221892104) (lf 2105581) (lf 2105581))) (node (node (lf 11879456905) (lf 15436177510) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 12885426230) (lf 34638307581975) (lf 34638307581975)) (node (lf 761885) (lf 1103475378200330276) (lf 761885) (lf 761885)) (node (lf 3490077) (lf 999900281742016524) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 12885426200) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17248559281) (lf 12483280954) (lf 17248559281) (lf 17248559281)) (node (lf 1892455) (lf 1130531061630828592) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 828747003898052630) (lf 3490135) (lf 3490135))) (node (node (lf 8338730055520019054755) (lf 954848891365916700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044953874766020744) (lf 1117015860944126048) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407076245678) (lf 6272559592575707807752) (lf 131407076245678) (lf 131407076245678)) (node (lf 94567328481304) (lf 7305703376888051138596) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 548899) (lf 1138712) (lf 7969786164642314584102) (lf 548899)) (node (lf 6912663591) (lf 837764092583657516) (lf 6912663591) (lf 6912663591)) (node (lf 51132727140421) (lf 137999850315814) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224480056518695862450) (lf 7305604282303086018568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81000834017446539126980612) (lf 918836587893719098) (lf 972888582535184458) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1008918473160097844) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400518164) (lf 134702523645972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3260675) (lf 7305577262904345001996) (lf 3260675) (lf 3260675))) (node (node (lf 29138736029715) (lf 954848888546885656) (lf 29138736029715) (lf 29138736029715)) (node (lf 9224227824150620029082) (lf 15033172022) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14966964382) (lf 1130500274633703462) (lf 14966964382) (lf 14966964382)) (node (lf 3359031) (lf 7969669061156398088212) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 125352782102552) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 12885934144) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 1130517868430622782) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 8191147084731138834454) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 837764092583575559) (lf 7969903258232626429990) (lf 1597603)) (node (lf 7046832137) (lf 105564659515436) (lf 7046832137) (lf 7046832137)) (node (lf 1062962225558880396) (lf 1130496974085505032) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800631) (lf 8191102041038283653128) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 8191291226307494019142) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 15033172020) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 134702523662358) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 6125012663782550487052) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 1116987273641295896) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956063) (lf 136347898544182) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913040483) (lf 1130531060959739942) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 8560036929110215540756) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 918820090991247388) (lf 14966841503) (lf 14966841503)) (node (lf 6912794691) (lf 126457528238156) (lf 6912794691) (lf 6912794691)) (node (lf 61030076801099) (lf 1130525565817438282) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539315) (lf 7969903249436533407766) (lf 3539315) (lf 3539315)))) (node (node (node (lf 10000375941) (lf 102263909990452) (lf 855785096081817648) (lf 10000375941)) (node (lf 837765199679471754) (lf 9150593961442522431532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040730831) (lf 1103503963624030216) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360920) (lf 936849886690279432) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 123154631311456) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1026922976333217846) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 138001058578458) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277079) (lf 828755799320117260) (lf 3277079) (lf 3277079))) (node (node (lf 1261056275853262868) (lf 125351036895256) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 123157785346106) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678058756990325784612) (lf 1130507971886301232) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211601) (lf 7969849205141493235732) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 102265050841116) (lf 2885984291) (lf 2885984291)) (node (lf 14027366537) (lf 116556689129556) (lf 14027366537) (lf 14027366537)) (node (lf 130307430383788) (lf 6124949611188743929864) (lf 130307430383788) (lf 130307430383788)) (node (lf 3506557) (lf 1044936278955327514) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1677795333) (lf 112155286749195) (lf 891817192172601406) (lf 1677795333)) (node (lf 103915728511141) (lf 7113982004) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206733) (lf 134702523580428) (lf 15101206733) (lf 15101206733)) (node (lf 1941693) (lf 7969930263337716285448) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 868363) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 1008918473160097846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820749) (lf 134702523777060) (lf 6241820749) (lf 6241820749)) (node (lf 3408169) (lf 7453376395475658784780) (lf 3408169) (lf 3408169))) (node (node (lf 837756402512576650) (lf 1026932871938015256) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 112163071557696) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 134703329247300) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 6125057705276382412822) (lf 3440987) (lf 3440987))) (node (node (lf 6778363941) (lf 125354795368476) (lf 6778363941) (lf 6778363941)) (node (lf 5167996995) (lf 126459138850916) (lf 5167996995) (lf 5167996995)) (node (lf 1666396741098553394) (lf 7453151213295266594824) (lf 1666396741098553394) (lf 1666396741098553394)) (node (lf 9328574488) (lf 8781442902787499622436) (lf 9328574488) (lf 9328574488))))) (node (node (node (node (lf 1204357) (lf 85771235541020) (lf 855785095410728998) (lf 1204357)) (node (lf 126455045701766) (lf 94565113970732) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 138002266234954) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958549) (lf 6272631650169745866760) (lf 958549) (lf 958549))) (node (node (lf 112711552868493) (lf 1035930177937129530) (lf 1044949475108126800) (lf 112711552868493)) (node (lf 4228243495) (lf 1117004865827602484) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 1130514567077117972) (lf 119311307415701) (lf 119311307415701)) (node (lf 3416479) (lf 8191020978444014092300) (lf 3416479) (lf 3416479))) (node (node (lf 29138736029701) (lf 85769020735512) (lf 29138736029701) (lf 29138736029701)) (node (lf 12953559227) (lf 15301640246) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457348696) (lf 1130507971215212582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 868376) (lf 4228112407) (lf 4228112407)) (node (lf 14295867589) (lf 954875278302806092) (lf 14295867589) (lf 14295867589)) (node (lf 66527500755045) (lf 1130534361105285182) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 891813891356016662) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 954857688331354156) (lf 8191327237512327004198) (lf 1409359877)) (node (lf 58827831894059) (lf 8412634126500250615852) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 138001058430984) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 7010528434717234380808) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1117004866834595916) (lf 8781650089261079969866) (lf 1433745)) (node (lf 35737416622125) (lf 1117018059967332404) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120967257) (lf 1130512368188047382) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 2080579607) (lf 116553870114840) (lf 2080579607) (lf 2080579607)) (node (lf 96111964126363120197550110) (lf 8486367067296275890234) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024035) (lf 1130500274902138922) (lf 6913024035) (lf 6913024035)) (node (lf 3227973) (lf 828759098391920660) (lf 3227973) (lf 3227973))) (node (node (lf 12953297041) (lf 1035913683047710748) (lf 12953297041) (lf 12953297041)) (node (lf 14027382981) (lf 136353133035596) (lf 14027382981) (lf 14027382981)) (node (lf 13355938164705535475754) (lf 1103509466014089296) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3424633) (lf 8560289131788860375062) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 123154631229492) (lf 999900284157935664) (lf 13221666949)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1103512759717183496) (lf 14966972615) (lf 14966972615)) (node (lf 9445854496202495295672) (lf 1071957875511640072) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288473609) (lf 15033524320) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1116994970222805046) (lf 12550824099) (lf 12550824099)) (node (lf 6375956507) (lf 1130514567479771162) (lf 6375956507) (lf 6375956507)) (node (lf 3522841) (lf 7453277316283856453644) (lf 3522841) (lf 3522841))) (node (node (lf 1946378259) (lf 864793387331960856) (lf 1946378259) (lf 1946378259)) (node (lf 106115691389105) (lf 9150611983537613340730) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132901) (lf 1103492971191943216) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 8560181044298291658772) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 8412634117704157593628) (lf 11208532131) (lf 11208532131)) (node (lf 15638143185) (lf 8486529217773582450784) (lf 15638143185) (lf 15638143185)) (node (lf 13503516619794991923246) (lf 7231754255613330292744) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408255) (lf 828753601907441700) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 116557561364534) (lf 1044939579503476798) (lf 106507)) (node (lf 103915460010125) (lf 864793387331960884) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 1130517865075179532) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640414) (lf 8781623031379431981064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812127763) (lf 9060728938) (lf 1812127763) (lf 1812127763)) (node (lf 2031801) (lf 13690830902) (lf 2031801) (lf 2031801)) (node (lf 794719) (lf 1103490771363348516) (lf 794719) (lf 794719)) (node (lf 3309867) (lf 8191264172823892541452) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873654468628) (lf 1035944469373550616) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13624729795) (lf 954868682575216704) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 134704134553680) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163))) (node (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 136354743648356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 6051207670890045292552) (lf 2007251) (lf 2007251)) (node (lf 116553869885447) (lf 936849888569327652) (lf 116553869885447) (lf 116553869885447))))) (node (node (node (node (lf 1204359) (lf 954848892238331932) (lf 936849888703545382) (lf 1204359)) (node (lf 2617548809) (lf 7527109346167288709164) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 1130484879457419272) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7969732104954111623176) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 12483387450) (lf 1071975470918910040) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1035944469373550644) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 1130534358286712852) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 6272568601973985820684) (lf 3383707) (lf 3383707))) (node (node (lf 83418980732527781374738436) (lf 94561490010136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559197) (lf 15435874358) (lf 12953559197) (lf 12953559197)) (node (lf 15101321425) (lf 1103492970520854566) (lf 15101321425) (lf 15101321425)) (node (lf 3162431) (lf 7305649324896429572116) (lf 3162431) (lf 3162431))) (node (node (lf 1302679) (lf 774704901304713244) (lf 1302679) (lf 1302679)) (node (lf 14295801989) (lf 8486511192379956658252) (lf 14295801989) (lf 14295801989)) (node (lf 136904835916005) (lf 1130514570432561222) (lf 136904835916005) (lf 136904835916005)) (node (lf 3285391) (lf 1044936278686892054) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 94567328989228) (lf 828759099868315690) (lf 2483134469)) (node (lf 90068884532267570048622602) (lf 918828890439909420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 891787500862357512) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 7010555456314998652936) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695883) (lf 116555346771979) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 868404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332377) (lf 1130525562327777302) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 828752500785184780) (lf 3293455) (lf 3293455))) (node (node (lf 86871553228934) (lf 7113965592) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405487) (lf 918836585679126586) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1130512369530224682) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 882806691967041556) (lf 3211591) (lf 3211591))) (node (node (lf 105563720745104) (lf 85770363109404) (lf 105563720745104) (lf 105563720745104)) (node (lf 14564335815) (lf 123159530176596) (lf 14564335815) (lf 14564335815)) (node (lf 7315742797) (lf 1130525566756962392) (lf 7315742797) (lf 7315742797)) (node (lf 3539321) (lf 828753601236353050) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 425995) (lf 8191246178216592326704) (lf 188423)) (node (lf 11068532859376786292772) (lf 1116987273641803820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 1130485979237498892) (lf 1712209) (lf 1712209)) (node (lf 2105595) (lf 7453367386077380771848) (lf 2105595) (lf 2105595))) (node (node (lf 1187981) (lf 15301640203) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703188) (lf 1008911876090232886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 190221686226970) (lf 1130531060154433562) (lf 190221686226970) (lf 190221686226970)) (node (lf 3293467) (lf 855785093665898508) (lf 3293467) (lf 3293467))) (node (node (lf 87421711769747) (lf 12482723864) (lf 87421711769747) (lf 87421711769747)) (node (lf 17248559295) (lf 1035930177333149754) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041039229092) (lf 1103500667773452336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539285) (lf 8191327227616722354196) (lf 3539285) (lf 3539285))) (node (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 1044953874766020804) (lf 1035951066711900256) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040902830) (lf 8559919828922833928200) (lf 16040902830) (lf 16040902830)) (node (lf 9060139019) (lf 828755800930730020) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 1155211) (lf 9060565046) (lf 972885284000301124) (lf 1155211)) (node (lf 8707655931444491223180) (lf 918839882200645684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 1130485979774369812) (lf 1744981) (lf 1744981)) (node (lf 17249018049) (lf 5682263784414951669772) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161191059) (lf 16644137080) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115739) (lf 1035944469373550646) (lf 34638576115739) (lf 34638576115739)) (node (lf 1040479) (lf 1103500666968145956) (lf 1040479) (lf 1040479)) (node (lf 3178801) (lf 6124994653782087483412) (lf 3178801) (lf 3178801))) (node (node (lf 10537361557) (lf 116556688949272) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 1008911878103760960) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 138003608961118) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 8191102048734865047574) (lf 3490145) (lf 3490145))) (node (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389532298) (lf 136354877866086) (lf 113263389532298) (lf 113263389532298)) (node (lf 2023635) (lf 828744803935240200) (lf 2023635) (lf 2023635)) (node (lf 123154362794008) (lf 1071957877390688292) (lf 123154362794008) (lf 123154362794008)))))) (node (node (node (node (node (lf 548871) (lf 9329000472) (lf 828755801064947750) (lf 548871)) (node (lf 3691307043) (lf 11543150636) (lf 3691307043) (lf 3691307043)) (node (lf 59928820162635) (lf 16644030584) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859795) (lf 8559964864919107715080) (lf 1859795) (lf 1859795))) (node (node (lf 42334217805837) (lf 136348770959414) (lf 1044943977549987910) (lf 42334217805837)) (node (lf 3288719403) (lf 12885426228) (lf 3288719403) (lf 3288719403)) (node (lf 12544308438262711230532) (lf 1130496974890811412) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 774704900767711256) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 1026943867054456886) (lf 105015911211163) (lf 105015911211163)) (node (lf 15034212510) (lf 1103475378334548006) (lf 15034212510) (lf 15034212510)) (node (lf 3473717) (lf 7305586274501646270484) (lf 3473717) (lf 3473717))) (node (node (lf 12684861589) (lf 1035953265466703896) (lf 12684861589) (lf 12684861589)) (node (lf 11953940565911115702276) (lf 12885770304) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9076870068535266394310) (lf 1130511271360757822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 828759098526138390) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 10470121500) (lf 8191237165519779430438) (lf 1597579)) (node (lf 3288637449) (lf 837764097147093036) (lf 3288637449) (lf 3288637449)) (node (lf 1062963875027697860) (lf 747672312786239496) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 7010510420318724866056) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 1116998270033264704) (lf 8191246185913173721150) (lf 385041)) (node (lf 16040452267) (lf 1026943867054456884) (lf 16040452267) (lf 16040452267)) (node (lf 5973270551) (lf 1130494776001740822) (lf 5973270551) (lf 5973270551)) (node (lf 3326217) (lf 7674521151578461880332) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 1026915279751708696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244511) (lf 8456585270) (lf 35738356244511) (lf 35738356244511)) (node (lf 17248821457) (lf 1103503965637296166) (lf 17248821457) (lf 17248821457)) (node (lf 3375425) (lf 828753600833699860) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 94568469331996) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 1026932872340865100) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 1130534361642156102) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 7453367393773962166294) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 9060139060) (lf 1071957877793341482) (lf 10000343173)) (node (lf 783720904639398026) (lf 8412724198492798189612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 1130517864806744072) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185305) (lf 8781442887394336833544) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695903) (lf 1026943869403299936) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 136347898544180) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930389) (lf 765696606900404250) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326229) (lf 7453232280287582666764) (lf 3326229) (lf 3326229))) (node (node (lf 48929945346057) (lf 105557411676184) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935485086) (lf 116560715481146) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139018789) (lf 1130534359763107882) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457357) (lf 999900282278887444) (lf 3457357) (lf 3457357))) (node (node (lf 123158188490896) (lf 10469425180) (lf 123158188490896) (lf 123158188490896)) (node (lf 15637995657) (lf 1035944470984310868) (lf 15637995657) (lf 15637995657)) (node (lf 15906676941) (lf 1130534363923857512) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 882806692369694746) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 102263909990454) (lf 8191291214212866113584) (lf 1368199)) (node (lf 95119232770189) (lf 116553870131252) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 1130496974353940492) (lf 14027448525) (lf 14027448525)) (node (lf 2105533) (lf 8781541966586139164680) (lf 2105533) (lf 2105533))) (node (node (lf 14026940553) (lf 1117019160754192486) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161687) (lf 1116998268757737526) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321749) (lf 1130496975964553252) (lf 6510321749) (lf 6510321749)) (node (lf 3227943) (lf 1044936278015803404) (lf 3227943) (lf 3227943))) (node (node (lf 711654513434574986) (lf 105561572507672) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9445602264933595545776) (lf 1116994970625966138) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 1103512762401538096) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277145) (lf 7010456384819777716246) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 8412724189696705167388) (lf 1351717) (lf 1351717)) (node (lf 1044953874766004360) (lf 136354475212896) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 974947) (lf 6493920521460625080328) (lf 974947) (lf 974947)) (node (lf 9060122648) (lf 7969786163542802956324) (lf 9060122648) (lf 9060122648))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 8191147093527231856678) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 918828887084285996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 138000118751274) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 7453178234893030866952) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098442) (lf 954865384912748602) (lf 999910180299456586) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 1026932871938015284) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 138001058529300) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443))) (node (node (lf 46732801122323) (lf 1008892084880637976) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150619963546) (lf 1117015860944044086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 8191029990041315360788) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 126450951569432) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1116998269160849472) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266164902) (lf 1130522266477199422) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408231) (lf 8560081966206000955414) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 8191264187117543702566) (lf 7158066364012550996100)) (node (lf 1333122666856742920) (lf 9150449846254446313516) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1062963875027648652) (lf 1103478674856214536) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974951) (lf 8560036922513145774088) (lf 974951) (lf 974951))) (node (node (lf 1187979) (lf 112159515033676) (lf 8560289158177139441734) (lf 1187979)) (node (lf 8781505959783715651750) (lf 1117015860944044084) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510288981) (lf 138001058545686) (lf 6510288981) (lf 6510288981)) (node (lf 3260685) (lf 6272586616372495335436) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747780) (lf 94566456066072) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638576148527) (lf 7822284280641524072506) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 1103512761730449446) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 12953313437) (lf 954848888547082268) (lf 12953313437) (lf 12953313437)) (node (lf 12027736546106338197510) (lf 13691076684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801067) (lf 1130531063375659082) (lf 61030076801067) (lf 61030076801067)) (node (lf 3252619) (lf 7969930271034297679894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 116557292929076) (lf 891813893100847152) (lf 11074117765)) (node (lf 1417261) (lf 1008900882987483180) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812360888) (lf 972878683709308936) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1140957193) (lf 15033171975) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1035930175722176566) (lf 3691421747) (lf 3691421747)) (node (lf 6376104011) (lf 1130507970409906202) (lf 6376104011) (lf 6376104011)) (node (lf 3293463) (lf 7453250294686092181516) (lf 3293463) (lf 3293463))) (node (node (lf 10330573011789929414664) (lf 7113981976) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369022) (lf 1008908579568877626) (lf 21475369022) (lf 21475369022)) (node (lf 107598678076771388835266596) (lf 1103489672657010736) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 7453367392674450538516) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 837755301054070812) (lf 2886000675) (lf 2886000675)) (node (lf 15638143173) (lf 136353669906516) (lf 15638143173) (lf 15638143173)) (node (lf 1957999) (lf 6272523563778688778248) (lf 1957999) (lf 1957999)) (node (lf 3539325) (lf 8191210137324945391642) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9739988966106397196292) (lf 112159514787894) (lf 936853188446388286) (lf 9739988966106397196292)) (node (lf 97318390243469) (lf 442420) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 1130507969470382092) (lf 14027432081) (lf 14027432081)) (node (lf 1153058959936815292) (lf 8191291192222633558024) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1204243) (lf 1138794) (lf 1204243) (lf 1204243)) (node (lf 1573049) (lf 1026932871938015286) (lf 1573049) (lf 1573049)) (node (lf 6241820701) (lf 138001058660388) (lf 6241820701) (lf 6241820701)) (node (lf 3522857) (lf 8191246158425383026700) (lf 3522857) (lf 3522857))) (node (node (lf 1286173) (lf 13690830872) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 9150503900445091135552) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 134703463465030) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473755) (lf 6272631657866327261206) (lf 3473755) (lf 3473755))) (node (node (lf 6778429477) (lf 1035913683316555804) (lf 6778429477) (lf 6778429477)) (node (lf 7181279307) (lf 15301689444) (lf 7181279307) (lf 7181279307)) (node (lf 2023669) (lf 7969660047360073564168) (lf 2023669) (lf 2023669)) (node (lf 102258473893899) (lf 855785095276511268) (lf 102258473893899) (lf 102258473893899))))) (node (node (node (node (lf 1335429) (lf 837755301926486044) (lf 882806693175001126) (lf 1335429)) (node (lf 126455515504774) (lf 11543167020) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082885) (lf 138003608412254) (lf 114912724082885) (lf 114912724082885)) (node (lf 958517) (lf 6493992579054663139336) (lf 958517) (lf 958517))) (node (node (lf 112710479093893) (lf 102263641948218) (lf 1071971072872398928) (lf 112710479093893)) (node (lf 7449468967) (lf 112158642372660) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070630109380) (lf 1130525562193559572) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3449251) (lf 8559955859918876213260) (lf 3449251) (lf 3449251))) (node (node (lf 46732801155093) (lf 10469212184) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 1117018059967332406) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401323098192) (lf 1103489671985922086) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391803) (lf 6272631656766815633428) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 8456585240) (lf 6375596055) (lf 6375596055)) (node (lf 15369609413) (lf 116561923440716) (lf 15369609413) (lf 15369609413)) (node (lf 7047274597) (lf 1130514570298343492) (lf 7047274597) (lf 7047274597)) (node (lf 3441003) (lf 936849887629803542) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 1008900883591462956) (lf 8560262118987189125158) (lf 2483101701)) (node (lf 58827831861283) (lf 918828889097732140) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 1130507969201946632) (lf 6376005711) (lf 6376005711)) (node (lf 16645021926) (lf 7305676339897124077576) (lf 16645021926) (lf 16645021926))) (node (node (lf 1695889) (lf 1008922874092453972) (lf 8560289168072744091736) (lf 1695889)) (node (lf 4362477615) (lf 125352782102580) (lf 4362477615) (lf 4362477615)) (node (lf 6510288921) (lf 1130514567211335702) (lf 6510288921) (lf 6510288921)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 3691192343) (lf 123151745187864) (lf 3691192343) (lf 3691192343)) (node (lf 96114251527134608856825886) (lf 864793390150582330) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181459523) (lf 138001058709546) (lf 7181459523) (lf 7181459523)) (node (lf 3260741) (lf 7969786154746709934100) (lf 3260741) (lf 3260741))) (node (node (lf 15100780689) (lf 85769020932124) (lf 15100780689) (lf 15100780689)) (node (lf 14564253893) (lf 13691240524) (lf 14564253893) (lf 14564253893)) (node (lf 13355929156955920744490) (lf 1130531063778312272) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3449251) (lf 6272631660065350516762) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 126452897726516) (lf 1044936280431722544) (lf 13221798021)) (node (lf 59926403964965) (lf 1026915281496997932) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 1130534357481406472) (lf 16040714439) (lf 16040714439)) (node (lf 2056379) (lf 7305766411889671651336) (lf 2056379) (lf 2056379))) (node (node (lf 5435957257) (lf 1117015860944044039) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 102263037575222) (lf 12550824083) (lf 12550824083)) (node (lf 190221820592202) (lf 1130517866014703642) (lf 190221820592202) (lf 190221820592202)) (node (lf 3162395) (lf 7969786150348663422988) (lf 3162395) (lf 3162395))) (node (node (lf 3959660571) (lf 918836583665713176) (lf 3959660571) (lf 3959660571)) (node (lf 12953575609) (lf 1026922978078392378) (lf 12953575609) (lf 12953575609)) (node (lf 128108474179749) (lf 1130514568956166192) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 7674755343157132083220) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 112160655638556) (lf 11476967587) (lf 11476967587)) (node (lf 14564335753) (lf 125359358771296) (lf 14564335753) (lf 14564335753)) (node (lf 13503584176538181550126) (lf 7453115184498247565320) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 7305658340891777351716) (lf 3441023) (lf 3441023)))) (node (node (node (lf 221195) (lf 123154362794038) (lf 1071961177267748926) (lf 221195)) (node (lf 130303739076749) (lf 102261695397940) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1130525561656688652) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 8560289124092278980616) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659219) (lf 9329164394) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 1117004865827602486) (lf 16644571321) (lf 16644571321)) (node (lf 8523620447) (lf 1130512369127571492) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 8560199054298754662412) (lf 3375405) (lf 3375405))) (node (node (lf 1279072873654468620) (lf 116555346771992) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14161600707) (lf 8412724209487914467392) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 138002669437008) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375457) (lf 6494001593950499291158) (lf 3375457) (lf 3375457))) (node (node (lf 125905692565637) (lf 10470015004) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 15301853284) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 6124994647185017716744) (lf 2007219) (lf 2007219)) (node (lf 116557292929048) (lf 972878685588357156) (lf 116557292929048) (lf 116557292929048))))) (node (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 972878685722574886) (lf 1335431)) (node (lf 7046750245) (lf 7822257251347178405932) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 1130485978969063432) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 8560027915313891016712) (lf 2023543) (lf 2023543))) (node (node (lf 7526974222789667537028) (lf 1116994971498381370) (lf 1044957171689521246) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 116555346772020) (lf 12819243183) (lf 12819243183)) (node (lf 1098997070629994644) (lf 1130488178931875862) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178761) (lf 6493929530858903093260) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840614172431630340) (lf 94561624227864) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12684992669) (lf 1117019159478976566) (lf 12684992669) (lf 12684992669)) (node (lf 17248821471) (lf 1130514568285077542) (lf 17248821471) (lf 17248821471)) (node (lf 3244351) (lf 7969732111551181389844) (lf 3244351) (lf 3244351))) (node (node (lf 1564831) (lf 7527046286976412385308) (lf 1564831) (lf 1564831)) (node (lf 15369543813) (lf 1008918473831350348) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 1130517868967493702) (lf 15638257893) (lf 15638257893)) (node (lf 3309935) (lf 1071957876451164182) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 11543085067) (lf 7969786166841337839658) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 8412670155297269645356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1103490769484300296) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583256) (lf 7305703361494888349704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302663) (lf 116557561544788) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 136347495776308) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 1130531059885998102) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7453223273088327909388) (lf 3326223) (lf 3326223))) (node (node (lf 10134634630) (lf 426008) (lf 10134634630) (lf 10134634630)) (node (lf 864796144299262110) (lf 112162668904506) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1876069) (lf 1130514568553513002) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 891813891221798932) (lf 3227975) (lf 3227975))) (node (node (lf 123155906789520) (lf 864776894657511452) (lf 123155906789520) (lf 123155906789520)) (node (lf 15638077639) (lf 9150593983432754987092) (lf 15638077639) (lf 15638077639)) (node (lf 7315742765) (lf 1103509466550960216) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 7969741122048971030554) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 1138740) (lf 8560181059691454447664) (lf 319495)) (node (lf 11068532857727317475340) (lf 94566456573996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 1130488178260787212) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056429) (lf 7674728314962298044424) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 15301959780) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 1026926274868150326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 794717) (lf 1130534358689366042) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 882806691430170636) (lf 3375389) (lf 3375389))) (node (node (lf 102815008792731) (lf 102263037575192) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559225) (lf 12483117114) (lf 12953559225) (lf 12953559225)) (node (lf 9003056068993060733092) (lf 1103503966308384816) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359063) (lf 8560262109091584475156) (lf 3359063) (lf 3359063))) (node (node (lf 12013854883) (lf 954848890023739420) (lf 12013854883) (lf 12013854883)) (node (lf 972891882010476680) (lf 126458870415456) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407076245678) (lf 5534689829625983565832) (lf 131407076245678) (lf 131407076245678)) (node (lf 1138695) (lf 7453250307880231714852) (lf 1138695) (lf 1138695)))) (node (node (node (lf 1269899) (lf 9329000502) (lf 999906881764573252) (lf 1269899)) (node (lf 8707709976289488486540) (lf 1008911876090232884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133264076869) (lf 1130488178797658132) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248821441) (lf 6051198665889813790732) (lf 17248821441) (lf 17248821441))) (node (node (lf 10403111059) (lf 1032199) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 116555346772022) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604047) (lf 1130525563267301412) (lf 8523604047) (lf 8523604047)) (node (lf 3309873) (lf 6272568606372032331796) (lf 3309873) (lf 3309873))) (node (node (lf 10537361549) (lf 1026943867054456856) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 125357211287616) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 134705745166440) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 8560036930209727168534) (lf 3514795) (lf 3514795))) (node (node (lf 125355399856260) (lf 918828887084269612) (lf 125355399856260) (lf 125355399856260)) (node (lf 112163810721930) (lf 15436071014) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023603) (lf 7010438362724686807048) (lf 2023603) (lf 2023603)) (node (lf 125353386082328) (lf 7969849213937586257956) (lf 125353386082328) (lf 125353386082328)))))) (node (node (node (node (node (lf 286739) (lf 1105944) (lf 828759099599880230) (lf 286739)) (node (lf 6912532515) (lf 1116987273641361452) (lf 6912532515) (lf 6912532515)) (node (lf 44535388921869) (lf 137998105485324) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 6125012661583527231496) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 9060728886) (lf 1071965575314260038) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 105561572507700) (lf 3288719399) (lf 3288719399)) (node (lf 12544308438262711230484) (lf 1103478675661520916) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 85765396856856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1035951066443415606) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 1130496976098770982) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 7453160227091591118868) (lf 3506485) (lf 3506485))) (node (node (lf 12684861581) (lf 125351439925272) (lf 12684861581) (lf 12684861581)) (node (lf 13758931139) (lf 105561572851776) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 1130512370872401982) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 7305703369191469744150) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 1116978478823964700) (lf 8191246172719034187814) (lf 1335443)) (node (lf 7046832165) (lf 8412580083304722071596) (lf 7046832165) (lf 7046832165)) (node (lf 936861435992506508) (lf 1103473177297993736) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800679) (lf 7305658325498614562824) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 954875280248963148) (lf 8191327250706466537534) (lf 647185)) (node (lf 12819226791) (lf 1035951066443415604) (lf 12819226791) (lf 12819226791)) (node (lf 6375923735) (lf 1130496975025029142) (lf 6375923735) (lf 6375923735)) (node (lf 3178765) (lf 8191029985643268849676) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747794) (lf 94565113888792) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956091) (lf 16643981366) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564909264) (lf 1130525563401519142) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408193) (lf 7969741118750436147220) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 774704906270769180) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 125358016593996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084331) (lf 1130517869235929162) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 7674728322658879438870) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 3624304651) (lf 7969903260431649685546) (lf 11074084997)) (node (lf 837765199746654346) (lf 1008900881645305900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027448519) (lf 1103500665089097736) (lf 14027448519) (lf 14027448519)) (node (lf 141303956185273) (lf 855785093397463048) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695919) (lf 1035951068658057312) (lf 1695919) (lf 1695919)) (node (lf 105564995960976) (lf 918836583665713206) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885013) (lf 1130496975293464602) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 8191102043237306908684) (lf 3162391) (lf 3162391))) (node (node (lf 48929945329673) (lf 116553870131224) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015844126878) (lf 954865384040333370) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 134702523875376) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490125) (lf 1044936278552674324) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 85770363125788) (lf 1335331) (lf 1335331)) (node (lf 14564335813) (lf 14227947604) (lf 14564335813) (lf 14564335813)) (node (lf 15906676909) (lf 5460866824533992112136) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 936849887898239002) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 105557411676171) (lf 8191327243009885143088) (lf 1630343)) (node (lf 130303739125925) (lf 123151745204276) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 1103478675124649996) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007277) (lf 7674755336560062316552) (lf 2007277) (lf 2007277))) (node (node (lf 1450129) (lf 126452897923174) (lf 1450129) (lf 1450129)) (node (lf 11437512784544503578662) (lf 105561572507702) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321741) (lf 1103478676735262756) (lf 6510321741) (lf 6510321741)) (node (lf 3260711) (lf 1071957875780075532) (lf 3260711) (lf 3260711))) (node (node (lf 837756402579759242) (lf 954875276826345496) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1597507) (lf 8486421113790339317824) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130534360165761072) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359067) (lf 8191048005539336503318) (lf 3359067) (lf 3359067))) (node (node (lf 29140078338083) (lf 123155772080156) (lf 29140078338083) (lf 29140078338083)) (node (lf 1663051) (lf 15033417824) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 828743704423596040) (lf 974899) (lf 974899)) (node (lf 9328558104) (lf 8191147092427720228900) (lf 9328558104) (lf 9328558104))))) (node (node (node (node (lf 1106053) (lf 85770967089180) (lf 8560081975002093977638) (lf 1106053)) (node (lf 95668720124038) (lf 1008900880973873196) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928551661581) (lf 138000521404464) (lf 59928551661581) (lf 59928551661581)) (node (lf 991349) (lf 7969687068957837836296) (lf 991349) (lf 991349))) (node (node (lf 95118293082253) (lf 1008908580441292858) (lf 972891881070067792) (lf 95118293082253)) (node (lf 4228243499) (lf 112157300195380) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 1130507970007253012) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 29139004497941) (lf 1026906483658555416) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224218816401005428890) (lf 123153758814262) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 138001058676774) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 6125012668180596998164) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 15435874328) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 8265096220299510841420) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1130525565012131902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 855785094336987158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 7969930279830390702118) (lf 1089541)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1130500272620437512) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 8781397851398063046664) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 13690830859) (lf 8781650087062056714310) (lf 1187975)) (node (lf 1450033) (lf 123153758814260) (lf 1450033) (lf 1450033)) (node (lf 8120901717) (lf 1130507970141470742) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 828747003226963980) (lf 3293453) (lf 3293453))) (node (node (lf 1237015) (lf 3624304664) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 8265006138411358617658) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 828755799856988180) (lf 3178821) (lf 3178821))) (node (node (lf 15100797085) (lf 1008892084880834588) (lf 15100797085) (lf 15100797085)) (node (lf 15503843527) (lf 1117004865827848268) (lf 15503843527) (lf 15503843527)) (node (lf 61030076604459) (lf 1130534361910591562) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 8191327228716233981974) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 116557561364532) (lf 936849889374634032) (lf 13221601413)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 1103509461182251016) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812229816) (lf 999900281473581064) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 102261695397942) (lf 3959857203) (lf 3959857203)) (node (lf 6376103963) (lf 1130511268944838682) (lf 6376103963) (lf 6376103963)) (node (lf 3408153) (lf 7969759128750899150860) (lf 3408153) (lf 3408153))) (node (node (lf 1261056275853246472) (lf 442392) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369008) (lf 1026922976736215098) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304034852) (lf 1103490772168654896) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 7674728321559367811092) (lf 3342673) (lf 3342673))) (node (node (lf 3422904355) (lf 7822338307344378200092) (lf 3422904355) (lf 3422904355)) (node (lf 14564237449) (lf 14228111444) (lf 14564237449) (lf 14564237449)) (node (lf 69826438324327) (lf 6493884492663606050824) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359103) (lf 8781650062872800903194) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79174032212100) (lf 116557292929078) (lf 972881985465417790) (lf 79174032212100)) (node (lf 130304007577765) (lf 136347495350324) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 1130512367516958732) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975227967) (lf 8191327221019652587528) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1543675923) (lf 136348502524010) (lf 1543675923) (lf 1543675923)) (node (lf 16644571321) (lf 1035940071326974006) (lf 16644571321) (lf 16644571321)) (node (lf 6241755165) (lf 1130507971080994852) (lf 6241755165) (lf 6241755165)) (node (lf 3162411) (lf 7674755338759085572108) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 112158642372632) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 918839885556187200) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 138001998348358) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 6493992586751244533782) (lf 3490139) (lf 3490139))) (node (node (lf 29140078338053) (lf 126454307012636) (lf 29140078338053) (lf 29140078338053)) (node (lf 7181295691) (lf 1117018059967381604) (lf 7181295691) (lf 7181295691)) (node (lf 2056437) (lf 8559955857719852957704) (lf 2056437) (lf 2056437)) (node (lf 102263909990424) (lf 882806693040783396) (lf 102263909990424) (lf 102263909990424))))) (node (node (node (node (lf 1597573) (lf 918820094950866972) (lf 891813892429758502) (lf 1597573)) (node (lf 1035923583015338118) (lf 1116987273641377836) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 1103458883646619656) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 828752500516749320) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 102263910383674) (lf 999917876880851032) (lf 112711552835717)) (node (lf 7449600047) (lf 1008922871206674484) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109332) (lf 1103509461987557396) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 46732801187861) (lf 1116978477548142616) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 125352782102582) (lf 12685107357) (lf 12685107357)) (node (lf 123710025179345) (lf 1103490771497566246) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 6493992585651732906004) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 16643981336) (lf 6375858207) (lf 6375858207)) (node (lf 13758931077) (lf 9150539935839179931724) (lf 13758931077) (lf 13758931077)) (node (lf 8121032807) (lf 1130525565414785092) (lf 8121032807) (lf 8121032807)) (node (lf 3457387) (lf 972878684648833046) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 8560289140584953397286) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1103489669972656136) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 7969759126551875895304) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 1026937269984591883) (lf 8781695136252470034526) (lf 1302667)) (node (lf 4362477613) (lf 15435874356) (lf 4362477613) (lf 4362477613)) (node (lf 8120901657) (lf 1130517865746268182) (lf 8120901657) (lf 8120901657)) (node (lf 3244303) (lf 8191048000041778364428) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 125351036878872) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 9150449853951027707962) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 1130507971483648042) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 8560081965106489327636) (lf 3342661) (lf 3342661))) (node (node (lf 15101075613) (lf 10469408796) (lf 15101075613) (lf 15101075613)) (node (lf 15637995717) (lf 1117004866230616140) (lf 15637995717) (lf 15637995717)) (node (lf 1941613) (lf 1130534362313244752) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 6493992588950267789338) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 126453166161972) (lf 1071957878195994672) (lf 1105927)) (node (lf 59926403964941) (lf 126455380754476) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 1103463281961631756) (lf 16040845519) (lf 16040845519)) (node (lf 893021) (lf 7453340364479616499720) (lf 893021) (lf 893021))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 918839882200645686) (lf 29140480991253) (lf 29140480991253)) (node (lf 190221820592154) (lf 1130522264061280282) (lf 190221820592154) (lf 190221820592154)) (node (lf 3195163) (lf 8191147079233580695564) (lf 3195163) (lf 3195163))) (node (node (lf 3959676955) (lf 1026922976333217816) (lf 3959676955) (lf 3959676955)) (node (lf 141300197744825) (lf 1035930175990972474) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307497435301) (lf 1103496269726875696) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 7969903248337021779988) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 8265096193911231774748) (lf 12013838499) (lf 12013838499)) (node (lf 15638077577) (lf 9150612004428334268512) (lf 15638077577) (lf 15638077577)) (node (lf 110621361574202983892762670) (lf 7674476113383164837896) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506559) (lf 7969741127546529169444) (lf 3506559) (lf 3506559)))) (node (node (node (lf 352267) (lf 123154631229494) (lf 909834889216999492) (lf 352267)) (node (lf 6936768500368374268044) (lf 12482723892) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1103509461450686476) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 8781695088973470040072) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094675) (lf 16644104312) (lf 10403094675) (lf 10403094675)) (node (lf 16644571321) (lf 112158642372662) (lf 16644571321) (lf 16644571321)) (node (lf 8523620447) (lf 1130514568150859812) (lf 8523620447) (lf 8523620447)) (node (lf 3440941) (lf 5682272796012252938260) (lf 3440941) (lf 3440941))) (node (node (lf 10478164980977407000588) (lf 14227767320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 134704671424600) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 828753600967917590) (lf 3408225) (lf 3408225))) (node (node (lf 94569074278532) (lf 94561624293420) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1117018060370149476) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056439) (lf 6272568599774962565128) (lf 2056439) (lf 2056439)) (node (lf 116553869885451) (lf 999900283352629284) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 1597575) (lf 1035913685531148316) (lf 999900283486847014) (lf 1597575)) (node (lf 3288653833) (lf 8412553061706957799468) (lf 3288653833) (lf 3288653833)) (node (lf 114912724033677) (lf 1130488177992351752) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523817079) (lf 8781388844198808289288) (lf 8523817079) (lf 8523817079))) (node (node (lf 7527046280383705464964) (lf 12886007872) (lf 1071978769453793374) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 14227767348) (lf 16040468655) (lf 16040468655)) (node (lf 6376071239) (lf 1103472078725873686) (lf 6376071239) (lf 6376071239)) (node (lf 3211529) (lf 828744804203675660) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 864785690750451736) (lf 117108525670547) (lf 117108525670547)) (node (lf 864795044787617948) (lf 126452293746742) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345441489) (lf 1103496269055787046) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277119) (lf 8191093040436098662420) (lf 3277119) (lf 3277119))) (node (node (lf 1826975) (lf 7822194192156302082076) (lf 1826975) (lf 1826975)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 1103500669249847366) (lf 16712016103) (lf 16712016103)) (node (lf 3342703) (lf 7305766419586253045782) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 972878685991010346) (lf 4630683653)) (node (lf 102816082665643) (lf 954857686116761644) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 1130512367248523272) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988130267224) (lf 7969786148149640167432) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 8456585268) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769369) (lf 1130534358420930582) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195157) (lf 7969732107153134878732) (lf 3195157) (lf 3195157))) (node (node (lf 10604437638) (lf 136347495333912) (lf 10604437638) (lf 10604437638)) (node (lf 105565935583406) (lf 9150503897146556252218) (lf 105565935583406) (lf 105565935583406)) (node (lf 57731139264581) (lf 1130517867088445482) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293511) (lf 909828289731313684) (lf 3293511) (lf 3293511))) (node (node (lf 123158188507292) (lf 918820090991263772) (lf 123158188507292) (lf 123158188507292)) (node (lf 14027382921) (lf 125358553464916) (lf 14027382921) (lf 14027382921)) (node (lf 7315693645) (lf 1103512765085892696) (lf 7315693645) (lf 7315693645)) (node (lf 3219847) (lf 8191102050933888303130) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 136348502523956) (lf 7969903263730184568880) (lf 581639)) (node (lf 97318390292645) (lf 136350985551916) (lf 97318390292645) (lf 97318390292645)) (node (lf 1513254010252525584) (lf 1130493675819008012) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056381) (lf 8191237149027105013768) (lf 2056381) (lf 2056381))) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1035933474257109046) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 761941) (lf 1103473179177041956) (lf 761941) (lf 761941)) (node (lf 3391773) (lf 909828289194442764) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 1035933474257109016) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559217) (lf 102263037968442) (lf 12953559217) (lf 12953559217)) (node (lf 9003074083391570215076) (lf 1130525564072607792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408215) (lf 6051225692985136201750) (lf 3408215) (lf 3408215))) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476048404616) (lf 1035951068054077536) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040706222) (lf 6051198663690790535176) (lf 16040706222) (lf 16040706222)) (node (lf 85770966892568) (lf 7969759141945038684196) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 1400971) (lf 1105974) (lf 1044942878038360132) (lf 1400971)) (node (lf 8707709974640019669132) (lf 1026926274868150324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133264076821) (lf 1130493676355878932) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303889002688) (lf 6124985642184786214924) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013723795) (lf 1106046) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 14227767350) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8523603999) (lf 1103509463061299236) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 6493929535256949604372) (lf 3375413) (lf 3375413))) (node (node (lf 12684861595) (lf 1035951066443415576) (lf 12684861595) (lf 12684861595)) (node (lf 55531042086981) (lf 1026926276613275712) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 138004280049768) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 6494019608349008805910) (lf 3375461) (lf 3375461))) (node (node (lf 1026915284114751620) (lf 954857684640104492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263322349706) (lf 16643981418) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056419) (lf 7305586267904576503816) (lf 2056419) (lf 2056419)) (node (lf 126452897726488) (lf 8191246171619522560036) (lf 126452897726488) (lf 126452897726488)))))))
set_option maxRecDepth 524288 in
private def p35028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32292fc4fb197549760d18346a4b70894670524981b2484a373c6150dcd48ee0099178a3c70d5407081ba8dcf0b3c91d45d1a3c6017435c86e70156174410646ef8f7a1bba916d249245a31928f9c58f23e5496669e91271a75495e1fd9231080200c40445255839a15bc10652538f5a1b92928cca7190a30ac927c141026d493606980cf1831492e10c821f1845492612c825119c9491e0d392448d431eb4350524580c604fa921cc41224e30fa920c5af1a3948fe253850b1a4d48f606b80aaa4770b648ac8300a4731f44389523781d214840e1523581a6033c8ed919b183148ce0628346a463020489383fb18de10646ce522f8c2a0b648b4863aa3f3332c8fc8d7aa45b093c62f51f9a3f246a2915cd1d0ade366a914c7bf0d51489e690919b18c548966618cd30ade449c668522381ae43c469050df8bd6196486f87a28d371a6c33b52218c1e1a6c8b5521f9b3a43446d8519d8bd646743bf521d809a026a90dc7bf0de148660ab8b58a42f02ac04492158d661ef4353521380f6010c04d52118caa2d640aa89eea41f197c02180450311466e222919aa41b10f42208d9a8d231d0405586910d791a26344920b8d6e02aa904c0ab075a1adc903c7ad0e79481602e805f1a31480e8c88d7aa33701ec8cd5201830606ea8ffc56f075947f6013824aa3f70a8c12551f9836e141a8fbc43d088247d66aa91271aa1463603e918ca3e7295c52c85cf14c147c68938da0a3df101c4b651ed81ae10dc37e51e1a3c210dc62251eb808a01ba8f4c445019147968f280aaa3cf1b243d686b6a3cb1ae48f1d119026d478614591db0dfb02ac35d82bb0d1f1a3c37e51df8b5e32d28eec07500ee331a8edc0d701a631128c4c07b03064622363c7bd0d8d47660f68a04a317462c34e51d780ca083a36cc79b0db1475615391d38caa47460ce8346a39f19541a9833ea39b0a8c1a351cb854e0d1a8e4c18d026d471e0be91a8a38b46b48e051c38f7e1b5a8e0c65f0cba195413e828100fe0a8c8de51bf850246f60ea824aa377100489384191b4a36dc8da8dc32373113c28551b78f7a1ce28dac43300be064405586838d661a0c3a491b389e611728d8c6d7235f1efc35a51ad833a46ae32a829d06b20d0a8d4c655234f01f40b351a58caa0d1a8d1c0d900dd46860d19174827303d409c519f8f7e1afa8cec7d10f45466e20c83faa21f020488746e98d1e1ba28ccc04300dd465e3e987938f8a1e4a8cac6e901561a3c35d518d8caa46328c9d0f11b8508068c88d8283f307e400a8200a32319541aa833ea31f142c6e1518d81fa05aa8c5c7bd0d654626025809aa30f10fc21d91859b4a449c6d75183a2fe340a8c0c065054e45fe0e9820ea2fb19742ff85ef008e01242af517b802e00ac0fb469b8f9e1a6c3e0c7c10cb145de30085ef22ed45e6070806ea2ef0e6424a51758caa45ce03e816aa1a3114c28543418c3e434219fc34101860cfa388c61b0726125234cc6990e211a4e18087130e2a1a6c34986ff0f5e1c3416c863b043a0b9a8acd1590e25077e0ee81df0c1545c630b84c70b3e192a34bc6970f7145be2748512a2db0244216516b8c3e19da8a8d1510e2545a63d887018f8a1c0234ac7b30d2a1ca41a551678d061d2422f5165a22200b2392c69b0e49458e0ea804d03f545863158676a2bf1c94385c7d10e1545763a987c50eed1c0e381834d0d2a1ca28adc7cf22b31f4437f515785b6444e32c91130e0518f6307863c8f4f04d417447678f4e17aa3aac7b50ea91b763b387d10db91b4634b86d0a2ab1d448a9c7d10ecd45463e887aea29f1a5438782e8a29b17ac3b587b50f4d452e3a8875d8fa21d728a4c65506160c341698244a28f1ed4381514583c20a9412251438c6212d48a0c135095144fe2ff85f121c944f61508244a27717141cf8424a27318e489bc511226b1ecc3da8778a267186424a51318c560ca4173512f83ae0754890512d8616448403f81d505460912895c453221544a603080e300dd0fde1b983f6a24f0204226837307fd449607a81228ca719e432951238246009c0fe430f8caa0c5418751218caa0c3a88fc0b1016a140a37dc28905760cd437d871b8f7a1c6a88ec3190cd9446e05a80c5037944663cd86caa22f02ec060802ca22b19643c191138f6a1f1a888c1d703b2182a887c44f07fd4436033864b0c660ec27a8c0e1033606ea786cf5b1e1a12947a8510b833e140a884c67b0ca5441e3198650a20b03840cd81bca2070384880c06100dd071607a8124837f071405881bea1ff132432950fd8c2e194a87dc65516bd43e60738361058d43de14f85e087ef020422683f68a4b149433650f59882134c62650f3833e06ec0de90eb8cfa19b2282c08106e243aa280c505018a1402878c19f21df146c876c4490a0d43ae20a844507ed43a631284bf0c79439e18e866ca1cb0c6c33650e389c20fb42dd84d521c319643b390df8fa21f0286ec1db0485436e307863b0a9243663d887818f8a1e022f9c6010be6172433650d789c20fb426d50d589ba135a869c46908e20322868c63b0cea433e3d790cd8fa21f3a865c60f0c4612dc31e50c9820a0592863c2a9041d431625984af1775430e30786250c79430623a8477005942fe307863d0bce0b6285ec2d106460bfa85dc1db0542085a85cc4dd09e6135231cc60f0c71) (ReplayFast.packedGroup 6 0x4b4e0cf8d270186066466180c5016e1954125802b07fe134c68e52d1818a030c2ef52cf8ac6178a966cd45252a340a8fcc1990186087c10d91f919914b2e02c806ca5930a3c1428d4aa58f03140618439087a36846e192c58b02178a933c5df1a5d320e018803318c6499c64152c380b200dc03652c1852e3512672d29922fe339295fcd89224e4af62538d86a2ff030c05e917ea307030c05e9182a577031406180bd016e016489383ff196600ac1b38217842e158c1d652b98ac608428c3c443230d4ade06182c68583093416052b5887610fc65a912719654ace06580cd18ba0d8413682c8a56349cc59a51af801a02ac8d78684a37b1aec11b86f38ee61bca674c65519d234cc03f91bc8e3b03d49574337839a1c74199833705fa19c49518cdc8e3b1c7439087ad0ee61b9435d820d0156158c22190f7230d4ab69568cdca52b075494a52af80c606a409d52ad85fa3512399c7ad0e654aae0ea827ca553018c953c19b02751d063918740a54b01ec32a8261048d4a8e14f85dea24b060c89252a1a42a02aa94fc04d04ca07540fb529d8d6a02aa8d8c2fd015646c40ac529b9a660bf46a5529980fe31f294bcc7f069d4a5632a807f04be0922949c059019a021c03692918d421aaa947c2fd046d4a3626e84f309ad35260328d48a517177c6b35277818649da944c077046d4a1e3079286a50b0adc1a7528381ce0d8465e52818cbe197432a828104fe49e614c824a98fb195463e47158f8a1c5293bc0b1058d497e07382c6a43b1d3c39186b08d5f1bcc3b986aea3f333048f5c0dd04da0b028c5c0e7197b0a6c1634cad80f60374136921c98ff1ecc3944c7d83b60a8412549b5968624ec54e811113692d0e5a1810f022a27725a1c975022e244a4a6c50d0a011a36379800d0ee61a3243dc29b041d1c9631d86938cb21ec43e287c282cf31fc5a186930e4a21ec93992790cbe19740b38c7d231a06648ba91c718f6009c62c82e3191a320c1b0820f054232248f58c8482cf1c94349832f11ea21ec93992790caa462c8c6819922ea471c0b38027002606cc037894d197a0d846198141195932f632f865d23f23074654821f044a08ac6528ca1197a083c15082130b3a09f40fd51f98cbe19740a082e3183230bc614820f054230ac8f5c27d04a249da8c5c7250d2625348c58135033632728c5c6930e4a253443d813f026a32728bec0ab226b462c0364c7f98fe21f45928b430d261c9443d927324f2195489a8c7d033245d40b38027036e3234584836109ea322464a821f0a0e320c063820ea26b1a4c392894d18fe21ec9399279028232b41b09135193a066c09f513590fa2c9432a918d033245d46548167004e087c0db8ca51612083c27a80c70a0e32ea63fcc7f0d262c9443e927324f2195460f819902ce06dc58484f50a02313263fcb430e4a1a4c070887b0bde18044a6806f008e01248be849b162229ac57e81ed022a31fa5a1c655168623ce03e80f702f605a243dc8f3065e21ea5a1c7250d2649cc93c813d193a25345a18c1f19b701840229178968705146658cd706c233241158cdb0c920bca4a6c94d065e265244ac0b1017a47aa09ec06301ea04f2392c7251686327489a8cd90352195444a813ea26b13ec87d4b43a31a1c9487d8693168603dc8ba80c3018a069465d86711b1b177c65f4b438e4a46342f786011686125c6c682f31959363687d84c50a02497a5a1c655168646343928c7b14ea195408a89588d2f1a5c3ac4d49853645fa570d1350a251c9632a8acf026a2562389c22519811a4e3498713199a35a417683610caa29d432f865d1a964a0c0cc91c719de0a040f48a208e27195419f871303460d1c153829d23224a146878d49043233b2389c35519951a4e38991910e261c943498ae10caa332c0d19281068e031c8fc47139ad21a4c5358c1124fa1a4c59285ef0bfe197416783010e261f4437f87af05b20b6c0f281ed1622156c2c89287164619244a681431b194a1e30f863aa50b332c0ce91ad2342471c0138013238207da941c07d0cbe197432a82af033205ac0b391c7004e006c00981b303ee01bc13e8c350496087c1508d12a2631f4c3b4c7c50ed11a4e34984fb22c21f4c3e2871524c91a4e16891311806183c3128693157d44c61688abf0c2a195418087130fa21bfc8988d691996068c1a382a7053a2afc6878d4904320b62898c5ef0bfe19743008abf132a0b6416d81e503da042408a8bf11796156c32484968e4b19541a4833f1642300416883010e2e1ed438787130fa21bfc60887252262086416c8abaa50313ec59247b38f6a1eca93fc6bb015549f6666918d195d32b6656918d199549ee3b1877d0fad1d4e3e28752a4eb185416782daa4e70d2432a927524e643ea93cc65524ea2cd293bc655144229741978a12a4eb49d4191832f170d49d6592832715c11c96932834b0e4a1c4a939c329159d49c631484f70ced49be16782d8a4db01f432a8249048e009c0619174a4d706648e3518d83424632933c07d0caa499a934c07d0caa00c40198c6d191e499e07b818102d14996168832f0601462606d9188a3e7112c2ef47cf8fa21f3c8b546bf8d7e1efc34f51d1998e16bc6694d7fa3a2475410091911a1e087c1108c331afe17fc2fb83c523e543d687a8c1ea3a3195415591d0a4c7115c2ef52618896)) (q (ReplayFast.packedGroup 6 0x10b44ac80db1b5203241528d3ea3f3195469e807f18fa0a9419b51f1889647ae15285de9b5301d462dc0d52369256632a82830512032412580dd1a650cde1258d1d03aa04be10d8cf6814b030c0628199025e033406a80a518ba33548cd85df257d029609780cd01aa03140529231033e066c62d83371b5625642518da892b30294062812f019a035491883371b4e0eec6cd4337814a067c06180c5066e04bc06680d50bbe461494c8d63033a474c17e819b18b6195426985af1b4247ac6dd814512b147ae09780d5033e0eec6d842e19b86129c65f40a5833e066c09780d5019a034c62d91eb05c2134c0528d5ea3d7129c8c1cc75233636c28bfcc79233636da170d2d31b55029619b9299025e033406a819f0d1a067467482fd0336316c07992d1014a06648ee80c306da134c6e18c750b5e0b8467e8cad035a47aa674cd8f1b1631b42698ce898b7219c62d919b196d1a366a18c651a7e134c8cd8d3c85c3016401a81cb0d1a08f2097c33703320314061812f05c2334489392c5257d43ee35e80aa85c304bc0cc8337253247740c580c5018602f405b8059033606740cf91d323f2358c8f882fd01561ad435c87bf0f361b5c37887430e3e4b448bf9127230a219c17080f302b10b8617e84e3182a36ac609867121f60b8419c4c1589c60bf432a85af09a60fc45af823b047a0fcc60a866f2305219e4338cbaa30b370c2699184a2ff3684269917f1b3547e68fc828f0522361c9628d92a3f34a6469b8d3b258a499a343c7ad0d0d069e93381a6a3e3031406185df230e368496391f0a3a7361c6c7912725c1358e92c82e589a6350a097c199066e4a648ee818b00b24b448fc812f19ba331c95a8291015504be09782e5033a32be8e984a7195d069e69b82911b2504be172812f034e358c96f92e189a6362296fc199066e4a648ee91f90316016417292d11b2634dc14880ab018a030c05e80b7042d4ad68fc92d1066e031406180bd016e4afc10bc21707fd483620083fa80db050403645ad88021172170c5a70b5a0b82172c33725324ad4968920d257e066419b929923ba47e40c5805924ce02ac35a87bf0de20bf496f8237049a0b9296fc337018602f40e3820e85cb0b9496ec0b125b7030c16252d98ac6085296bc01504214b4e26992c1894e32d295fc3372532066495dc16723a2337295ac19b033e4ace653928b894e350a933c28f2581483606280b707fe00ac90642178d6e1eb439e83670056016410b520d866e030c05e820ea3f34b44220843f033e370a8fbc3ff1a79474e0cf819d1b1d33964a68462981f1a843a642e585ca303c0ce8d4a981f0b9406280c3181e47dc9454c0f866e4a641728d33051e066466482fd181e47740c580c50186016432a80ab0d6a1efc378874319ca35448938d5507e24b146b385af16be08f411d83f30cde13448c1c1d1039e170c86f43f1851e0bf400583f1047933961728ce4a2ff0ffc015820e99cb066c0cf87139952129c6af42e5818a030c2ef8199066e47548e9918305ca10f48fc42e5833e0cdc8c182e50ce245fc1128cfc85cb066419b929923ba4754665818b00b202ac35c879b0e3e0b9419a8713044a3392389c199066e0bf48bf8712a3070cdc112918285cb06641728cdd0336067c65f8dc309a636bc89384a71b490b9602c8199066e475494c8ccb23a647740c59273241a169c2d785ad23f202ac35b87ad0e7a499c17292d519a6066c8938c9d094e3342933d1f90ce2173c0cf80c5016e01646d5912707fe36841b383aca3f3110c8fc42e585fa066419b929923ba062c02c80ab0d6a1adc35c87bf0f5a1e6c36b873d0e3e0ce4933819b05ca03cc0ac84e305c10b9619b92bb19690b8617282e121bd499e06280b70bde17fc32e86550c22304c5aa917f07f60ffc1c7855ea41b331c0cd819f194e350c26984a724b147e6220819f15cd47c68938daaa3a7067c6668d8f033632bc26992be9b1b48346d284391b5d358e6c781a9195d33b635980aa99d3466c6c44ccba5920a2469b4cb19ac615d46a84ca1887610fc6c491271b0d31ee63d8295052e344a63dcd2f0526364a573d1f11b5526f639e83ac8e73134c69e433783360cdc06180b70caa329439c8ca70496075410d8ca08e730cdc06280c31b1a0cdc652828d033e32ec95a8199193a1ce4433c4d319691ce64338199193a01d40c580c5016e016489383fb07fe32cc2008029002e0d9c1b8856f196200dc1d687390e761cf43de87bf0f5a1cbc34286b707020034055847b01e2033463d8c5b03060492433c0c3016e19540e381cd0496329a19bd26723f2474c17182930332062c0628059043e086c4de92d5199633246608361252a4acc4338337198d26f610d821f05c6067c4de92d71af60d846af49bd81864b4c17e8ce919da0d84573815509ea26f40d78ada99db34d494a8ceca3a7499c8e9821f1ad2352c1b092d8a3a7030c8e951f9a3f20d2493380c3043e474c96cc0b101860b1c6a547a58f8a1e942f551f98692499c8fc819f25af02c4061821f058e357a96ac19f19b147e693982e306924b5427d81990cba128c25384f319ae334458791270a42334c1f68af723f210a296ad2d3064e05544e381af09e62c3a969c65509f62b52933c0c3018a499c0cf8d270186474c68981991986195433892d31a0e0bf456a813512b9) (q (ReplayFast.packedGroup 6 0x15ae32a84fb16c510fe1288445241a4bea19cc217066e04bc2b58339087e034c06680d519d20a7492b443f825e0cdc10b856b0672080404080c707fe0d9c1419127230e064403a805901561adc3d6873d0e3e0a74971843f0ade36a238fc12f040201648e991ff1a250ce606382830bee449c2ff858f230e064403a80590caa0bf419c80ab019a0354918917f0ce22d6c2b7922686730a0c0c8865525e61ae43cd871f0bee17fc2c783391a5d15ae19b856b1b26034c06680d519d246b492b4d93842e04bc2b58337010202948c88d93088a0ffc00f92c6a323461c03a819104020a4402c80ab0d661ef43a492e09b5346446874d6f9b0e0d0c1a98d6e88c302042304d93814a19541a38d8a8ad704bc19b8217032201d432a82fd25e615aa3d4c37101ba10b22b5c56b019a03548bf456b9a5e0a3c2fb91270bfe163c8c3805901561ae43cd871f067313ec19c4461888a03ac96f83fe867319545ad820b0671085e0528655042e118494c91cb1a6d118610b856b08c20a8c14c8d130d1b087c6a544618ad604bc10b8201066e029432a92f908c231ec14582950686342c1a98d0e88c3020432a824b00560ff420083ff088a0754123824d0bee449c2ff858f230e064403a805901561acc3de86a70e924bec97b841b013246ec27a921108c234842b78d9c840308046c9456b842e34dc8d282171a6e0a749764217866e02040979187032201d402c865f0cba085c063828307f60ffc200802b002e0d9c1b8856b25320a6c6b18d391a6636a401b80d30d1a02ac04186b304fa1ef4353872f01160e0c916853d03f515ae19b8081042e031c1ff802b050619542b5829904921ea406980d524af31a48cd8d588f530934097833701020ffc1b883fb230e064432a87a90ce246ec22d919b16c601d402c80ab0d661ef4353808107f610040aa808d24ae318c2b792f0a377197432a842d01324bf44fa47a99a5e1aee10f8d668ad70cdc0408217018e0fec2008283025e358c6a28da925ea03343464217866e02040979187032201d402c92f92376019494c8d6324ce02ac2b58445042d15ae26992991a8a19c432a8b63253234fc8c380750322016493380ab0d761dcc3ce86b30f7a1d246a28671181a0bec2ea856b0ada17ac3d487a10f2e300422f85bb0b694be604080a50caa032c06980cd01aa1a34125801d019211146ac92a518e546ee097832118f60cdc0409187032201d402c865501561acc3de86a7237619c497a8247049600ac0ea83fd25f24bf60aa8b62a5f700c404552f98802093402c80ab0d661ef4353808d25ee02644fa52f798c6086c62f52f58ce204bc8c3807503220c8463d805901561aec3b9879d1ac6341c2b785d4a377020403a80a50caa3514123824b049a00ac0ea83fd1a0610048dd8035011631e2978c0ab0d761dcc3ce85d4a58f03a40644959816a0b1a19bc12f09a60cdc4ac8d3d25e23624153829d23f1256605c8c7d053247e219bc4d3025e029432a83371a7a4b1c4ac52f38ce22d8a19bc65500fe31f419b52f189a64b1e6d782fd0ce219545b1412f825e4b1c97892b4a58f04bc97891f3025e4b1c978c29f0552357c10f8d26a58f4b1c2ef52ef886201641b683aca5d701641d652c7825e36ac6d892c7234a363a972c3531af5469605291a4a58f04bc22a8da106da02ec21880d500ea01640c786891a860a3c05586b70f5a1cf41d689bd8ac6176a344c65518fa4b1a097d2e5025e0aa414f8283018e02e4269819100ea4bac893919b07fe0d9c63485d90ac64b8c21fc059087e1a244de4c6981a6033463449bd80b226f2976cd33043e341a975c2a9053e47e2972c12f05520a7c14180c70172134c8fc912707f6100497292e99a424b9e10f8d58a5cb36a4971cd192573087c6a851f99aaa316e10f8d1c825f177c09784d3014a19542288959868e3622097d1f3256a256414792b909a60644097807500b2219c6d380f301aa10d405586b30d6a1adc3de87bf0f5a1d2436b86f10e7a05642ef8da7086a035405d80c1016a11546cd8ca118b608da4acc4d323f225640408451003e0ffa95cd1f300c604bc4ac828f256a4ae42ef52e1886a0354969c4f308c54ae603a84d31b4e03540c88059086a02ac35b87ad0e7a1ad43df86f10dae1acc3de874900c6029405d80b508aa366c650823718b60564076813a994301640e3800b039a0eb495c8d1c98b705b432e824d18b6026c050804f0849316e6d384350cba19542148c71010a2d0427a845c92b3134c8fc92bf12b24962097c12f18b60aac9698d8e98b7029432a92d3068e363a097c15502ae01d402c812f18b6116c9708283053e0aac1528ce91a6e32846a580cd006209449508086a5bf007c0644c5b825e01d432e92df010211441fd83ff08020dc4216808325c20a0c1558ce918b6474a970d2b525bf04bc26980a50caa36248fbc2ab068d04be269865505fa04bc00e8019003e02fc060824b23ed4b4e32a82fd1a8601fc63e82a5258f092c69381d5043633f295ac4510bbd04be269865505fa4ad46b1807f18fa0a9412581d5025e4afe32a807f054a092c015845107fd04be0978d1ca56b0bf4269815502ae01d40528059087e256422d80e9089647c469e868d01020fec06680310192100404482832541256626980a50cba47e4040845107f60ffc200802b06e2) (ReplayFast.packedGroup 6 0xa4402c815701560cde35987bd0e9233920a9c1cf02a64a648ea8d3682a704bc22b8153039e08042278453085e17fc2fb858f25da0cdc0ab8cfd0d1319545ac4337866e0a2c14a8d0a82a7073c0a992991811054e0e7812f08ae08042278453089217fc2fb858f02a62cec3448b410e3e30268d68d369683073c8d68c6c8d131974041840708521a2259dc65518151a2632a8b3b1682173c59c4153839e04bc21780c700ea029432a815702aa1a2411d81530e3e34dc1a183531a69054e0e7812f08ae0804227842f18ca054c6314689839e04bc22b8201089e10bc69e8d1d02a70a540a9423b8062101c04486a90f7e1d2c34441cf825e02940e780d5047643c46044c1385c616bc5674c0989e2487a11dc12f039e033406a8ca100f6034c63e8c1305fa032c0528069075230242838cb10476466c1fd841b0a320f72658c06505360322604c12f089e3022650d0f118e508ee95190f11b4e36dc2d7823a98fb43c46ac4c13a1e231cc38f8d3e9813073c06a80cd01a604bc32a84490d76369c6ac8c730e3e34fc603c2fd16bf16bc5ae423b875217fc2fb865519d234820e7c12f014a46e409780a5039e10bc285421785524b120e7c217051e063c0978075014a016405586b50f7e1b5c378874304762d7c0e78c7c96bf08ec09780a511270fc428546e5843e088c65843f188a6115c6d2423b825e02942858217051e01d40c7805901561ad43df86d70de21d0c37281cf1826224c03286b70f5a1cf435987bd0e920bf409784f1018e11246d38ca1047a438c22f41d1816a031c16241cf85fa0a3c0c780750caa13441f885af07e608f444b823b16be10042e18007039607440e7824d0cde05640b6808521be301c604804d0145224e37285cd0752085c1478075031e016405586b50f7e1d0c37882fd0bfe17dc32a858f1126302e9158b58912717342fb83a90bfe163c17e828f00ea195426883f10b5e0fcc11e8b570476170c0e681d1039e15b460590de8dcb04bc44986e51b5e33d622b8c5f8552177a372c12f014a317c372489399ea224c8fc4cf5825e33d414d86e524c636ba372c065042e0a3c03a818f00b202ac35b87ad0e7a1ad43df86f10d661ef43a482fd025e029432a86e525de1a242b1840107da101c96b88970476142c12680b508ae027c63c4cf5825e224c6d7894d88ae4a8a449c217051e01d40c7805901561ad43df86f10d661ef43a482fd025e1b94052868907da08f428581cd08ae34ba372c0a50a161aee22484571b6d1a264a6845c842f04bc10b80a52371085e09780a5042e1aec3448297031e04bc03a805901561acc3de87490dca4a644498c6f814a142a449c44919ca34fa372c689052e063c09786e502a6224c6374c7da1a2366a637c12f18de02948688d1898df029486892b891270a5c0c78337a3f201d405283371a16224c62fc0c70a15224e03f86550496075492d433780b202ac35b87ad0e7a02942b792ef0a161124973415380fe01d402c80ab025e029432a8299252a1c7c123824b049a071c0a990d11b361ad43df86850d661ef4353807500b233d46378035066d054e03a805901561ad43df86850d661ef43538893006a086c68e8c6306da054a449c6b50f7e1a1435987bd0d4e01d402c8cf718be0db4018815382a6021a372c29700ea063c02c80ab0d6e1eb439e80a51a7a341c37290d11a751b96052856f25de43bc69f4689825e085c34446bba1a23632344cd4500fe31f469786bb1a8a01fc63e8d2f04364b322b5c56b1b3634ec21891f11b3915ae21c84331a7a47c46d3433985120a4c6854217814a04fe22b850a825f04bc10b83390ad604fc9018d8e827f1a2403a818f05fa04fa344c0cd01aa460a09fcdc30522449c6d0844100b202ac35b87ad0dca04fc3448d5f112633f632a8b630b9e2d72449c05901561adc3d6873d0d6a1efc37883ad0456089400583691b8233f411b8d9703a6155402a824d03f51a268938dc31b421104148805901561acc3de86b70f5a1cf4372813f00ca1d24052829b08c236c434492d925d51a26040836707fa100422f413f9b860a446d080a500b217fc2fb86551a4e163c0e6856f041a224c171813f197515ae10b83391a86020463e8d270ad6020414c8688867304bc10b8dc31b560ce406980cd1abe31d48d68d8f0e3e350c2d782fd0caa2d726c9cd271b8617fc2fb86551b4233a62c78c158ade2d5a38fc29925490ce610b8dab0672363c38f91d51a4d1c7e10b856b014a195414e92e506850ce609782171b8610f403a8059031e0a5c05586b50f7e1b5c378874306724a646a185af05fa305411e800702b10ce609782171b8610f403a818f00b20a5c05586b50f7e1bc469383391a8616bc17e81cd04790ce610b8d27025e370c21e8075031e016414b80ab067215ae10f8d5e887f18c486f433980fe1ad43df86850d661ef4353821700ea016432a8299254a091c1258c75049a071c0188337a5f6021c1f5815382a6003210bc217067215ac19b80cd01aa47546744337842e04bc19b83390ad608041488081230e064403a805901561acc3de86a70e921c7c8ea8d4b25a6362c21f8ce88e3f04bc8c380750322085c19b83390ad60804148805901561acc3de8749014a0a6c23092d30e3d16b604085ac8e3f362c8e78d748ad70bf42b545ada5d60d9c27985ad07f9)))) (q (q (ReplayFast.packedGroup 6 0x329c0a082e3026e1b2c3cd86b901560334608d1c718c923a60978d6f0caa01f4052816b01ee03b48c680591a8a370c8f38077230e1b2c3cd86b9192a02aa473c3f1014a142c2fb8c090bfe0ea42c78c7b07e204bc05280591ade239c1f3808107fe00a41b3917519ba336491284410ce20eb4474873d0f5a1adc05580cd18e6466c62e48e798120fc40978167014a3044473918d18160a646488d3f0b5e36a69608daa9a7f46341704c95819a32ea473c5f70bfe0ea42c7812f014a335466e8cc319b2174407586710ade01fc14c88e70191304660483a91b1a04bc6b78c7b07e2059c05280590caa0354608807d231a05ac60580ed01ee0a646488c9500ee02ac35b87ad0d92479c25391de982303541d48d8d025e33746618cd30ade34d2605c6552355174609792ba87e30fc460580c70182302494c85d108c304bc0b380a519aa337423091d0981704bc1f886bb1ade031c05d8c0902ce029432a8c7b1b52302c69f918d02d6009c07680f7049630442d78dc1224e11846ce4dc19b2e31cc2238d9a9a7f33542238cd08d77031c05d812f02ce029432a84490d76113c66a8da702d616bc013824b1a7d36a61f880c7025e02946d4846119aa37046d84da9825e35bc6048c7b018e02ec0b380a50caa16b48c6816b004e03b407b824b1b2e03346488cbb0b5e471c6384c918bee17fc1d4858f1a8646ec8d245ad825e059c66e8cc3230647421f8c0c10176302409780a50caa16b41f88d6f19224a6493391912421324609785ad07e235bc6048c7b19210fc606380bb025e059c05283f121a2113c6d485af1b35324606a842f018e02ec05280590caa48448c6816b004e03b407b824b1b2e0f9c89392591a3232cc648807705c605048f24d97885e04bc0b380591b2e01dc05586b70f5a1b248f385af1a3a32d48f88c92a3cf016465f8c9b23e234ba6cbc42f018e02ec02c80691b2e341c653807905c602ac8f39250a423035421780c7017604bc0b380590caa334466e912723a2334c94a871f048e01e46608c5d049a02ac01a8407242a022a906c0d5085e031c05d80591a6a365c901ccb5192601dc019814122f916b660485ad08b203042e8c655017602948c844598caa031c05d80a502d6009c12580f701da4634097816708b2113c2e891fd832632fc65a8ca18b5e329a2e8d26701aa10bc097816700b217448dd807701561adc3d686c9194201642b78cbf193647c6171924e8ba30ea42fb85ff0b1e035421780c70176016469a8daf1a3a365c65a8c93039a01dc2e84459a31a0ea432a80c7017602940b580270496499c01480d508b610bc09780591ade11641fe8401256601dc8b3c0ab22ce1aca65dd1c718f132560978d6f075217dc2ff858f24ce01646e18d431a4e32ec64a80770ade07342e8c2e30282174458f51bb9a8a15bc68351a59a8a341c653867105c62c7a2d6c0d5085e04bc0b3805919ba0a5c2d6929923ba47442278d6f19b202ac35987bd0e924b4a2d6c12f19ba059c66191a523a2113c2d651a5825e460e94a821b198116b60978cdd198615bc1d485f70bfe163c14b80d508b610bc02c8d6f08b2336433888e901561acc35b87bd0f5a1d2439e85ac981304bc0528655053e46ec14f85df21de04bc8d291831811469609784571ade115421780c1017643bc639829f014a016432a8da919a201dc147918d02d602ac65980ed01ee1adc64887ad02821b2409b91a505c634628c1c12f08ae11448c191f1253204bc22b8d6f085e030405d90ef18e60a7c052865523fa46340b580270422158c69a828f256547f68f89299025e115c6b7842f21de31cc14f8cc7051e26f28f8c12f08ae11448c1812f08ae35bc21780bb053e029432a91f102d6009c12591fd051e0a4c68351fda1de31cc14f89bca3e304bc22b8d6f085e43bc639829f19860a4c4de51bb999a01f40b5801b02a604bc93e845708aa4af46c751ab80fa05ac00d815298e704bc05280cd01aa31cc8e38cd4a34b04bc052865519a246460b5802710f5460e6698dab231a4b028bfd1b70d3943be22592a29b1704bc0528655199a34dc03e8d8a981333546048dc1a31a129c65b4da9825e029432a8cd11b1634ea6cbc12f014a19546698d3d1b1747f40b54d6f8326065c65d918d19b126f64de8d3580b201e434892ee99d3031c1a34ce585564692650d2411a5d15b60c7856d16bd31f637285d89817302c6db84471b49304669f84471a75302e22584551b39302622b844b1b612d7e0c781911b1d2d0605291aa8e871efc3a14b3b80fe0a6406441cf81020fea0a9c0e7019104be09781cf02a6034c06a856d235a31f20a9c12f014a054c285456da1e2362a202c0dd1961055e04083fe82a7073c097845302a6361c0ab8d5123aa0cde10f8d1882af02940638655039e04bc2298d6f02a7073c097844902a6362c0ab8d5923aa087c6904157814a031c32a81cf025e11240a98d8b06860d4c6ba4153839e04bc22b8201089e10bc278807500b219540a98291066e47546c48c1109a216bc5ae8c0102ae02ac35986b70f7a1eb43a4873d08be4bbc202856d0d350cde09784571676073c10081530522113c217807500b219548fc85af066e02ac0ab8b5c9677073c097844f167636248e78d7096772cec0e7812f08ae08040a9865516bd2cee2178075039e04bc22b820102a6) (ReplayFast.packedGroup 6 0x11660368655185230746098c5484770bf4269823b1b850bee1ff92bb248a34dc69e8d07194e0b8c17d83a921a2358a17dcd45181a17fc2fb86551a76163c8dd8acd163e2c6417d84d10cde16ac2d290de87ff4914036865d053e43bc1ff8167199a334c60f8cc3193a018407182e30b5a1154064807b08b116b664e894d19a2129c66c43ffa48a0ffc2d680670752115486890ef053e197423080e3019201ec21491d30caa0bf443288971116219c1f682e31a3916b614f894d08c216b487c8d688b5b253487782fd10ce16b43728d9a8b5b197432a886709a6349c6d082e3159e0fb42528ac71b760f3c212446180da43d21ffd0ef053e01b432e8c2b1a6e34f46838ca700c2038c17183ff08aa032403d887d08b310a41f6886c87ff329c4a6928b1a750fee5ab815513da0fc6907806e847716bc6c9420fa47604ea0d3c043234504be6b884d31af5029614f82c680db1954052806d239601b40528655025e02040d3816b005233a41ff41a7834e1182097c06d014a1954107807d02d6009c8fd8655041e01f4052816b0026009c0d3806d025e059c11d88e7238e47046bf81f724590b863cd86c284773394036420f80da029432a91cd00da029432a91f70ba1069e5a0806d825e029402c865507e201b4666927d00fa46340b58c09004e00a41078d89224e0ffc1fe8d87018e10bc2288445089e10046c5824b034e363c03b8195047602aa107c12f00da333432a807d014a05ac00d802702ce083c68992991a6e16bc8638200841f0fc4346806d87e204bc052806d041e019494c87a9066e0b84893808107ce04bc05280590caa0fec8fa8cd124b2034c0b5807700520ffc1fe842f088a113c20080ab1b3a1a0c57343fb8102029402c865508b20fec0b58c0900520ffc1fe842f088a113c200823b015601dc0398c1084771acc3de874908be08ea1fdc12f014a01646648c9d23ba3374069844101561acc3de874907f6129c2858cd888b304bc0528059231a33248ee8cdd01a6110405586b30f7a1d241fd8157005204ea1fdc12f19ba110466480d3088a113c66a92d319b10cde2288c5e85c346e46b7420f87e201b489383e7041e0cdc8fa420f87e201b41078081014a1954230918d02d600a41ff8459088a113c11dccb7094e36c2107c12f014a11440ab802922ea0fea036c12f02ce083c11d92990ba246348fe820f04764a642e8865500fa02940b580f707e230248c6926700b201b465a8c931a7a00cc0a0807705c202ac21791870a1636aa170c059226901b6107823b2532174432a807d014a05ac07b83f118124634933805900f201b4055842f087610f48c7406d825e059c94c89bd00b21acc3de869d05c216bc0368c8485c31acc3de869d00b201b464d423b84760fc409780a508c2463417081931ade434465942e187e208ec1708c5b23e90b861078c7b07e2118403e918d18121954052816b004e03b407b86cb05c216b421d843d0862464c6db45ada4da093403c865500fa02940b580f701da46a40b68c09231a016405586b30d6e1ef43d686a70d9216b410f8c83010e318c132925a8b5b01646548c8923e2342a170c6b918de23a211dc20f07e204bc0b38713253217448c68c0923fa174432a807d014a05ac07b918d24ce0ea46c6805905c208ec9018d3c84770294285926700b201e405586b30f7a1a740978167231a195403e80a502d603dc8d4816d08921aec2d6823b0b5e32ea170c5d1231a04bc0b38da9137a4a2c2d782e0937b328465f48e79aaa34cc2d78d668e27083c1f8812f08c21c4c6b78c0b08b21aea389c3f1041e31ec230865500fa02940b580f701da009c8c68c090d96142c1078c7b07e2118403e918d18121954052816b004e03b407b86cb137a0fc4230918d043e1c4a372c4a71b551b2e32a80c70496365a107c20f18be0fc410786cb11ce01f4052865502d6006c01486e51a1634641d88575045634aa372c3f1041e1b2c473807d014a19540b5801b0052087c1f88d510dca0ec2473c12f18fa330a365c20f18be083c3658c0b07e230242ef82a511ce47e2605c12f014a142c6b74c09814a471c63448e786da10e403c8339014a463402c80ab0d6a1efc34292ed11ce26f691f8ca491cf195403e80a502d603dc0768059039a0034019821f19111b2e1078c5f07e2118609783fb999204bc10f8cc2841f0fc4052865501760304063845507f605ac01384611aa2087c1078d1888c30fc432a80c7017602941fd816b004e092c3d480f7231a04bc22b8d6f0896030423082110ac615dc36547a9a592332c69946cba41a36d41158d588b5b31cc02c8c85194e01b6019806c88c30fc422592e923f210bc1f88339025e115c6b7844b18e6031c4de43fb825e115c6b7844b18e6115421780c71992334c66a8cd1051226f21f8c12f02ce029402c865518120fc4666927d040201f40b59269005203dc647814107f601dc14885af1b120ffc2178445089e31cc6c7819522f90fee1f88d8b053234da1f8cc09014a19741f885ad25320a6c60584610ba2116c04083fb07fe1ea465845ad87e204bc052865511ce16b4040912707fe3344014816a8b5b239c6048c7b07e202942d68c0b0a160a648c6812f1ade23a435c8ae71a3a32d433882e316511ae632a807d014a05ac07b80ed231a04bc0b3805900f210f42d78d07190a)) (q (ReplayFast.packedGroup 6 0x1186073829b04760b1a1f8c19b01910ce601583a6849301940239178847701b41b08c32846f074c0fe421788aa085a100d19904fd069e0239128827f04fc1008cc3199201b460f83ff0432330209fc201027e344c6a5806d186a0ffc10c8cee827f080409f8d1d1aaa01b42308c40827f080409f823b033e43c40d3823709fa15ac21e8339031e01d4036865504920fc461492231a4203840e1850d08c61d3c39186bd0d72226419388fc87e301d40c78201067204fc11d90f1034e067c11b84fd0ad60fc402e843d21e2476c05586b70f5a1cf4036805d087a067c8688c3f06da47fa124c5ad04910bee17d832715ed13f6100813f0476069c27e44598caa0bf422c44fda1e2067c11b86b307e3038403083f0846f0ce40c780751ace34bc6db805d0862035c05586b50f7e1b5c378823700da16b462a423780da3154070818f00ea351495681cd046e09341288c79242646240b6868d1935069e878818f00ea0d2427e85d10ad6092403081a707fe0384030807f0cbe197432a85a4849301fc0368655185201748f0824d0492075492546bb89a2437a2e8c3390cbe13f432e86550ba21acc1ff82790d76341c67082fd049e288a35dd0f10d660ffc0308349031e01d40d3805d245a47b410c8cf88d6701b432a8c071855174632a88e725362d7227ec06d18aa13f46b345ad81c2018403f865507fe16b4037423b840201b411d8c411a3a3554230c3ff043233da11dc20100da08ec2e88c2900c2069c23045d18ad61184343929f2495118603f865f0cba195417280bf016611841ff85a58502169412444fd87fe13f22b5c07f00da195461780e107fe15ac2d6c01500864a04124456b80da4404617423b84761a1c23044fd9a5e086468142e580fe197c32e8655237e091a09fc65d0cbe080409f807f054a1954123824b03aa0a0400e801505ca468c32a82a500fe092c0ea83ef80da492c61442e580da468c617413fa5a204fa11dc20105ca0fbc2b585ac827f080419c818f00ea01b409f8c411a3a34f402e81cd05fa1a1c69e8d5500da310432f865d0caa09f46388251019e08dc51286f10f7e1ad405584fd1b5643c46d384290866286c6cd840d0772365209fc201027e43c411d856b07de1a1c878846087df0bf41008339031e01d432f865d0caa09f42e88251019e20ac51084d307de349c05581cd237915ae878856a847701b461590f11a8603a411d81bd0a42350424f83bf1a7508ee9079102827f080411d813f0d651ae6218923c8d671a1c2d6468d81e20562343c04300c2468a2d6c65f0cba09f421482e505fa17442d684d31b6117462698c748b5b19542038a1b04a215ae2698d5e87ff011c881423b8672063c03a806d185231146158c2f00ba035c21882fd039a02ac35a87bf0dae1bc411b824d04a2093c60c8c2300f601348c480db1836026c078816d02b108060368655040202dc061818b047633346698c1f198601e402e829325a24aec66e92950e3e091c21e8cc118ba093401d83ff07f6034466a92d503360f5464e84a319ad0ffe0368c1f0812101c66783cb19a908ee11d8d6906c20bb211dc23b00da17fc2fb85ad07fe310468e8daf0ad632d417183c50b0e36b42b38b1a87ff08040cf83fe88b316bc95843ff8ad616b411d83a90402062c06180b70caa116494a871f048e09341ff83bf08c10ffe1d480750bfe17dc1ff83c50b0e174222ccd6305fa116432a8acf0b5e46122d6d2d104010bee32a8acf07da2b1a11dc2010476361c0cd8cae847717dc10080c5254617fc2c785ad0402067c10080c5254602c406180bd016e195411d846105f6169412545ad9a3a36bc915819b196a0b8c58d456b8336080217dc7391a850806100806d0ad6307a100c20100da15ac61a420180ea0bec32a820100fe0a64125801d048e093438f9295031e16b4341856b0d0d174632e8429230a11642e88b210b9e2ca2343c06d07fe3102341c0eb088e03222b5c20100fe195414c856b04950ffe0368c55087a30a402e83fe8ba32c641f68aee8b5b1954100807f0532092c00e92950e3e091c12682fb00ea063c2d680e30b4916b66c6920500da31041ff846101d61124064456b81c616b217dc655040201fc14c824b00da15ac05a82fb0b5a307a17dc2010ad6115405a865500fe0a64125806d05f616b461a456b8532177a17dc07505f643bc100807f05321954123824d0e3e4a5411792050ad6174495180b50caa01fc14c85ad049519be00686870d55174603683ff188116b600e85a5802a01ba1ffc06d185231146118c19052600ec20380d107f74a8404542fb85f633344a68d6e85f725345af420180da49141ff92bb05f6080403383fb186a35a4071836107e30fc40dd43fb8caa0bf41fd8d1d196a36bc1718ad50ce243446d543fb87520fec2d283a907f6142c22c45a588a61166269886705c6349a1fdc2fd0caa2b3c26985af1126370a100c2fb07fe4aec2fb806d0bfe19542c78459186a36246898d8704020184071856f0b5e0fea22cc5f707fe17fc2c782fb2576491432a82fd08b2347465a8daf24560b8c566445985f60ffc95d92450476142c22482fd08b216942fb85ff0b1e19542d68d2f0b5e49cc6878361166916b632a82e3196632fc4de8c148b4b17dc2ff858f0cba19545678acd0b5e0fb46978da5158e15a421283d11b89) (q (ReplayFast.packedGroup 6 0xc420692cb18d34a440444c638e9e118a62fc031259531768af834a98b713743d143f180c60fc262ac0c3037531461ac829d24bd00d601a92ca989b0bf40c7815898930d4c14e82c68017002c1d64c4588a60ec2609c031019a304a620c2cf05fd09d6206808884e709d4139866c987f48e43e04c398902046a61ad12f03ed30ce1b783b0985f158c1d84c2b8d161bfa614c0472201308e2b48c1f86d20eb260ec525038509ee22383b084ef09ec33582769837061c04d4c19a22a153260ac3950b8a44fc2ac464780621efa1abc3570c8d304e04386af0471304632c8c0d8e560d32605c04d04ea108c04f4c0983221cb2323c64705dd301e38586fe96bf01148804b418f8e1dec288489581ea225409d45d18096060c2e847d180ea46d21fdc07307f51f3606b845e8f9710e469a47c980ee4a3a3e2c0d508b91f0e02f92548f7f01cc94947bd8c2e44323dac05122451eb632a912c8d07019c34147a188664baa3cfc07325f51e7602881f68f37185c87f454b8c22152a2a6c6110a99056603a8158811701cc045423980ee08e21d6c05f0759021e039808687e701e41f9420d80ba083209bc05b026d02260398088811b01cc04642dd8c2a0b7216dc61505b50b7e30a82de8917184c24544898c261222243c613090d0b6630a82d8847b01dc11e463b8c1e18ea31fc60f0c7d121630984848a9f18442a745478c22151a2a4c6110a911d9e3da87668ec31ed43b0470f8f6a1c3a3c1c7b50f051df63e287c28dbf1f1436f46c18f5a1b02396c7bd19d91a063de86808e571cb439547198e5a1c62384c72d0e111bb639686ec8da71cb4369477b8efa1dea3b7c77d0edd1d8e3be87628eb31df43ac47478efa1d1a371c77d0dc51e5e3d087968f1f1e843c747458f421d123c2c7a10f091a2e3e8868a8f231f443c8478b8fa21e2a391c7230f3d1d3e391874e8e6f1c8c39b47738ee61e723b2c79b0ec91a163df86848e631efc39846598f9a19623e3c7cb0cb11f0e3e186588f571f2432c47a38f8e19622f5c7ab0bd51a2e3d185ea801b1a2c00646858d0a0032340c68100192cd617e818f051e0cca573c0f300b6472243dc06510f52b1e30a926e94eb06748f14a1b8c6645c24f6c07f228926f603f913c8ca7185c329494d8c2e441a47ec6172211028e03d80a2813f01ec04f455b8c32156a1fcc08107f10ff604083fc84270194109421180ca084210ac0650429092e03f824a848701fc121424580fe0912123c07f048d23a603f90dc86171954185464b8c2e192a24bc61b092d027603d809c813701ec04d40a180f6028209dc0630275156630c85588ac318642b0455d8c3215722afc6190abd127630d849c8933186c24c44958c36125224dc61b0935193630b864c8ca3185c328464f8c2e193a188c65506210c3632a830c8613195418448e780fa43220b2c07d02c9058e03e816282d301f40b4416780fe059a44cc18f1add01b603692429127019485d486d80da3152433c06d189920ae0368c488e7b01b4622473980da3102390c06d187d1c7e0368c388e2701b461746f980da30aa378c06d18511b960368c228daf01b460e46d580da306a365c06d18311b260368c1e8d8701b461a46bd80da314235cc5c50cd91ade6f5816f1ba904e603181388d6b1e8437c46b3884214922e8c0db00f6027404d81bb0ba2172418c82788d532d0c53a468d833649122e8c0db00f6027404d81bd0376172413990ea8b5b172413c420f80c6066c107456b8086018c8d144fd8b921092230c19f21e60c640dd4459833e14640de443b8a3206fa1d8c06707610bee0cf850a84031464885416ba2361422097c7730e4102ae3de86d480df01bc097807d00da19540cc816b0036004c8bc8c41186a01e40cc91a902f605b48e3918d00da30bc60e924d1832306c144805b032600e410080870d521efc35a86b90156311421d90f118990806036824d04a249b4615406f80de0194097807d0caa06648c8406f825e01f432a819902d6009c03781678caa49e2037c655025e01f40cc816b0026006c073806d02ce01bc61a41678caa01f40cc816b0026006c07391c702a2059c8c6820100de085e0368c328403039c1b0806f00da19746148c41183a30ac17183ed0b5e080462a90ef0851080617d8ad6827f07b486d412f827e4a640978cd32576085c668805f087211846648ccd00da307c0709299198e0a3c8ee806507fe01bc6608013005e010c024824f0d1a31746678c9d019e10240c983fa825f04bc09f82011a9601b461a80e1253234dc6c480650cbe19741ff806f19de09e40228043241e01241278c8f18da13f46c2420180da30d4070929900ca197c32e8200825f15ac09f80650b5a1744359812f08b2360a097c2a924c604ba359c0e10bde17dc32d806f241e06fc0dd82f70992067c32583d70a4d17462d680e1027e1184032865f0cb60d9403780150ba201942f785ff0bee196c17982130b3e192c1e185848d1b019495345d18b5a04fc03280e100de005486345ad827e4a642d6806d19ea43d22d6c06d18821acc62a45a58552475a2b5c13f25321184032806d1856038469e8d330cbe19741ff806f04f20114021920f00923214632922d1a7213f6215816f08122672230c13f2532019432f865d01ce1184100c249040213f222cc4591ae113f6073829b0589) (ReplayFast.packedGroup 6 0x185c03d807d0c2a19b40c485b70212205440d882f106e207693a84dd2225206e0088023231a171c0fe48158b6e0b3430a8011004609340fb82db0e121964040807f09ba223c0f48ea9119613441188fdc8fdf01ec010801100fa1fba408c3ed09a9200625d84868dcf219442488770c2a0b3c37182db0e121b9a3f7c12903111b9e040806f0c2e19b42db91928dc701ec03e8173821206220a4c0b90046475c33d8c3f029205cc37186e70fd6043c42446e7815a19ec05b88110fce1fbc0aa88010dce13140de4801815a0044880802300fa3d846f8820b0436088c4008f5f1ed2166c0fe46e7815a004488080bb016e01f440a86e71f7a128c2858fbe8dcf0b8c10d86e6902b01f470382e306aa3822408c10f1096055409a807d1ec2082c50d88568dc7008400881230172008c8eb88130fc2204426381351a82286c40e81fd103e07b41058f6a82e700840088123187e01fc03e8173102620543f08efd102105ce0108011024602e401191d7187e05cc3718f0f0fdd1b8e0b980210022048c05c802323ae02b48808c3f026a3bec6ee821f06c23bfa0b9c86510920b3c16d87070dc6138c0aa81728293206c0a488650fd6204c4248873059e0b6c383875909da469240dc81b109e1f9c08b87f8909f0444087884e90371f8440881151035052644684df029122360108011024630fc03f807d0ff222344278efd85a246a20a4c0b90046475c61f91ab102a0b4440882db0e0e1b443f080210022048c0569101016e01fc03e8355037a052426491b11df946ae0108011024602e401191d7015a440461f91ab0fde212c16682db0e0e1b443ac91b506c20d540a484c923623bec10f8efea36346c40a282e31e4d05260a48de905c637828dacd83111d46ae0108011024630fc05c802323ae46ac7874efd9dfa3c0a8d8cde9028a3d2a8d4c2db0dfe46a409a8efd9dfa0bf477b51ab80fa055409a8ef6a3530b4438587a78c621e9a787c2d100fa1f9c16d81550dfe3bdc787923905c60c028d2c4b1090d468e2768631026a12c408884a92296121a8ccc4e70f45464e26e8658a3230fb42da518f890e3ede16d8fb58e121d6a754c07b00fe01f47548fb504a23eda8c6c07b00fe0d8413b4cc58022008c0fb4c3f816e008409d430380fe01f41818cc5187d461e652827ea30b02e405682c690b3004401181fc905320a42de8858a2e323b42de883ea29f453c3ea42e98d320ba26d4c70922e10db61b68da88d331a643dd487d8b7a21f28c1c4f509ad45fe01892cb25221e7a8bec3ed211545e605c80ad0589348669087a29aab355424251718f7618ea8a2c29b225944f6027809ea26b16f411887c124720bfa32dc6650cc2196c169860b03c24482899c077050a49fa896c1d30421448e28480b108e544360758472a21308ac81051078c4e19d287fc0e721eb067406450f386c20b0a875c0e721bb067c06450d185320b12867c1d50485432677280391e8d1f3e3e787aea18f436431d50bb8a5a15327e6c40708063a227d5c69321853d9e74881451cf13d9689884d69eaf19e46f5c2ed0c9d371607480db1d1d370e018840701111abe12886ae9b83014409446af810e1abc9444db78b0208426dac18d01e605626d8cc0f08bd36be3bd87c6987300fc61c4dad80fe0a8c06446bf89024b2c35f811a9b5710842394da98d0a1a7a6d3c0550aaa07f2051c55f0b8a171c0514da5888215941d64da181fa04ea1a1c1a3060a0d0a6cec2710593037404f42c3859202cc1614d9ba28e1ca26cbc32f2186433c33b4d959582364e2cc8ab09b1f12b48194d8d880614426c5c7511b1343343394d878416404a6c2c52b0a91360e25684869aff19ec3364127825a004c0934d7b872612726b8c4951adf18142ac4d6985460d126b3c4570bc1358e06f809e9abf192c2fc855a9ab30b3438482d89aab1d643e34d5189ea352e26e85129a8b16e466a4d438ea612126a0c399093934fe33e85269a7b0b3419482e89a771d5424247918f561e5c2da46f58f221bd269cc39f0abd1c5e38b914724e934de2578d279a4e121a69ac321061534ce1be84949a5f0e648994d2b8a7600b226cc4f509b1349e3ac87b90c7934863aa84869a3b187c31e434385460d0a68cc7310e95344e3d8863c9a17186435c4d078242126a681c53b0a7200b267cc3150cd933de26f84da99eb31fc1a64cef836a06bc0644177822e05da676c4af199d33963cb87aa99c31a4c31c4cd9859e0c0a66bc1d50489335603c80771991333e349863c999b4a34665c76b0f6618f2664c52d0b693306151830524b932fe03c843d0e5932ee03d80db019132de00981f6996b013c04e4cb3839e055c1b8842c995f01440fe4ca9995e06346544caf995e3d940ca8fcc995f064c0c781971ecd32a60c8818f1f45329e229819911ce06d42814ca58c3207f2650c037075a45fc9654c9d808602720d0c0fd2551058e0d080fd02c5326e2e4842a992b064c17181369927034401e840d011515fe0738c91240115ee01480f901f60ec42bd857f0c1532468c48183009609c4096861b1905323e6478141028e3eaa647cf07028a3d5a644d2b703750dde1bb83750c15321603b828f236131f663e8c8386c60d7c3364c7d830e149416382c9018e02642394c798ece1dac26a4c7581d60b1a639c51b038531be013812298db))))) (q (q (q (ReplayFast.packedGroup 6 0x42b443a87fb00ca003c00e8e4f03fa47247eb8361044a402a8e4c21b043e0d847f251c7822a122a856c7fb05da42b243ac7fb00c242bc73747fb9f921fd422d806700c21fec31983e30c8221d472787e88ff719ec32587fb10e947062528f6a99430da465051bf9faa089480451bd90fe082c46f4855908a082c42a51bb8432086c71f51b190920b628a5c21f028e3c5a855cdf902863792730c7e500ca003c00e81fd0ffa07b47eb48c580ca018c03088c51bea051c77d48c580ca01840a281431bc121d6033806500c6003c00e85a103fa21d43f287fd03da3dac2528fd490eb003c00e81fd00ca018c25a887510a2231409a81ed1ed51fee2cf87fa90e722e4105886e8feb42bc4398065001e007473087f52066088c10d90b5200216840fe47f58fea3f227bdc73107011fd603280630fea3dec439867b0ff6409e31987ff8b3e192a3fdc7e9096a21d410588c68fd3452c3f447f590e639840338065094a051481390ab0cf61fec3f484ad04161fd450d87fea157019c25290ab10e639840328067204e02fc10f8c7520b53986033806300c239bc701ce03094a3982857c0c1017a1422727c0c1017a018c72790ad028a14247cc50ad818202f428490969c9f030405e80610a12393a81cc1c3063606f27d9c0611cea08847204d899c9e3e640a08f4490e7201c05e80c10a1246ec03190391b1246c443988789b1302f40608509100e46ec2638f2900c2018c6c48e0304463eca7c0c4e51f01362632180bd0182142440391bb2072131c25581351b113ca6032806300c2006c0078e2b1ef605040948f28a073030405f806700ca158c2f09037a15a40dc8138565207142b68de90ad0ace42ba8dec5690ade42da8ddc64907a642428dad0830ade427a6c4c06700ca21d4437888710f21394314858d0a2217346c48774a363030405f806700ca18cc8d5c5df0b1946a60339082a3270ca48b0834b231f1cac3ec518d8432390a8c3c70105b53e9e7d39142a297082c3ff5135817e02bc16347df901e1f7a88ecf371bca088c79150e98952452c2424fdd843e086c7f04fc9817a3f0605781c29f7f019c03285370b153ef610f904c9f4f1d743ba4f819ed2452c8a14f69822a360a7b1c669230d3d868808f5f802a475a78dd15f06993c3e302860903c51f2618a830a8db7125409446af818a02d40e146ad84c60b12003c37107f1000e0ef91d680030bf4128800302b2000400386ae80071b6c36c86f30d5a1f2400180869e0f026c77ec3170cd91abe14286ae9def0d541ae830893b30a341064937874a01442af484d99ea18fa40cc819109a243c08a89d8909b043c08b8970903324dc4d8811115311f7e3ef87f5022e1f92407c84d101e045440c484d8222043c42646dd9e363c742528ef882eb1b740ba4ecb8caa0c4c3364eaf8c4218e2754c67d223909ee1f0827b07c93a9626387109d4317a416e4e078a5a151a6eec5e7231d23d60ce8dac91b3187c31c48838a6e236228fc663085a147c24a487d89ba13d426a4843863a172404c827c90770e2c1ce802c90730ca41a648338c2a20ba2eec0b90046475c0a480bb010201fc2ee888311c623b41059005203216bc81148218c66203633d864c8fc7042416e425784ae226a3f0c4f310e5095e0a48c3f110621f433e81b704ae1f843f1864f104220ea3f1c80d01020084008807d098a049441987e3022204d48d18ef709a63c1a410c0bb017202dc31988390bc60d1c42185cf065e41d23f0c149036e30fc47a8821046201fc3f081351f0123d60a480bb016e01f40aa850b1f92377411884fb11e9377603f807d1f8134ee27681112349095e12b88fa91b316742ac48bd8c5e14bc86f48b589ca184c168832f2269223612c8eca90fb21f444648ad915a3a942018ea0915b101c2048fa6911b05244418c3f017602dc2818873101521f627984fb11b121ce09a8f9890530df469d481581720fae01191d6860736bc2894257910630fc0a4883f06060fac412860f017201ec03f802300fa138c0aa82d11f823abc7b182570cb21c6418082e323ae3eea3fcc75909091b9e2758cce87d706dc4694303907e0c0c1f586e70ff11f9e1f690b88dcf183c37387e109ba43a43d8877d0b7a2082373c60f00f601f418d81890212137437386590efa1c243d890e924ea1f9a373c08100f616dc2e186e7072610aa3fcc3eb09ba14343fc84b910291fe63fc85bd11792056307808100f621cc3bd851508b6430c3d8877d0b6e170c21486e69027170c37343eb8a1a204c18d83ea860720fc30784e9060621f43e0915302aa4a32181c83f1052183c274888d0b821f048a9816d0606205494643038b820b4411881550605223631284e90c1e2234447c77d0f6212cc31e488d810201ec2db85c30b7a1b9c46e88bd073e10aa414c83f09d212e443987591052045c2434829897213a4307888321861ec4414877c90e7183c3dc87c7218621f2432c2db0e121eec31e48578b7620ea427c4c30929212e2a488498f0a1c1240ec2cd021e0b6a371c2cd05b50fae307887d109221dc371881c87d30fa41f591ae8683183c1978340905f444c563481f8f621c04563481b8a5a15220a4c14905e520560aa88208ff3183c3fc8873116a1a4c87446e78b7a22b20a4c67b02920c6c1aa81b70dce2174040831b06aa01bc0db83610cf6) (ReplayFast.packedGroup 6 0xb2988c4fb09a94c3e2798302a61b18a427d869aa617055c222842ca61303141a253078052055a3f0c9930fc22c82982c3a11a0d4c0e18c8d7e9a6712ac69953018c1e18445594cf5865233d297fc8ff09ee233a97ec623111d4bee14c824aa5f3009c014824b018e055a96cc0c3018a4b6297bc029002e04a2757ceaf15714bd619082e6a5e70b3416e52f1a1862c82976c46d01914b8608a82da803f007c97052eb8c2e19e433652e9855e0d3a94bd2970c7933262dc8cc8a5cf0bdc67552e58c560ca433a52e3821205440c452e18182055a966c52f0c421e949665159a2b2310296fc7590f0d07860f081d50ab54b66125802b02ad332e30f84b9199621f2939d2730fa94b5e1ca8882a5ab1ec43a98486a5a707941be855e8e071c0c37152cd8f6218ea964d0e118054b1e2cd8537258143a62cd90e8a1c3438443e52c597962c944ca84f31f014b063198584a57f451c16f52bd8dfe0b6295dc5cf17b94ae62e78bc29233045c08a8918a56f173c55b458d8b1a1ec28aaccf722aa12123e7c4f50f9d4ace02a81fca2cf035c8b3413f8a5a166409f4775a2a61dd2958c01703f94ab62f6866ca54f0afc1404d7f8c2e35fa952c0c30385336666c9159158d4a8e0ea855ea53711ac94ac4c90a4d34de08b8d36a5270e542af4d378c4634da948c05508594a3e1cb842c9e533ca4861528b8eb61c243714cf599ea430a940c3a324fb07d42af52799e723d243388f44a4e71ecc943526fa28e0b6a934c60f0c262a82933c1990191498e0f282dea4bb1df43d89286a4b7045408b890ca4b30a6416352578f6218e292ac48b24a33ed416f524d87a64932927c1db0542092a926c3bb0b1107060cc81c0a4872adc2e78ac28dc31ecc37052418c3e333a91fc6930c7d47ee30f862514e1463655885b91575000614480009e0f1954783484d897e21326cbc62b1b2d32160c78c84823b00fc08e4f638cce3d8a2e8c65d0ba1448e22491228af711542bd50ff886e1f323e5c0d50f9527b630389eca17716e48fd403b807646327b4c4e51ed13d8614d8f609003137c4004dab81be36aa13ac0d104e9360e14e90fe89b3137426c4c6d81a231b23e1c2910f8533960ee8212936306944d84cdd834a0592669c5b9217533461949160998f13946c1479f819a1e7a3cdc6790f35330e03a807919a6449c6688077198e4a6466192bf19ba17fc2fb8ce4a47b19540b48029234e03140ab81a300dd46a605e806100ce1c8406091a90a16219a42bc5c310ad23a615088e8a4770dc424d523180ea01dc66c4cd58cc6488a475c8eb19aa216a916c457054a0322672c56f0b1e238266ac61519aa16dc41e87ab00e601dc35a81e904b933562db85c711b6339466a522b83e20972913c6972195489608482dea447130c293474583a6475a209c7ab0e8a104a90fc1152349485633184950bf6193a909c4950bf6192a908c59503d617046c2520d85360852901c22d1b0a1e04375411d89020472900c027002607f24f6c30b06220c544f64c1b81b6306a8ffc1d3042547f6303858a93b307344ec51fb86fe42ea8fcd1f917da16fc5d651f98b7616e45d351f7931225b41bf8976a3eb038c16351f1a242097c3d64c9d81b232728e4c347068a0c4c89049bd83b626f28dfd1bf043e47228f6c19b01b64802020c0410a8a0e0a4d8c44f0a0d176e2ed899b03da26822edc1e903d626c22ecc5d9018e176a8f3cf331bce069c78c4d1988660da4206803d01a212c425a83811a3211728f1c4b1096a12dc5de41338866103401e813307f547860de8ea90375477e2df8546a3bb05f404e51d389be12126d7cdaf0a29145e28b8502a3a307dc2af51cda5121bcc8995041a13e42342d79040a397061c33651c984363f8a8dec559235f181424d45d18afe462413485d0a353018c03084a70dad463612c808aa1d314dc2ac50af8f6e18fa856c23121793f0638482de9f7f188c31e4fb38c7645a416d4e679092153a3e7c7cf250d375e73384091bad3e3626f84869ea7086c7f94f298f621c043714e438a5a16e42a44e2d8a6e156a463d18d1c5922e629585468b1b1c0416f45898b1a17e42c448798c3e19ca42ac5c9013210b2407c7b10ff71c0416c47f583da2b1a3edc7530eee0826272851280af02f47e08057100d04c626e869a80af1fec26380570262167c8de41318ff6015c324813100ca018c00d800f1eee05040948f24826301940308e2280af19ec3fd87f508b6185c033806500c6018400d800f098e0f7c1be88b90c8604a409882090fb608ac02b8f7c8fb7019403187db06c23dd23edc06502820d84791420980ca0184378801b001e04a400e8e2d1bc2203c18d83610cda38841138e110aae07f2098c7fb098e19ec03380610fea116c1ef837d1172190c09880c1017a0d842848fb28263018c111821f00ae0d847c640578036003c094806700c204c402b8f530282398a098c06500c23cac0a08e2c80af006c007812900c2007402b8fbf03fa04c470e821906c2390a098c14104363c8202bc4330036003c094806100ae215409a813302621f6c4378879022a082410383ab1bde035403591ae91731fec255864d0c3a18cc85791a91e5222e42b4909c917321e445c88c709ca04d48744e4f83fa21d62e3866c8ff71fd422d806700c20f8c3fd85a10b3e21d43f48e6090eb)) (q (ReplayFast.packedGroup 6 0x2f84266801f09a216c430a8b9f07da13843e091532621134630a85c508560d5c2d884d094c715649a5856089a32f9487485d925762f7427d93730c4e1f4c3be84d11f9e0604322c49d093619146b744cd8b620e6426645b18b7a2922266ca630c3e17144d886150f621ebc3c9877d219a133429b931f1615133695d8bdd10f213342d84a638c2a298c2708b9e94c71964920925d260a1c2425585910c0a12742ae810924c526c631e863b095616446b8401f862e020400f844f1362141c06181ab22911f6e2e292d686af18642e28efc803f0d5c1f391270fb648ec00f939d039e11449638a6109ea28dc9ba8a56803f48ec3ed801f062e0f9c95f8a63143218949d783fd0056005c98a84ab263218f29d7c3e70b8a0e7c1bd85590b224e8698c863aa57f48ec3ed8357062e297c50a83e70c2a438495f85bb146d4e7618b86190caa17141cf837b0cda15643228415092a12742168181274148ee1ab87db0b7a4e72447c625111d438626e90e08fb729241ab85bd0fb6185432c8709062e2c2c166923b059a17141cf837b2656157a3edc357275e1f6a9d8c4e115d54ebe18b865517ce13845cf85c51afe2f9458592bfa63e0dee302837a8fb729243ed92bea75b054426d523b85b60ff4084837924754afe30a85bd0cb21cac5f38b7910722c2a3edc5bd07ce1f6a37bd2bf0ded1f6e30c8be709c22e7c2e2839f1dfa19fc8748bdd09f64dca1abc7db06ae2f849d68bc682e718543d187ab228e1ad416e825d010605ca9d6c4e525e218545f68a5903e21e8c8a3933d16414e8e0f4933ca64b18949924b438efa1c9c1a74413810a104a3edcbe127460d5c5e38c01168612b43ed4b198c42189458c53ab859a2c829d4c1e50a6e4e962c8855ca7472f849d193a90fc24e929d4cbe1062e186432a85c50cda4ea433d8bfea75330041f38b8509ea21f43b787d7274f334459053a58c2a0f9c26e90e118014e8e1ab8be107ce2f1c6658c00a743181430483790f5a0ff42e2855ea73f13dc8b747e1975a170c52c435786ae1f845f092f1273b18541f384dd26f51f863f0839f27370dc41fe47e187ce2f843f084dd0c2a2eb452c85c326f51f863f08495098e2ffa783c7610ed51f862e2801f0c36020430284750abe15640ab80b5088a10b4026809b21823c1c18b912f030212743228bfe86af2f841ab87e0a6f71f1c3b790b8a60b126c24a8109095649ba978cbed0b8229623f0c4dd096618543f052a38c464c923f0cbed14b24bc42e0869286f70e7c24d85c5003e181c29d837b2712055c07b80c5088a4c140b2435797c20d5c1fe84dd06f20dec1b883f58936125408484ab07ea16dc93743f58abe0fd42ac43578b8a0e7c1ab815706f20dec24d84950abe156408484ab07eb07942c8858c86af0e7c2e28445085a0fd405a801f0c3602041ab849b092a042402584ab26f63c1c04d811f0302196c0164357873e1714222842d018e02d49518be1003e186c04086050c12157c2ac804d1e0e4304332912f061206841ab87e0a7334a1c9cbd0db0f6217a43fd53958bce46c29c9c04b01354c7e166839f0b8a34e42ac81e50b224c7a2c6c58d0c7d4e464248d848e07043c381538fa28e3a828cbc4f50c4d27a626e84e313d12a9e32b938d232e1374553538d89ba2aba9c5c095074210b2982c081260a00b41b8842d0302126a9c4d12106160a8c122526f8c1e49ba5d1c4dd17454e1e3078cce974713845d153858bfa0c2a9c1d01b043e392a670c60f19c14e060a8832106192a2e8a3878305ba2a2c2a6537fa1b218e29bec1090dc549be99287a30bce49ba9bdc5f90c3a34e431e81e50b194de69a68cd295170df4084849a935f4de454584ef135d4de627384e9135545ae02a8051093534d68b581511a69465e2e785b1232e441a951d2a304894dde2fe858a8d2b1a5431d53758b764dca863c5b9218e381a9b9c5b1232e189a908c78524214dc62e0877ca6df381c3fcc7f90f0d4db608a8486a54714ec95153638e124d8a9b5c37f1aa93bf632a8efc8c4f173c3138672a6d30b34689c7a51a254d9e1bf8d42a6cb07ac86d53638bce0b629b0c1151a4d4d7e00b9100a6bb12e4582535b81b6026a9acc11112814d5e2f685f10b094d562538e929ec3038c7b05353845e33229a8cfb709154d3e166862f0d1534ae2b0855b074634aa9a6c84905bd4d2e30387aca6931cac9425347a516331a6aac6131aa94d160f8931da63a430a407c2cd101e18f2241c63d0f621e043808cd309060b7a9a1cfb7243d4d0609a875b0da6052a99fc1f1267b0b3416c4fc19f82196299dc3131afd275e2dc89d68b6314bc2e785b0a67316f42dd89fc9ab3356432c4a4f8e120b7251aca4f0b8216fc51a4a4f949e170c5d249d78b7a16ec51949d1a55a163a4e7c9d12672273c27389d6a67313a42778b8e93a313ac27284ed13a14cde026809ca66b212416e53338eb21222998c2af04f1349e6ee8d26a65f12e43098cce8e070ca4381532d8dc645a68b48638a657079416c532983da3612993c44507f14c9630a8cce8fb713dc3ed8cc6a64713dc181532187b601241f1531f901e4a1a88ad1150a914c76166880e820b0de4082911702ad105620a8445092a11d40ab4cf98caa33e298dc3612202085a98cc7b10ed242e298bc58d0c794c5604090c1092a125c1b89313823e) (q (ReplayFast.packedGroup 6 0x1684006459b822a4d0a0f7c615001a166c33d8357146207bc32c870914924e8c58541ef801a166c33d835703dd166e2cd8a310c2a07bc3be872716f24a1452441ef803e07ba2cdcbe714962a3c1d1800d1496185449d8be1062e17142d8877d0fa64eec2cd8c352576157c1c791d10642441c5ee4a8f8b8a0c5c1ca8a62949724ec5f086150b621f1c3b7815117ce13ec26b493b89be4f0a447c88f14c914d6862853491ab113c1fc4535a64a2bfa0f7cbbb09d62e7a006c01f001a07bc49d8a93155a49a48b88abc83df24ec006801f24d207bc00f8b8f0a6a235454784b911af3eac53648d5951e2a243a3c3ed26f514d6547801f171e2a7425c84119f5629aa0f7c01f171e2a5c5478cec801b24ec29a92630c2a007c5c787c70e8e2ef46018d55001a07bc1f690e30a1e1044240921289430b348ab41ef8c2a498c3d1914714724e8c57a400d803e2e3c5de8c031aaa185493187a3228e1f1c3b7816d05f22e8446b88d51496438c586933d059a07bc0f39157094200326aac4ad17c5300e5de801f171e185493187c70f8243343b78c0317ca4f043f392d2980735543e3877b17c6300c5d792c909ea36325dec01f171e185493187c70ede2ef45e487e7172d2c66331856090d312f49b04535927621a429a46818d021cbc1c14869a78a12e430a801f171e0c5c89b87c70f464c946aa87590ede451c3d9837d090e0424086811910d22c640a893bb26720b2c31f93a505b12c6625c90d70c7a18fc85f93a9163121ae29b855c90d30df425c83170a7a28344348151277642fc9d2863e90d321a443584b919ee0dac1c1872f0d02079c85f5339862e4ce29e2ca310c2a007c5c78ced8c4633b2517c109013d14d600f8b8f145e4f0c29a93c507da18549bd53c5945e185451f8afd059a1e8c8a384d08a6b007c5ca400da1c61d9c86b81910a6a03c400653c3803e2eea5c7c4df171d4e960f293a4a26f16dc36c8625226d4b4e30a8baf176e2bd4870862b09ea0b3435d85ab0ce51b6636c85c30b76284a89bc615059a18f43d887010ea61e9416c91d30a524b4a36ccaf10b7a2832006c1590db200325c9d1370c7928be51785c30b7628fa517cb930b7a28ba99cd389002a027a547d339151e280a04fc18901b6027a9e0d18319ee2edc1f68c02971f13742708b8e8f5b4eec3d6855a99970fb46654b9d8cb21c2416c85e7199d28c65ce85bb0b7a28c25cecb9d0b86291a98ac53b0a724c529dfcbc70b7a29021d1c5c5002e02541d18daea77b0b3431282e6a777181c29d9388a3a30c5c185830d27660b4c8e853b9817e0d129dbc12911b14ed615b834a92770e5449d53b380fa00649a5515589be45529d7c02702514e760f091d0a6eb4c4c184523f89ee3e028e8d23f262926c6074916c9277171400f83170fb6214c6d7893b012a18d44d881f70abe181c0be938892770c5c302860908f2157c0af87ac90a700ac00b853923a1214642988512629007e1cc801e87eb24ec535810589e6450a00fc105003e12ac24a86050b420fd43318558803f041400f8591098e0fd485ac4950cc635ba00fc01f020a2aac2798501098e168485a53738c8a2a4455d8af7158548fe05f8244a16712cc5554105820a007c5608645154f183c55584dd0efa1ec4865893c91b30c5c910819d0615196e2cb8ab686f7183c91f4105862e1714082837b0ab21584303853911b10dee1ab8105154e12543ed81210b8a0c5c1e98425085a0dec0c086351a72196c0fb4aa78b8a0c5c302860908ea34e446cc7ad030236ba082c5c5003e0c5c24e849b0956181430484750fb634e42ac87ad1b5e16441e98151012a10941f3810503aa0c241908abb15822a9c46c87b10ed2136a757c4f50b9e0fb48594a8f8b862a3a46cc8d91d5d4d2e185830d00fe4c4a909c6152426455a98fc07d00fe0c32909c2cd24254c6605680b703854c5618b9313005a057c9c4531385a60b54016530b80fa01ec0c451578c2a455a982c7c122a64a32910c18901b6070a909caf5164645c627990e29b5f4c2c2154ba38f82454c86b401f8a02007a57bc3ed21c126c630c865505a614ec30543f5898e1684909401f87ea007c266cc010b7a298200fc3f5099a0e6400f8ba30c2a30043b0c7c122a61e8c3b084f321720fb457b914312dd007e00f83170b8a10ac4d884dd2276116c30a8dae9ae312cc95147e1821249ba322c7e10b7616f451b43f5873213341fa9221257e16dc30c83170caa19b4322812122e2195c27a80571ae2157c0fb82d3225e07540a8830909ae0c843b787d724e14afe5ff85bd14bd498e93185bb0b7a28e2931ca5b0b862eba910c3f5099a007c27a84dd0c2a0c5c32c87c10f8e1c2486691530ef6488495f90e10c4e0fb45d98bab0a6e166c2ae928d03ca054493152bf89ba18543d18761257d4b5e2cd8650a57f13d459091431325488618b85c5227610ac22d8511136312ac24a849d0c0a18240c087ad1a710fd626689b10cae16dc1fa508d8b7a28524d8c9b109993b8e846907d08123b8a4d8c4f509ba185418b87c12442454c19084dd260a18247e790d487eb0c5c27a861f13621ec43d78769219a19dc19090d502a20c2c304860707e913362668be6a4c71eb491dc2cb05b13f3e0a8830a891b17ec246864a9ae3181429d85392626126a266c399099913460f482d8899b) (ReplayFast.packedGroup 6 0x7c451a8a1682e72e1c52d81731645363661584dd01222e1c30887a3228e363499e8a169b1b18443d1914716cd206e2dc881a92cf12cc4b34d698b324d926aac2cd0c561d9a615c09115812e1e2e085b914b5120e2418b8717e300345ea4b87970e120c0068bbf09ca183c54e8cec970f120c0068b6f81222fca5b4d21d08b92d9e560933f164d2c463c290ae95ef0a148e64abf8c4a4da229ac6112609120e29a8bbb157e2bdc5b385b909062c425b3ca47161207c4257931c8907188c308852d090607c450784af26d1120e241847d08fe4de2588c61119d92bde29a8bbb157e12bc55485b90c22299c26f8faa957f02445f24535801a2a7429a488f8c22235a29ac53509ca1844256930e8a6b02445e6800d153a13743088535111d206e31c90d910352a0e3b086fe8ec71d8c8a14a29836603223e9d2df21751bde37b8a488123024400687d317a9053610d814c8fa702443e98be08cef0c8431484fb1eca19da4b7c3ed26211f4e04887d31491250626f8bba8fa714b437bc61116162aac0f882cd0c6230ac99e46bb8c6219ce1668c2a8b574aec5f343f5859a4b82048c0910cf6185c00683f50dee13dc55886150b562c4426e896f0efa1d7c8a189868b57003404883f50dee2ac433d861712de137430a862909ee0c5c870877d0fa619cc2d586ba8def2fc452a8ab5162e13cc26e85bd0c2a1df43af914313150fd604883f51282137433d86171d9616dc51484f50c221f048a9877d0fa61d7c18b928d21722e1c0a886bb045e17a437b89272286284a514c6110c2e19ec76585b7062e14b435d90e092df16dc77e417383e20b340b9494187ea024433d86171d9616dc26e86110efa25043af8b25020a26524a0c52d0c221df43d1875f09e625048a18b289283254416686310ecd0fd6006894109ba184418b8a9d0efa1f043af915307ea184429686bb10f925063088abf0b724e343be875f12811f9e0f68a088123003404887e709ba275c5be896f09ee28a4541861515612a0e3be8af70fa633445884a2993ae2a3431486150d360ca4576496f97522fc455a84f30c2a438a3f3c00d0122137430889d7145225bc3f384f515ee1df43e993a68fcf137430887c122a62a0c3f38a5c9507137430887c122a6196438487e7157e07c499e8b2492df275c51484dd12de13d430889d70efa1f4c6688af28d7713743e091530efa1f4c3149271251a2d9c35d496f8c2225ba514c611062e2dbc5b48a8315ee28a2541c4dd0c220c5c57b877d0cb21f0454187d30e12454c0f89271251a0c840a8923b06152da627a84dd0c222da429686290d364c1486f8b6786420544165830a92df13744b784f316cd2e1e946938124e12dbe5b79171170d02460068a9d012133360a08f88953b4bc42de85b914a102460488151001a2a7466684f716fa4a343b787d719a22c4a666d28d09ba1dbc3e38615156930d61be854c96cf12d41814a9d812218440a884dd26091bde0f8817288f333448ad933c8123024430485fd05aa4c6423c86f70e2204a400b8095072e36bc3318dea88f30c5c23c92208def0c5c98c84c716ce11e6061819d229102460488ea51539024635788d9062e4e24015802708f212441859121003a0674048425d83e21bdc12e484983da4cf4424881a980746c440d42db9b360b6a5d8c7010d9d2e3e105857096cf48840e192370252060c05a8017072e055c2134a9d862e2a749c4446d88ca4bb2048c1571b5a024423684268eaf0fb41bf91d322aa1d5c0a8879726a6448257ed147274528d6166843e93af275c51a437786ee0ec2577d2df0a9d2ba61bf936e94c704547db4a4b822a49524a0c941020a29c24b3c623199924ee08092a8874703a40e180c508e507be78390b8803f183c920400d801a07bc555400d803e0e541d185c5001a0c5c2d08a630ab201f498a84f300ad007e0f7801f153e184c9b94853889e073a3d6c445039d1d868a984d68e8f00549d741ef803e00343b0867b06ae2e3c49d81ef0e8e191430a87a30eaa1f043ae867b10a6192c30e92c527561eb23a3c967003e00343b0867b06ae2e3c0f786150b761d1a4b3c01f001a1d8433d8357171e24ec0f7867b06ae259c5d88af10c560b3432287ad89ea185418b90df0d361f04294832122a6460c0a893850f59259e33d83570c8a18543e090cd1496185433d83570c8a1e8c3aa87c10eba454c29b86330c9612ac4b3848715d204540a887ad12dd2ba62439183022a25ba313cbcf0c4e2f0a525cbb5232e2eaa4b3cae9020a259a518c09f117b013c0c448538956214c24381151325214e57e810512e9200608a8fb710011d8649d81ef001a007c51888530fb62e3c29b8633117a18543228760917b185432287c70ede460c0a887ac90a728c40f7801f10a62e3c525864517fa185445e82cd165122f645e8b2894971854322801f171e1df43e98a4a951f20ec2ac4a4ba1c213d41f6862716ce3344577485392760c5c2e283a3151e01f40ae839510a615649ce8607262a4ee41844a31927628c40f747ad8c2a1964384831709ea1eb4331864b09560c0a3d6c7ad0ab60b2c9954a3189ba18545188645149528c654781511806137426684f5230644c45184c0389ba1f1c3b7918318012ef68908d690615292e3be8a4a953b005401393b6949730043e984f514632c846688b849277)))) (q (q (ReplayFast.packedGroup 6 0x41a5b2cb6506462caa5d7c32706992dbe83790970ce2426a562d33d180e34f246cc11f02be2362174c61f05d2347252dca5b1e9523264648ac496cf00cc9654a399472385c7ee8fd2965b02cc05a85e29553183c9664a39955228e2591cb23201a08ac7154b238442088c7204ad985520842562cb37065e2b9255ed01d1fea086c7264aa9844a08647114a939ca22a2e82a821f204129be860802d023e125a535c0990851296e52d8fa092bb0c8c4ae4a5b8282396251cd0071fba38e2507c0530251235e596832f15b12326194832715a51f5638787d481f303e407d860a906f20dc80382231c71223e16782cd1591207e40f928690f3138498648518c4618ea41bc2210456388a373c60f095e1b9a401d27310f102463af80908fc3114c1f14761895e1d8226bcbcd0962265a048c09109ae12ac0068a030c4f12bc3134761896e25d2313c4b712ed135e3138a5f17fe2b046028b270a5a135a313c0910956003431387610bf617f446484968ec300342558f568c4f189c54e800d0cf21bdc94d85fd09e2200c0a887e11481189e04884ab0c4e280c00646278c22189c0068679153a1bdc94d85fd09e2200c0a887608fc318443b0c4df0ec1189e5e3800d0cf211ac37b929b0bfa18cc0d784f1100605f4285844f084e0df454f81f119a61dfc86686268f07399c16c40918ebe024442887830c1220dc24a8497111e0e4c4eb87e0911f024442887830c1220dc24a839313ae184446b482987c64c8488047e182121f8430f926f262e07c42708a368fc31f842708bb48f07223c41b88510122184400687831052280c2968a170c7a1ec43c08a0f093a0df455f8cd303e22852507c8290c6e04241788a0e942f187c3128b28941f1e043808a0f06fa0e2466983fd03e2422c1f68a36941f41ec2a282de8f0721444478a9d105214b43088b1103e21e0a501c39308d61c4424e84751406198c0c1842c911f2a74428861111ae20dc44780909407149c0c1910f084d24ae0f8939891af235c2708a9091df08bc47748c9862e06bc0bd8bbc90a3024441b8a9d1192283c5ff8611140618241658497092a24ac084837d26f2455c27088509407195400680910c360c5c41b8a9d1192283c2e5866d17fe184418b81af0a3a0bc45de909702a213ec5014a0f911e182438848c9906e003433c88c9001a024418b865525d620dc2e5888f911e200a501cba3176d24ae56284fb21c62a4a477c3e70b69232e05980b10689200e0068317100523262fe8dea911f05ec6bd485183d628e241bc0910986003241ac4e1182120a655d8a59268a2c82407c4fb22811e0e55f8a148ebf06dc0064757826a3e5a35dc29d0689024654e80910c22188c35d84df199d1aee3118a41153e07c44078afe887f13845ca409181221d5c1658b870d7618445508abd14de137c296843e8eaf00340db800d0bfa1bde33c84c91bd519ce52f81f11581135e308862b0ce64cfa048c4d713ae1bdc18b8bcd0f06184404887570ebd02460488bb689af135c41447618ec21f02414cc05170e184418b8bcd0123137c04844d7801a06dc26b84df179e2dc427d897708222bfa3ffc6330ffd135e00681b709ad20160f88ac289af003454e88050cf20c5c235929b09e2067c5de850b02a205f422784d7084e20a43b547ff8cf213243ff4805862e18440488bce900706bc5de478389be13845cb46bb8c222ffc52f8b67164e14b435d475f97924dac5d746f7862e003432a85cb25d511be23784670191024627d8d68801b02440068bf082e707a498e400d801a2a740b984dd0907183c97e4173801a2dbc048c09102e6182416982d50dee1d7c5548be3148e2c240f884831196232498e84ab092e223c24a475f8dee05cc16a82d30596182424187830956125c24a810902420df4401892b106a20dc3af4803890605cc30487830956125c09084950dee0b4c1c488508f07200c3c184830a5a16e437b81730c1218444028d8d141d20165918b0a900705cc37b87830596299c312852d0c22344a3c1c09117ca1bde0b982d505a6182404886f709061e0c2558497092a048447784bf0712200c402931291df23c4477875e8f0713740b986f714061e0c165800d153a184432c870905b207c469a478394061bdc0488a5b02e62e1c241860909ba1e0a501c6f7140617040488abd14d6184426e8faa925707c499a8cd2911f04843afc38900591bde37b85b90ebe13746b8475f8dee12cc44746f78a5a05cc165861101221bdc50b863109e61e943af914312551bde048861102e60b2c29684830c121bdc2dc81f11516316a37bca6f0c6213cc3d2875f228624fa0b9c1730dee2f825d1c4e117453d969ca85489e0f12dc4c04d8d957e12dc49146f78a5a05cc37b4d698f8e4c343b783211f9e135a699c4fb186912a61c6849a882318a409a8cd124f612a20b9c173096610440b9800d1a6534d69928a129a67137454e92a2986b1ec43d78769219a34d426b4c2b8a5a16e46b4441182e612cc0b986111856280c2e084dd082130ae0b9888f8b7213744474b1196221522591c1f10c4a0b3416c87050e121e143dd854d1a6618f251ad1b119a51e0e30881f10f461e0c8a382df05b204242f48c35093514d61be849c82e7024429a815102e514d626e8b870a6905ce0488c2b09ba2e1c3088317224208bc0b9852d1b1a) (ReplayFast.packedGroup 6 0xc5c420855b104e16f40f284e31ab130ee71a83230ad23892612cc3b0ad23092471c5031c5e395447185e3817202ec2f18023042238ac7324e55817602e42ef92c69c6b01fc03e8e351caa382a715c5691c554dde3a28e2ca3fb01ec03f8e1304ae171c18c827ca35702b400c80b7017602e41f585df0b113abe2fe91fc93db162403f807d062227b49bb48158bb22052281c5031c5f02b40089100902b238c45880811206234c75788ec8a07205428193aa8d370cbc34d4e2b817202ec2f080b900460844717856511c5140e281856911c5140e01080b70172008c1088503027637d2281c0b90046084405d80b7094e38ac2528e290a32140a40ac8fb0b2218cc05d80b9102a46aa709c07f00fa384a718c07f00fa0c541864e1386260c326e6cdcd1c2609647184e5585fa39529d7c2c704ed4eae05c802323ae389c00893aa9ccb39942b38e26a75708740fe8e189a57171469553a9898e35ea9d3c5c50ab146be1cf91af1a714e962dd84ef0ef921262dc8848a6ff4dfc703539d8b3240f29cccea5072611d46d7527d8b8e0e9493e537d8a7607cc69c49478b8e0e7c04c8855220e10546d783d3072124be30c937c921324bc4a3811712114ace0e992b307bd1fee3fd85e90a954e5e2df8f64a72b03540698d56a71b32c42c35379a6f22a625e0c1ed178136a63128da92679318e9658c630d494e1655281eb14014e060f681e914894df613681f8a6f717a416c537983d627fa9a1cd731a3235b254bc6190c362ee40f68a96a33b17049a14547a33a151a397d1b70e5d4dce20d83a6a6e3107c65a514f81aa4b0a4f0c32f229d0bc630b82f11ad526e64f0811513714dbe25e898e96932d245ec51a1807e46829b5c4fb09e6260a40fc1ed103d2e3e3178b8ea6d340847cd82e320e54cc619190bd069608bc998536589da455a9b0c61b21cd4d4e1bc8156a68707c47b24d439a86495a8a4c241061d40f60f68f64a01f171c2ad4fe981c206f27ecc39f092937ae22b903c8d330cbc31285971c3a1a6494341a5834a37aa70ec20b2291231e7ec88c71c393f667ec821f04363fa27eccfd9044a403a6ffc0591bfd4046148828d050a40426ffc05b00be37fa99fc02b0046007400a831726e932be0e98cae9257187c2e0892aa273188c27991389ac701346b15339943e07b44fc533597c60dc4037532b80a6125217fc32f05a20bfa599c5c50ac12b7e5c18b33065e2b7a990c2a50495463e8c78ff920aa0864810518fa31e089c10e9006a31f3f841108fd29073463c41c531581d2149a986c61309da1df2982c679098a192a559d30d260929a60f481eb1565284698a8a6903d2284298ac1ed03d627da986c5970b322faa982cbf30b2a2fea1f5c3eb01913b2610f8ec8a60303e40915111a22232ba364d23d0d914bfe149872ca5fb281493a8a22a5e306a492252ed8e6e1ac2970c04703fa07dc2e3855883b7076c15091d6a5a718cc966c21501864912964c0e3197948860cd9220a58b03840e152bb889a0dcc1d852a784523782951c29f12b243da940c37111a949ee1548214a30f04548c34f65a4f617947b2527ba72e18ea939c11709da349a6a5c4f31a951a5e34b8fbe957f185455f433980aa0ce40ff52698862117a931c109092d2d265a4832f160949568608494a483183c277925ca477015469a5137895e44dc68e4a8b80d220dc5454ac58c562b12909c56f0ace42128a7c62b229e45828f4c23f001947960cc807d01d247a2046c43900be01e40c6929d243648a49448155011906060c0816483bf077c10951d1876200ac10951cd80fe0a8406451b181fa33728d6c09d002e0fe235fc0330d7d0d461ad83510cd946861b484810701456e8ad8726a32f4074171906ea30749d47da8cc6a2e30e642e38882a2ab18a48a79270919f12948414057a2aa4bfc4678057100e432c3dc877b1a9545568aa8056a2b71c5418051558966233a8a5c1170dc512669be849886030b3c180514985a20b9a02bc8f725fe015a8a1ce230ade392289bcd430f6144c62e391af0abd174633385d0a20f026464d50e38b924a02703c5b91c0d34e62e28d388077033c01d4f898b8e3e22870c61526012fc632a8bf08267016c09943e980f20fa286cc05b23c931f606f8c7ca17f086c8a550bb808e459285cc61126e142be15f82bd019141ee27087a294c7487c1678a62a0bf043c432503d853e43aa16dc2db175d40ee5ff85bb176540ae7a18e4d02823e5a806c28104fe0af41254fdd89ea45827edc08f254d10ae03d808108553f3e18b80b701720d149d943918a720e442ac4001819e00027dbd1ad00dd1fc627087f092870c9c4a148d9a62623627d5c5bb0907139c24148d991b200b27c4c53b03e6156a0f0c1e104953d5e05992a49e9706648b94b6596ca2e3276dd0130436391a76ac02d02be4d2a767c4f71681096e118825a9cd30e4423a849a9ccf19c47f64e4180fa01fc890488da07622347ed4d35810234d26f5c1ab061536366c6903d1daa094c7f24d8d9b1a093c12c8ece9b1b3afc1288fde9ae30c8c5384d69a0963b6c12c8fec84eb00f413a4cb7804e32da69ed02b1cd2087c82f4d3586e200b2689c3fd0a720dc42af4cd38546092a667c5af04712fc6015802722e646840628be382ae01ba5e4c37907f1056e7269051043e4072083c15b0336)) (q (ReplayFast.packedGroup 6 0x2b2c7414037806e0da42208563075a1d04352920700be12ac9418e8301a608949658e7d1ece460474381db121a2dfc7404c1d96b6371c0758c9f18b2315c73f821b1d0a39f4879836104d709bc1358c1c999f0a446674da5a5863a226cdc3b71d11356606a8d589847371c1ec83cf1d2a308c7444c9f9ab2327c73f80c3043e2dcc7414d6f81a635665ad8dc6993f030c8eb8015016244046e380b10186475c0e98e7d044a3a0c1638dc71d0a08941b08e8286eb0dd424d4c6384be0b1261fd1011b8d30ee0738e82984b352473e43f181ce0fc25adcc2516b63a541ff8e7d044e3d847414c259cfe2d6c74a8ac91d06069c10e8e7c95932b245adc3c516b63a2a5e0c56317823a3c1508e8105363a0c1548e9700b60a0c89987730baa031c06186711d26146c2844bc185423a0403b829b1d060aa474b805b0506031c06180d7086e43ec39185d50ce22e8e2858e9296ff01dc147920a8b0310cc2188435086e3a2c7468e931d2e020495d8deb0b023a0a545c19503222a2a5b9d25f16cb0d847424b5b87b23a44252820f1cf12d5602491029687035c2314b3187b23a52597c193031e2a2a56fc7451cf92b76227935295172a2c73c4acb843239f410f83ff1b8d16062c085751cfe2b261108e94955b10041fb4a97827639e2549c90d1cf12a2e0d08e7a921b062c92244d1a76a366c268490b9216243425c8916945f17042df8a3a93db12f425f8bb893b72b7c5ad8323163d26ce58b8b7f06462d524aec95d15ba0cbc598495d86520c9c565495195be0ca41938acc928b20044ae8964900320044a848c991922d924a1d0c3162d246656d832f165d209618a8824920b378c0a18df6849f2414129824f1d39241674c82511edd240e3ee897a91e323c4481899f022a266a481c10f022227fa478c921120a045c48d48ed9f9a3d3a472c8e51eaa102474748e5881a100c74648e399f6327c2528cf291bb0da46d242378c3208da469c4cb1aed231e0c1889c9183185c30d84ca916301541d348ab819a45fa452c61705ee31aa451c61725cd2276025812a9137013c30c861b11351d0e20188970b5e0fce3a5874307e5226e1b89372912f100c934488581aa318a43bc6170c36221443b84ad09662a8243bc8850c2e21dc54b48858c32185c4428a97095e07b45eb48858c32185c30d84ad09662f0243bc4af1559217690e845e90af185c17b8c30907f10641fb4837905e3fe4810821b1ca120be4178223043a385a417cfd30452388a412c30f03460c2240ac91113b604544d94813902620546e782211b952056111822b1d81204e76c8ec91bb5202e41b8a929003250c4a247dd92324d644dd4729864e0ca45644257a23a095c6f7821f1e55095e12b82211bc1140e46387dd0a061ca446387dd0a0638523f8cb03168e0c8c5b947dd918e089c114821d1c411ca61108e108dcf0c6c09345df822e1222283c5bb17450fa61d98558864b150486f42b98c461b9a159c1e51f8108d6257848683cf045c9b240bb8b8a02ea089d0c322a242f2085c3991ade213a05dc39f0855006600c82350a0d006642e8019016e02b405d81bb0bbe04249858317063a204c307808100f601fc3ee88a3101622c444d883f0e52044c08584e1105e0acc15c8c11049e09640f3832507d23b322efc8b11016138447680190b7612dc93740bb817606dc2ef880b021e20923f5c4c31a81177e00c863705e602b40089101004202ec0db81231bce177c1ac822b1e65177e0408f3f00fe3cbc03e8f111c263ce417e888b07da225a05dc0bb0a0f221446e40bb816e02b40e1880110ba02ec0de831b010201ec03f85c704fa0d8c7db93611136202c46987f1118102ee40080b7015a070c0de831b003202ec05c807b00fe16444138e13059617f4303832106b2141c13b930b03ca177c48188150212161c10187eb05ba21723f5c61f0dfe1c2438587bb05ce34743f584bf10ed20064098801003202dc05681bd03862174469880b0636004403e84bf145e49ba400c4e109ba22aa3f8c2cf10011ca61a788570e521ecc3f848578c1e2d0a3f8d0cb0fe1204e4098857146d22162cc8018907320e4668408d8b0e2aca00cc8fb011a02ec01280190761210603d807f0cc6199413f4257844608ac791401980320094008807d0b222104410825702920d549a5484190824c62430c25304a23c5a420c08d0176009447d87ff0761209e1898e408bc71724873425786320c4c12b431182823ce216dc2cf05b5023604688fb0bc60c4417645e3803202dc05d80ad01720fac1888591017202b41638a8a86231644188814910421772188c0b70172164403f807d1c2647242fe83108a07088c11582291fa108d62e28395085502362c891ab011a45e40468e2f00fe01f42c882350bba38c418783530bc617f440688e4846b4614046ce2f046a023405c80b700fe01f42c883452392178c2fe88e506230d544064235811a02e4011859123ae02e405b807f00fa3abc8e442339b9a08cc6e4824f1b9d08ce12882531c290236281808100f601fc03e859123fa38bc471888511e222941888827187e227471a83231c1238cc6e88e571c7637f41198231046a033c1f6808c904f02e403f807d061a27b433593768623140c47888a5110a02e403f802300fa16444728211184a30ec44e8311061a38c443086070cd6) (q (ReplayFast.packedGroup 6 0x39fa160c33316b6371c977873b2436073414687cb014a3a5c5978ccf053a0b022bece8b1d1e10cc5ad8dc71ab20d9c02c800b193e02046588e7f16ca10ec74082c7014a0a7474b8e87165e2dfc92987c30a2f0b8c54b443b993e44d459d43f388662d6c6e38d5900b23a141a98e87165e0b8c5bf925313b10eae0ed8d4904fd0d9e0638b72868f0d647434333866639fc5b280a51d2e15bc74583331cfe083474a8b65014a3a5c14a83bd076e3a3c7448347193e019c59d8e810ac64aec7478c9f07e614340e1434788a611347498e8d00f20d0e1db8e8907823a445ad8dc715163722199c563241908365ad8dc7044608a46128e7e8093012488042079d0639f4102c29918c50566162824d199d054e2198c1e825f114c09783b0826f356415382a105523a1c7408e97032601dc6e5412f9ab200ac1b3836f06e63a24746843111262b6474087431d2d040e8ff80a9959639fa053c0eb1839002e01480a71d16002c21781588017054c74980a71d16376c73c8c9f094a3a440058d59041a3a3c06385168017029c7458ddb1cf2129474881371cfe054c749801b0042002c0c98e8716b614646e380a9043e3a0c87583590d5d02a628c806b818e442a005c1371cfe01ac743800b053a2432005c3471bb639e409b8e7f00163a140358e87014e3a2c2528e91015239ec02d8dcf193e4a7490d820502063a0c1a98343067a3a0417c9289049a0b0a081c21f044204ba005c1531d260ccc21d8e970206115c967800a80d7029c7458ddb1cf2129474881371cfe016c6e780ed05c610ec74b810324164a7486c920700160eac09b8e7f014e3a2c6ed8e7900b603b4103868500d6308a005cddb1cf2373c02d920b24a6481c09b8e7f014e002c745443b826e39fc0538e8b1bb639e402d8dcf0ade0d1c905920724a6002a1a3c1531d2600a403c910f1d190cce1998e83016604dc73f8013187d0cce09b8e7f014e3a2c6ed8e7900b6373c14f82991d2e3a042b78077232a276209bcdd1026e0a6c7418d6f1bb639e41538e8703262f02125c44f2215083600d8021193e032c6ac80c908923a3a081c0290205054e6ed8e79014e129c745410380f23a342288156815302a4743802102a63a0c106801b193e0ccc0818e9702a200a400991eb049504be5988dc68153054c74180a91cfe376c73c82e3025d054e0818e970036008464f829f02a60cce0818e971bb639e40538e8b08ae4d52125c34726264722097c20d1ade009c199843b025e092c7404333814e3a2c00d8021193e10bc2198dc5019108366b781031d2e02a473f8ddb1cf2029c7458029018e0aac1528e871d020b8c21d81598872055c7464103815239fc6ed8e7902b20ccc7418d6f159208346e382e302063a1a199c159018e029c74580a91cfe376c73c8c9f053a3a1c17184a7094a08347498e911ab2145c747415982b202a473f890d1bb639e40548e7f041a3a141718e87014e3a2c220818d1b9e01d402d90fb0e8215bc014835323ea371c1638c75016a3a3c0ab92ef1d1908360538e8b0882376c73c818d1b9e01d402d90fb0e8249fc37480a91cfe15bc005c00b041905660538e8b1bb639e400d8021193e032c6ac80c91d1e11249aa4137804e084a097c0a71d16376c73c8075031a03b46e784a51d22129c749805b24fe04bc94e91c3066604dc0ac443b814e3a2c6ed8e7900ea06340768dcf094a3a442538e9300b649fc097929d2386313459a813782da0d2421d40a98052009c64f91d7018e055c74684d31745029e6ed8e79014e02a473f8e8505c63a1c5ad8dc7193e040c5658e8306a60d12081c29d043e3a0a054cb5b1b8e02a4013857910f61b3474a40a980520ec42238e8f1ab2376c73c805b085e114c74981951b9e113474680790e5a1a74053813509463a441da83c31d124b0c6e340a79bb639e402d8dcf014e10bc229844d088e3a4c7468e8f032a01e46ac90fb0e9e128c74883b5112e3a22053cddb015244643518b5b1b8e029c73f81031d0604dc7b383c11b3504de6b792c30456160a081c027193e15f414d8682814f2d6c6e380a922321a8c10f81031d06029c2be41039bb6088c74a83c1076e3d9c6d240a98b023a1c09b80a90afa3a0c5ad8dc7020630be10f8e7e82070a9c08141378b023a1c6ed8e7901da006c010813716b6371c7b383c11d2a360c36645819bb639e4076801b032604dc5ad8dc71ece0eec1e08e8f1d2a16042be86cd84563a0a2becddb1cf2016c6e780ed005215f414f829b053a0a6474b8e7f1d0e3a040c98077185e482c6ac8e8f07760ef474a856713b21ba41df86cd1b8e3d9c64a457d8036008464f81528207008400d8c9f0192376c73c802718b2315c0ca818d1d2639ec65381030afa0842341c6831b6e3a5a617d253185e27626cdc22b1d2930fe10f8c3e8b07366c74a457d8afa160c305424b85f2092a6edcc9f2489373e141802723ae373a6e8c02723ad373e00d80211cfe0a4c1438e871d06360c73f82951d2e114474684571d260a3474082931d0e0a0c013824b060a134c73d4dc980b212ac21a8d59193e482c35092c3248a3d9a1f9c43708b63a344728dc90b5e0dac1f94683886e110421e8e8f1d163a3404086829b9b15dc8964dcb886e0a5c9054b2f965e3a1a6e4cd5908b63a34472843108b9307614f9260806f00dc73f8c1d121b) (ReplayFast.packedGroup 6 0xc4c18447e783d61f9a72ad0a124264082720c583122a045c49e4e3b886e459a430c861001538d625290169c670cfc8364e318586413a5d8cbb1180938be24f84a31f3d2fbe04c85c91b5d2e1e5c38a530b7a2fba716c1ed0fea16549c84e2b88ee048a2a5c5950a9537a67ec86051a712cbe0a88de8869b2cbc1a64e2587ae10b2710c4b91f1938762ce8e2c9c2b2f1c2dd8b949c233fd48288219203937a68ad834c968f14bc5c7483989e220e2551cde9028a3c0a481c5bb15211f763ee890313c6043c5514aa196ba16ec59e4a8f8b72308a541cb3d0b7e2d424e6cf89151d0fa61de83e8937305545419274927f29e44e68117168d245e48b89b90222043c550491792f2245c08b893e9ae335c453c457d8afa265a704c4e709de279a6fbc0cf07f5272e5a289cb022e29da6f1cc010b722fd26edcb130b722c824d9c9890b72264a04bc09702450a3e149828f200925764ae89b29ba30cbc9384dcf865e4582595c6290c622caa12dc5bd04b5372e2708810903f166440f4c73833e31ca6e4c31b1fb5024629e80909407130c501417789da05da000c18f0001371e10f91089b8b09948b14db788a60802202c07b0809317e0668c5e9b4b11448f54cf980ca4732012c02519f1366e33c929a8f43060c3d04d8381be4dc26b7c061217533b63098cec9ab30c5c76a4d5586324032601c5b918052ba62dc8ae8973b18545ce480f8c52203a6a1c6151aa934862e0922a84bb170412e4cf980223f3a1bac36f06e93386189934a996b036c65a4cbd81b64772653c05122c90a961528cd6993f131433c8526992b0a9c10a4c7589ce0dfc25c8d428a23144426ac4d508b60f9c2124c63864630ba62cc00d0d03172477e45338a5614cc3404c578a7a168a62ac62f1c39313610891450a76156a34dc4f70d3530ee09a8c3a95c32b847df4c4987ca30cc1f14c3f8b3e20820b5c19f02d530ee19782d122a9082625d8208985f0b443d3410181ea040424b4c2589d64d9a611c60f24b9307e1be8882983b172467c48758c3221d23abc4b70ead2fee2768111244e08d22a4c7810ea6152432b91a497834114773825120ad2ec65fd85cf17fd24e60f481eb1561093e49c824f1d352e8e07381c296e713bc8894b65826a0baa391c1350e452d6e0ed8215054e0c2259ac1351f1d2cc63098d20965f457c1734adf8c4a1c96307872495b307b43d54acb85a21e9222fc43308bd2a5e01e838125da02223d5c6150f5619643c28709152d2b262e081f10f021c0454bd37b0a912a4e08a8a3c8d23017c3484a8b895a09aa2f5c52b0c5a17aa3c1c2cf0f0529ae2bb927a93b30e5459945938b26188491749539cba101c72d4945915a3e9249cc083049e3db412c8f7e921b02cc62a4815902a24340888117127124364b9810f1535028606d80a091bb19f4765487b87ee4c9c1ee46bf81e21afa400c051009a06223e5c5590a7236ba3e1c0f702c91e8606d874380960272391c10f02962ec437146f389f62fa2374c4b919c11a4646e84410d2107ee013801303f51b363c087011d421522342c37f23bd1a0e2768d208cef41cc82182fd1f95175e01480170245160e2c18111022a26da2c1c9df021e2a7a2c0c081089e43722bec9f3021e2b0228bc6630cd60d9221dc46b08590fce7ca8f410282392a1f5cbdd09ea2ff21b3c1991fd10d1e81583471e02051c6fd4347828a050c6f343439cde39cc3388e5886670b3482f42e98b8e157a160c5fb1a5d0aae890830902a219da150c32f05a204d425b82e8851b08c417f426b86fe13ac2424261859a461c3d890ca847b06ac284420d8b920032103c5c914d5060621a81970e59056615590f4826f106c9cd412f81ee0602081c801128a0ca419789528153037413090d08017002c61d8b5b1b8e30bc00580b3040d00de28c824a801705640548b5b1b8e0564106828305423a0401b8e8f00ee08ac74a81031d1608f400541038af20d0c0978e9280173a245ad8dc702b208341128e7d006e3a3c1b491ff16b6371c02c800b193e158c3d0813b240e04dc73c4037841a0aa474b815916b6371c1128e7d04563a5474283bd07a60f247458e911d1200dc081423d96b6371c1128e7d03a6369a106c159040f2d6c6e3822515bd0566741820d1d2a09ac0ac8e7f0af248320acc2c11d1e3a0c1358067193e0d1c0ac843708623a5c746829f010203220acc3471d0a3a0c1358067193e056474b829f014a03240a483531c2505667418333040e3a0414682c11d1e35645ad8dc700b20d9c03b920b24a627641a3826b00ce002c64f81591d1a0204064829d0a2e3a1a0acce830666081c740828d05823a3c6ac8b5b1b8e01641b380772416494c4ec927f0de643ec39181cd02b216bc14e85d7047a0cbc74343679d0a3a0c6248b2e868f081c74081cd051a2d6c6e382c11d1e3564741826b00b2031c2178453089a11547498e8d1d2e2a2c0acc07724fe1bcc0ac420796b6371c10d820685833a0c1068e95077a09ae5b2858105822d6c6e38c9f18b2315c10d82c304d639f2160c3671d160ccc64f8e8f0afa3a341608e8100fe2cec6588e7f0876018c73c8b5b1b8e0fac3e58293068d0fae0c9834685833a2c1998b5b1b8e3a3c2be8e8d05820fac73f828d07e62a4c3e543eb86ce327c032829b07d50b062be8e8d1d163a3c1608581997a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37aa65dc00f1ab1236600788d89963003c69a4a6f801e29ba237c00f08dd11b6007846c98eb003c9894c25801e4d2a59dc00f1a5520ee007883a91eb003c47a4953801e2cea47fc00f21d523de0078dac914f003c65d489d801e33ba064c00f019121be00790d2805b003c0164807801e43023fed251243d1fe660e80908fd3003c04c8855220e47940c447e5869608bc15788428fbf1724981468589d60dfc63a85e50ff2477a135cc2524ad03060f6852b059a4d3c95e40bd863a0264883818907ce4eb2057c5c9013209fa033c68525be09aa032c19902f606ea031c00f00f6227401690c100c30e3424a4057860a469a020c0e724b100760758cb08037254c6e9400f80ae0074057806500c6018400787e50ffe1fa400d8041094a3dac6fa81ed04521ff42d08f7c808302bc00780570ffe1fa447f801d00ca01847148e611fae08a42d0903480370074057806700ca01847ea8e2703da08a43fe85a12051003e02080570036003c45380570fbe23fc24e80af10de030405e83c90a16327a3efc00f0082006c09488ff00ae007447b81b70fbe201a437c8ff008202bc02b867b0c9618cc6938ccd10dd349e05788ff008219ec32585fb00ae006c00788a7092d333647f801d00ca018400d800f08f604a447b850291ff23fc057401d808202bc33d801c95c30da41c048f78082018c0308361068d231616681091f6522ce840901d0ade426a43fd0011cde086c81948738432309a00ec00f003a21cc0fb40af815e015a403c06500c2201c43f8de10432379243fc21b044a3c8a439c041063246a4007801d194a393a057c0af10fd205e30c85c71d51201e03280611e26377c10f8f16817f3c8c6f2821b1e2d02be17980bf015e0194031806110e6201c40b81351eee37ec10f821b04463e147b88f9b058a09b41e983cd08763a7c7ca8f91081a22ca40bc06500c6018440b81351eee088c6fd48178956430c3d887530986010405f80af00ca018c03081351eee37ec7cd821f04360f4c1e68f851ee206dc7ca8f91058a09b421d8e9f081a205a439c8070082003c0318061068e006c453486f90e621bc020806500c6006c00781351ef22314453c1b70245205e4538ec1102d237e6668f34918737d410c8df2913f051c0a28efe849f086c7ba4233846636340a2824e910f4c1426285fb092d0106176804090cb171c9b04863859a166a42fce851f4521162598ae08d2f0c7404c85c905010b6e257869709da3c0a020c80711be227c05e806700c6018400d800f05b611ec09483471f9248dc28c804110be04547808f3d094e3d12020c06300c2003c00d847b02520d1c28c84ab00ca218c42281151a4e3c94275804090c7018c030800f003611ec09483470956019431281351bf63ddc10f929685b7237c47b889f118602fc05e80af00ca018c0e184c305b60d1425b91971f2d0b6e05e80af0376018c03081c309860d1c0bd81850212227c42288870c3e0b6c4318bbd059612dc43248c380c6018400d800f0252230c1a384ab19ea21ba299c5331fe1361e319864e91ff132402b48df817e3cbc2cf889f017a0d14032887f11fe237c1948d869e5f1e6c02b4f119fe23f4c299c56f1ff514c629885329e0712bc2424ed9844a38a276ace851f4122f602988bc98ff188c7df8c7f069e089498b42d185a20b3c5334ed18b8a0e7c8de4ecd872a4e9a764c5a10732131c85a864a9633168458c85a10c9617e42ae4d2f8bf6131c6974ec189da044411a40f98c3603e42488ca6980f301c1754eb58a76074c2ad4eafa7024e12750c4fd24913a7603e9266955f13cc5574e9b9d363b8406b8ed09d37033c068904e8e5f103401e836902a61cbc1c14e9980e601e475a4bc9889e2f2274bc4af179d3a5653082b71715175621b828b0ba93a4e18a83089d230adc52f408b8862101c22e921d01153a3e03b807300f23b32740ce8113bd3a36261849c9d17430424d4e8986d23a0a743c4a50946416a742ce85094e128c8514e85a14a12948534e8380be11049044945893e3e4a37dc0d70df522b645689451d4610347d4443b8b9210ea740c4df09de2e5273fc9f10b76275273ec07700f2411a73dd04d094a3e1273cc433086e10c48544e73886e118a732c04703f939760cf85268bd718540f68a4f0bd5396e62283dc9cb301340fe4e09a18a37365f284ad179932fe5ea8c0989ee2fd23e6c493024d0c461888e468b5716ac5f043f99c1227542748b9e852b11441fc418b80fe48b2020cf451e8201040c583c51e8e01a4110821d23cd064603a8c088317379c0c583c104463d1a0c5c7cd1e66379c06a84351e86143c22e874d0e921a840c580e71bce0354033805d04463d1c1db8dcd1e763d248a78295197e0d1c3968f3f033601dc2268b3b1e5d062e0c5819503223c046d08f108f9b087c6f340419e823cf40208de70f9a087c79947cd81aa10d48d9805d0e92129c78092a9004203f4788807503221cb4141829507e23d2422884d31e7d010679e8f41086a396439d92070e621d340208f430a1e117406886870015010603483cf07b23cec7a3836900821f348f34e599cb23cec0a9849f0ad23d0c1ec8f469cb30f3c24f8f429b9b39647998dcd078a379a72cc57508aa43da6e6cdcd043e3c926e6c2a9045608947a38dcd1e31152e29581ed0a952abe27d8aae9caf) (ReplayFast.packedGroup 6 0x14dc1f2861909861fac8bb82c11e464c021f2c2350c6e36543ed85df15762a7c3ed890319d908d62c48591046a0acc0fb8fcd09860e4c6bd8cdb07c9220e27189d28b130acc11a84c303ee18dc2c885891566042c3f5839919aa175c62283da8b130acc3118591046a130c0fb8f2311063e442c491f9012e2a72441c4c30c361fac29b917705824c022cbd127084916265dc93868827165c4c742359a6e104c3ed8e810b1208d44ef8261122908d620987db0b1208d44bb8e150b06128211ac5891c8208d22c4caff138a3b744a7441388263e4416686570b324222209cf910b322efc4f58117046b452c383875904690c965898bbf04c22622159c1f70c1e1624192888308260acc55d89030d2629b485990c2856707dc2c4832511060acc209c3990b221f6c2e2913b15f610b2159c589064a220c1cc82b31f3e164420988d705671624192888322e219141cc859110d607941598b9c910716241928fd511062aac2c48abb120629b4312932f153d220e2c483251faa220a4d6cb0b09722bfa441d0c51f4a1624192860f0c46220c98e863d03ca1ec470e85b70ef9220e57f89c515e62c8408b85bb16611626806862309ba162455589e706662602192c6371b2a416c8158543264a3e4216dc9f1103a264a159c3990826411a0fbc32505660e542c893a70a7627642e282db03ee0c947ea82b39f9a0aca2efc5df135a13ac4d545df89da13bc54444138c1e2cca159c32511060b6c322845b0c1e0acc5028a91136e3dac20942b3873216442ef83990c1e164426187eb1ec2042415945df8c1e177c599c659264a0b3438484ab16660b62441c2db0c8a183c3e38883183e33b454f4c1f8c8a183c32c8709264a307c25789de983f452c9d18a4091071d645368aff138a045c11a43258c6e410c16d8a9d08b611ac19285892056403426e8aab268a1374524458989ba2c2a192ca170c1e177c1928ac3155642cc76743258c1e19643848589059a0c9499e45df8c1e2c2c59490471d9d16267ec904485b741e42c485910b8e042c23586231f9a3d2c2ef8a9f136e196c60f82da8bbf177c4ef89f5226e165c1be888313dd177e30793870f8e196479f87590e12220c70e837d03ca177c99e8afe9e97195c7cf8e151e96220c1be9136a1132efc0f389eaa0f3162423586372087365450b91f91f2216645d389eb208613bc5dc5043974e411481ac4ef13d53e462cc8b129da312dc49e4bb9896e0b343078993131214b486f49cf896e253a2c4d0430b8e164450b8589073245c42b0865b03ca3b0431e87b10e02273c9128ed0939f285c7cf8ec1177116268218fd5208616447a791f30b12273c8628597156e3e4481a505b8b323f62823c4b3161541169928b12a08716648155035a64a2c6a815cbd5156227ac5898723131140362598fe989c6279a7edc4b317c13f662598bd49fab1f6c7d244e99faa277c2748bba9fab139427689e69e772aac25c8a9e91af165c58d47f1968a1fc419388d68b133e2429b85c723ae0fa42c44097872617243888d7b08ea11dc04b8dae9e370b345684ca79f1e05147234bb987f24e1a2a1c5430b724c745904b91a2962c2a57dd2bb1e35276e1c9842c87370e6c028849c82c30c5401480131a4e309411f8161019125464a889da949b2e445dc8b9883ef329c0fb49ed960e12e457d49c393da3cea4dfca3b09ce293247ac8f509d213bc57548f5937e139c4e1408f863a057c65d8189061e023c291835b0d5e23d21c8c39f07213f46276811726a13f3e83d896c9f9b138c27089d49f97191453b8b3d09ce4c927e4cabb140a29dc1468ac293a713844e94a7d801a2f845bc8b0b14922d2c089c231022529ee53e84e714f53efe18e88749f530e3c9d349cb93960b7a7d2c65b1a6f165c5e18d3713dd3e8e2cb8bc29d03137c7404fa192062aea79fc5971e7d3e7e2cb8f9197f216ec5d54f85873e4e9a599c1e51ec10e462c885c51da22ccc08f83909eff19f48724f7592ee13ac7ba4f7d932616ec7bac9d912d93db64c985bd12513dae54883ed15753d9e07d8a0e9ec315743028494939b171c4e64f5597f216f452b4f4f8166031c2394f4b980216ec5da4f4981d211ca653c013074a3d241c8c5910722186400c85590c0a17fc2fc8ca69e9300642c885610ab60e946814f3fa6de12dc4b94f3b92fa12e44b84f39871229ba797c4e7270d2ee62758bb896ff481c5bf4f2387360f94022849c9e371a1c1ef4f0784f2396413e4f03a656125a434c4eb10d1329e653849a9dbf12bc25b89329dbb13b4434468382221a0a683c39b1a0d3b062598f069373138c4dc4e9f896e12bc4b84d3789da34da4b3c15112cd2e4627384e517213a769788f969d1704d48aa413189ea04c22c9c2cd0b25136e30d90e482eb05d426d4723896a1c8a742c0b5018a06ea6ebce851bae101c2018edc9baf41dc2068ede8037006c6eb8403081a3752742cee12112102483c4e619f0a3dc41128dfa9c9f3d2c0c44dada67a07946d64deb86463c6c6174dd389ba44e26d6d2e90d2d02be18e80ae81f3026c213400f801e03e26c6c00f1d15062e007818a9ab3003c74e4ca7801e329a670c00f19c1273600789cc8b03003c2c04d35801e48ea053c00f014d056600781589453003c5144d03801e340a695c00f24a9349e007937499df003c8574ccd801e)) (q (ReplayFast.packedGroup 6 0x42c31d87bb0e561ebc38587b10e2a1c043c087b30956183c49e831d059a4cf43718dad03ca04249858497093a0df470389890b8e0e94998832512aa16ec83d4325900e1824199824104064bd474942dba166189431d87b10e021e0425586e30212127429a83991fb10ae64b18261896e044e0898b2102260ae44b08abb0216189431c87af0e161ec438082610652265215cc2b90226042c31286390f621c0416d8aba8573042c31286390f621c040898abb05724e8c52c42b982262aec08586250c721ec4380811307ea2f1c08586250c721ec438083250216189431c87b10e020ae43dd872b1b5a1ecc089860f23f208d483d8ba48573044c5c2423583da4cf2089c113129e08d40898ae30216285431f93490f7508d608582b9046a044c536863f0f761cac3dc86d1138a0d3c087858d044a053a11ac2b90226042c11a8a6d0c7e1ee43688aff022a31fc0a74235846a044c20985bb0979104e11a8113082612f64a38af28827042c31f87b30c1e41ea11ac10b022629b411a8b128573044c57142358a5a16e40f68b1082270ae411a81130216189431c87b10e02183c48a93a512da104c4bb914b1279104e49e84130dc6079408491ae8573042c11a81bf0c6e0bd431286390f621c0425e85830dc62a7c5fd89b6846b08d408589630c4a18e43d7870b0f621c044cc8329127a0986312933d0d2a08649de423584c208d408586250c721ebc3ae87b10e020ae44078ac285730fd459d4261846a0982135c697008202ba11ac81b046a18dc17a81130216189431c87af219a1ec4380826b05720b0c50282b70986414215cd17105710c9699e86e303ca0424192481b846a044c08586250c721eec395881b15564a14502894712062cc4548481b8216189431c87b10e024cf437181e5021246bc192800d14fa2cac7e54325873244c211ac113064a08d22a0c1db04f10c9608586250c721ec43808a8504d71b8c08487ea846b044c08586250c721ec43808a85274628ac11a884d0dc64cf41cf810903ca44c211aca8516f2044c08586250c721ec438093250dc64cf4273810903ca46bc5b54113846a044c08589890c4a18e43d8870113d6207455842358226042c31286390f621e042dc8e43103608d40f68907261a24ca11ac81b0216044c31286390f621e0472181ed0b722a7c11a89b68227044c1358324822709ac4c4811304d618dc17a854084d7042c31286390f621e0472185b903d64e7440d86390f621e4c502826b153d206e31b82f5022616e49ce84bd12790f9613f92fb0501044e0df81130216189431c87b10f2626cc56f898918564e7448d939d103624d427389308227287c08586250c721ebc38587b10f020f9400681131c8630ac631933887cb042c31286390f761cac3d7870b0f621c041f28ab1026a0b3499e834f04320baa1f2c10b0c721ec43c985b9273a206c1f2426b84d6206c5484a1f8216189431c87b10f021c045dc8a7b16f92436090811f1a05044e08586250c721eec39587b10e2a00344868113250a287a617c21f2095307e42a8cb1040d2ee65dc8a27274629fa5dcce4313f707b40f589fa94f7042c31286390f621e4c2dc881b0e4a212453d45839c82160c4bb4b3b99ea2f3a15cc2b925ca2b0a426c5bb16d5044e0898323109a2912486c925215a255a40dc5b91035229e48688a6966716ec579481b903614b49bf81e506fa196a598c4e715bd09861308b7096570c8c4264333900e09047874107a552491407f810682c3264c19989f0804300840b04afd8c2a4e92342c4b90d092bee06b8e7295d3188c5954abf8966374a544c539167512462488f6680af068c02b49d381d231ca29cc5391f51259e03a8e98895311d425448ef91de483a0b3c65f0cba0a040b3827e91df004c91e865f0caa010c0228e4e8a23137428846e989ca1ba246bc28b1c7504ce068813285370a6c62647cb8b8a1f2a199c62506651afe0a386be90d318549a7475789d62ba2341d31f1a4d196e05788ef220d14d629a8e068bbf1894996459782823ec22c4c32f185d150e3118724864b0c945584541962612f626181010ead02f61be80bc846b183c34141f78cc6199413c410b821608d40fb8b0b129e376c25f862309ba4e1a0fbc235021607dc76084bd231a47e454e85431e520c7404c8bd50212259c0c444bd8c4a042c7608235270e364c98e8abf0a8213745ea4235821607dc11a8391097a2c2c5908fab15e512f60fb82350732042c76083910b2212f455d8aab1522240c24144bd9e524c7408481e5093618142ae43e59556120c548410b846a07dc2c88a030c46042c25e83e515e6273c270938687cb042c1f282350986040431b82f30ead042e31b81f7046a280c26185910732042c427810105e616dc2e3847507fa16245908af3139e45f22c4c60f0eae24f47e78afd125109861308a848827253c98e893c8573490c55d42358c6e0ae411a8f9107ca09846ca42c984da0b2215cc62308261f6c313863d0f621ebc380870b05722bfc4bb8a9f267a04d4166821d05d50ae631382b90b12253c4348af28b13164498e826103ca3dd47be938685732aec48182b91521104e7d188d70826098432d44bd898616dc8fc846b0726165c1ed410182024aa21f2c59913110ace57f84bd129d08d62cc8bbe83ef08d432d8235056607dc31b85911b2a) (q (ReplayFast.packedGroup 6 0x266a4d0ca3313ae06dc92089a0935f275c61149a5951a4e8c57640859376021454a499ba73a308c4cd84ef13f924462e08a0d0b7e08d44fe490d802a084a483c1e91fc1022e068808a918b1814486849a90d7157c1e8855a8a533c8479b82251bdd120e30c855b0bfe19b20b0c52902c2025c42081b715e6120c585486589ce308a420cb331641023e63a8a6f005a124c047462187920f3429345298216241c2948621095618944628d408c4321ac0b08529120e189408586390f5e1c2c31085c71a2626bc432884107320ba6174890d2261188631286390f663a64322860f1492466451b4529887e14a448885c702c2025c48382cd021606dc70e862109722f845548bdc8a532444483810b0c4a18e43d885c7059a183c4d2837d05d214a43d249a58216189431c87b10ea626948e9810b0c4a18e43db878f178e1b4470e8bc2935f17fc03782e9201e0c841e893bd042e492c8e78712934b474c5e74911920e042c4358911218a3a62488c86b0c8a189408586e994821ba4524490790d642cc548862510d62aec4818f2f155521ae0b084bd836e025a159c1171bba4b5431c416182c2042c74084bd15fe29b44e281170c460acc31c87b10e021d4c74844bd82c23a0408584bd0c43385456f44bd8c4a042c25e863b0f621c0473f914b1f4116360858c23158512f60b08e8102162b7a24cca41229626920b0c161021616341cc849910d612cc31044998c4a0e640b084ab0b1a042c31d87b10e0212f424c86250c761ec438093a30c8a244439244bd8c4a042c4d784bd157512661748605093105862c6810b02c223d44838b2082c3189457581611ce60fe41bd4aeb935e2aec481837a90d7167443546218c1e2bac3108b090c7616ec7384e998c4a45a49d146218c421894583458d82160e6442786231f9a1814174858c9c9b3fd4726822520a13a46371848715fd39ce59985bb059a275482f896c97732a7c5558bb914d939c63d9907a9cd307a46d44e419d02308a71dca05134a285440e89289c3742345904a0d8b7e170450648838c3e220c4eb87249c0f12d49cf4de19db63fb26edc8372252463a6e9c46d085936b603f807b015a02e49d74d938b8a4a4a6c6c687034e09f26c3d1bf1c4e086471e48259d222e220d1d3890346239a0b2c82502c934de09a8afe8593013416449ed93da0dea69acbab041634d24f6c9ed0e492eae5d585bf17d534d667a8b128eaf12b43ab4d278b7e2e52681c7510e160baa67ac5bf15e52c76318862d1639306649485c312d9151e26e854697532ffc2dc8bf28fc31f846244b9f8c2230625a6cbd50b7e2e7a517c8611e29091651782448bcb179463f45718a5615c215cc2b9084928ae27189c493db188431289ec928313744a04919945617045be4729969a1ca448c42459752170c52a41a38186091418481a32241135e31384d69173381c45c898c99db031c9844ce98d5e080266acbcf25722f1a40dcadf10352dee66a8bf2969b2d345bd8323161d33562df8bb2994f329c8374cb192da16fc4c44c7f8c224452639c54f1b0a0dfc5d54c639762427a626cf4f07b92fee28090970de713cc379431186223e3a51fc65d00de4cd451f4bb98c4a1ba2476cf9520da0b8c80d45979eba165c73848e591ca23b47a64ba59bbe08646f04b8f9f5e05047ad42a196a22fd44c482a116252dae33d8d86967740740a28f7696632cc42b38569210d2cc680b856520452cae849907f081a3b92588cb112376386c10f8fe49623402c76c8fd695f3400483382251cdd237e57c821f11bd2be679381411ef129f67e98ec304a6401253dd0711f320b8c80f4a3f885a073a50fc0b3018606f24e7cf97212e129c84049c7a5b606f24d5c0330062002a4d1d0b7209216bc858499d894e421a4a3c4f3128d25862e491e092ab04d4586494789f62f9a499c0c7246524c60d58ce9047910fe26f843e81bf46bc05d839f0b8a39a46d7804d1b1a4df404d80b501be055c89d441389c6104a488c4e109c62672487c6971086215410381d500fe01541b88d3519764be2485cb0309da271a483cb3306f5213626e93b090374d7457c47c39346045c51f40bd9f1a474c08480bc86830d042d382fe8da314bc2e78b8e8d2b139c392458d8c8a1c922a3c4e313c914d62de8a04897b240c39243a5874a1ec2209c4e113550e9630789b7274a2a42192c4e3136d0b6e2778ade85734aec1ee4113862a044a130c52d0a8d044e1698241224220943e14097812e09844c940978226273c04b86270225025e0898261012e1894085863b0f621c042558d4102121b8c49e40978226025c13082db0216189431d87b10e0212ac15c83250b7a2b7c6bd81090dc6138c48342db84c2025c089810b05b6280c192c10b0c4a18ec3d9860f13ae0c9483d896a864b189431d87b30c1e0e9483d89308573246c1d28924812f0ae4089810b04c20c9404b8edf0c4a18ec3d88701059a36a437181e5074a20642e38413229625da209ce1d155224421d2c625059a104a04bc6250956042c307863b0f620e9448393a5012e24c21d2c625021618ec3d8878109560b347d98109093a0df470387eb0956243c57e809712d50c96130863705721894089810b0c761ec438082db121625dc8a583a48573044c15c8261064a189a209c63b0f62183c29687a4874b12e449a43258c4a) (ReplayFast.packedGroup 6 0x46fc112821f23812a0e3578b2d254a1782537c147217e299e0a28efa94bb0adc4944a5b94820adc5b84a2ba002419c10c903292c70adc4b1424f945612947b7824f1bf129362538e6e90bf38bc42f4a499e6238dc0a08f8292b3031c4ac4a4794b62a8c0a381431bf926be4d78188947749dc5d1459784ae165c51d8143028e37e41108df49477237c71482211c7d165e2cb8143028e3812519c1db241a09da515cd871fc5288622184412105284e4a38d88941b19940c481992589280622585e093fb46bc0b049e58bb214043798c6293af0adc52849d1836e38224e1c53b1376213a4dfcf89005a07d4544453b8b8e14ec0f9855e9377181493e8806935f06645d142e9873e0ba24d3d16f13e526963098615153d1dd694687751a952686663915d1c0d24ae15b8a04923707ac8ec48618016218412c8f2c910707ac0f6891a901f175c2544805824222f424d47ef80c229bc1d0812109391e967878494872f18441cb475da56e2aea374c241267d1a6e79c8d2a8a2b1c447158d7a896704fc04b4095812a4a4220ac095251d0e960af9120827f042c09f43978f464e3c63f42d7a60e45ca09fc171074a0e5c50183a5072e0e4c0b881b3035a0e941cb82d709661ee43bd87b10f261724883885508560f9c2228cef10861a5c1178cf91b4a07946648abb082a3f6c926880f1aa204fa16bc171074a02441cb83a5072605c40db84b30f5e1d7486687b1072e1fbc24e84ab142e1e0430886e90a2a14b472187a505ae1a6a3f7c171021206dc25987af219a1ec4374c7010f02145472192fd1106201234dcaaf0d35145655d8ac9148e28845098dd10a290e5e0b883a506361ba404c839706b60d648e288430d2e178c66081d5100232921cbc17106360e943f781b3035a1ba42e480990c6e14f417989a106c60af41d58cef227e266c6e9846d072e081c880844d042e24ac2f185a31af926863f7853d10861a5c900891103aa00b41cb8bee89674a1c31f863b0c4a12ca4cdd2d1014e4ad41034845879a0f4c42a46e9908a14f454e8a171772467437440e581ca45b249ac5f7255924ae4e885f700de11342c74845836e05c21d2c01f03ca211400f81e5074a47ec86d852d1575244601592b0901f1e043808e43164a4cf455d45f383f2007a259c4b3161d05c604b810b02e1177e23583932446213c7468add2312109a0b8c17115862ca40f68da88a2b467452e44e996421f0c2ef4173863219f42f9884e82e324ac48881730b9205c4274861b11ba219454744e9a50e24ac3d885b90c221454274877c8a2b05c448881730b92145446e4171901e187c49590c706fa244494381730b721ec438a870118464c340b88865063219f42f98495093612ac0848a2b1e520c920b8cb45153e2bfc932817124e9203e49585b9101e26da495cabb250e1ec438082351641244648892870f621c0471d49118c3e24ac6158aba91074a1c3d8871512563f24536486589ba3fa228ac63705e6049c2c18c8a897f12fc28a41738b3205cc3f481e5108b36a43f481e519ea3d920b9c1731521207e1a4809682e7042c0b9481d859e3c6a0b9c81d09de16fc3f481e502e5207608589b70fd207949cb481b821e26223fec37f09111fa600f80968f572a944be89e5103a2c12366c3a515611a6e536914112791a5608a87fc8d0b0c743f4406188ea01822c9cd2f1d91153e314869a82eb138c0ba40638096018a060c6150181104e47885c110310dee40d837a874b16fc548413f9612164c5ed401f821604fc00f83a5273a16fc5da413f803e05845fa401f803e0e9409f8845082621943d54413874a007c09f8695103e2d2a09fc161174e04fc273801f0d2a4a1c3d781610826308a09fc69502c22f5200fc695250e1ec43c083a5003e0c640b091f90d0a2444441861f027e4a1c3d8878117c2139c0f6854f0d9a0df4084849b128e182461a4911974e4a1c3dc877b17aa262465f84e7097e144a342c16123f21a541d289110c3e04fc342491182c24a1c3dc877b138629345ea8cbf0a25220e0f68e4317591a560db8694908b16fc3d54695874a05848fc939d0d29203e30f813f13e11a565d390350d291eae40f8b3c8d2b187c8fc8724874b0e9456141a5834a1422342cbe1175a1a145e343a582c218dc6ca83a515222aac27384f710890e960db83a48bcb29b41978a76874b2aec1d29286882743345a68a831ba22c4a122c4b7133105ce2f28724803f0584122801f0b322fd200fc2db0b32104c0b98fd91a3a266c00f87b109ce1c044d241738b862a345768b99096605ca209c9d7036e18dc6ca860f1f2227ac5d38b7327450b6e2cc8a50848b058416d84130d2a09143f387ab233a2b0a3d5c9bf0f56282234ac16105b6104c441892b1522187c20992870f621c04488892b0f5e1d7434a8a672166203c49a488382c20b6c20992870f621c044888883207a27f2441c16105b6104c94387b10e02244430f86951d5e3d94500441391064a1c3d88701082626945194413a50e1ec4380861f0826170c34a8eaf154a4cf4582499b9d5e2a9498e8b048827291427389ae85b7104c31b899b05e606dc3f38161048a0b6c0508ebb233a021216dc9a714320b6c51d499b88260584441cab5162e39a452a4413836e266c94387b102c2220c49584132171266e0db92870f621c040b089a11222)))) (q (q (ReplayFast.packedGroup 6 0xf641e2901d1a32405a06ec6cf029d036e21b84352046333480f40b180ae4402056c40d152d024e2068b6904e9022e1e1901680af0c1405880ad016a015c05988ff200e03847118093011622aa065c431203102c602b80e920361004203840d20324a0480a409381c2388c049901d1676051c79280b10271024e02b80b50401015e02b84f3203d022e126825904a23f4c66b900480af03a480d901f00ae405c06d8ec301c2039c71190070062024c80c82650562022a049c0e11c46039c803809301d2406c21a80cb01ba11743a58a3924521e7c126825103e50376074901b016a100420680072029036609e8f768127408c1c7807300be03a480d843501960a2c57d87490e5a06440ca81e080af407c148805720320dcc1728ec301b20374803828b050a408c802829501260a9451c42e5a03e03a480d8435066e1ac43a782e5071d0cde80f8291066e0384711433780ae40641c783730516408c14a840105621e7a02bc0e9203610d419b874b2452015c1c7c0e7200d015e074901b05120a14809900501b63b0c02b9015076e371c1bcc3b91c45015e13a84d302da015c7dd433781d2406c065845d080e3b0c06e8b43200d0a46148830581b63b0a172c0e91686406a148c0e92036407c21a80cb00e60a447bb805b032a1cb43a4845d05af100420383f720310a46074901b203e10d406580b5016602b407083f11c46401c02c8291032206847dd429181d2406c065874908ba371c20683b720290996711803100b2401c03980e9203610d406580b3080e022c22e824d04a21d2451c9005032206048678fbb060a404a0fac8ab007609341288fd303e70a9480241e19f7606847bb41cd9d6a16920b3cc99192e19b209bc67b0b423052075c1a921d9028e7908def04363caa00ec5ff0b8e00741ca8558803b19540ab84010b8e093400e924f014607cc12f855504ca334c9908c9b085a31ec1f3912708b60f5c03692050e3e1b2438986cb10da110401e856d1bed028e30185ff0bee18041ca855e803b17fc871865f02ae171c00e827f014616b409b8fb6803b197c2ff85f702ae171c2aa842b02ce073413e8c9b085a43bc893844501d60f5c43687210192007436486f9053a1bc42c786c30ade0bf434441cd82ae07348cd83d721e21b2439c84d310cd07360498157195a171c2aa842b0bfe438c126842503c20a448809127240a0f9c36486f90e261cf403691db0de221b421981cd08a2056436182fd031e2bda0f0c5550b8e10941f38157195a07848ea82490e3e1b2437c87130d8601b48ed82fd031e07d20f0c5550b8e109489383e70126055c65685ff21c6100488085cd0bee17fc2c79205247a330c32a86c90e2601b437881e10ade4862148c337049221b20faccfd0521078646b873c82cf17fc871815702ce32b4200819d00de466c0cf819d00de0f9c3d4910300da1b2438988670e7a476c3e841678186155432f85c704fa10b41eb90f9042d055e04c831d0b8e18640ab8167005600a400b838f183e441c292852106f2195436d8e4e82cf055c04c831d0b8e18640b384670a4a47145f141678132171c214815703c2031c0d7816712b20d1448741e18b8e32ca0abc1670d5e0b940ab816705ca171c01480170a720e3c1bc89b10386211406186db0d09059e04c831d089a07840b381f50aaa441c42a8445036606b467780c9108608fc16b81890d7a00a41bc84828d7b059c0f0855517dd120e42286da85d3195496c917482cf113404c869705d20c742e38619190618042fb85ff0c06059c5f8855f004e283c0c441e1889a026418e85c71f1214e44df81e100263554241835b1975113604082e483c318642e381ad07fe078442182bd19060d8c1b08cef133617dc2ff86bd10da3edc326844d0b0a2ee20f0c0990a7207d47c485c704be0784063815705cb0e5488341e18c320b940f0835119751f96597810924ea1bfc38092390e4e1f946204b2f81320c74597818886030c9c04c8baf0e4e1c0438a927525c60c0220ac5c908da105460f41318c560cbc0984c6f85ba4ccc3834a4f8f120b345274775896a1dd2631c6150ef9267684f899d1f39157e30c855f0cba182a62bc8190966245a62ac8c90966257261ad02f20c6087c7354c2b8aee0aa4896424f849e2c4242fc85f1da928be2648d9b08d61f82430c861145d301e00a8c6e9773042c5d84bb5964e04fc5894a699ff6415c12c8ee694a707e45038cfe900f04844034a0794a629a40f68a0694a729a452948f7835623da5d6c63325ad2dce32c93630e492cf68ac92748fab13ec63c42e78c560b9c3ea916096670cbc7454b25859a082c60393a2962f1d4c9b64b09865e31524ebc9d716f9220e4418988863f061418f4aeda50214142934aeb8e562eba4d5c9ab259502160428a0895bf2b7c5758e630442389a575c22b043e40a256fd05d1c7a088c804429180ee0a447444add881a29fe3558733240e0da40a983830ac6315a513c663085927ee4fd8a7f03d2289a564c6650cc60b0c93b895304fd2a6651e81e915312a960068246954740cc833821f1cdd025604a81fc952b18540f48fc0951f19f46854a8d8c2a3f02544c4c31af5297623589da8ae71654295857292c72a24833491f92c6297448f4a899d0e3e2c24f8f86849f093c5448a8d0432361c2528df4951b38642528df29513) (ReplayFast.packedGroup 6 0xec6c1901b0772388c06a80cb0e9a1a8401a8fd3195a0612065c0071b06406c02b8743016e143406a80ca825b02dc003812c831b001c05b850d007606448a78c0f0f89001e00381c4830b0edc40540cb8802106c065845c800f336c0c2901502da02dc06c80070a3614840ce901e800f388c2868007203502ae0c6803b0d8e02ac3968ae71b6a0a0c19682f9067a404a003c031019a00ec1008c5f0802101c35290190e9e001c2178462830b0994066818484cb05b405b850d04ca407414783d50786406c80b843301250a3e0b6803b1c4631b4290901a84cb036425284a3202e407c22982fa848f146c80f420198be0334634412f833204ba0f9ce230076317c4058837195a3b0a0e2c1831d8506ee22b80c8833b128c80e419180ae100420687431d85061666d8e228303235480f41739d42109a09cc4350a1e221207dc49f094a407c38e8f7681eb143c895901e81e7015c5af40e9a29e100c1b58f7b0d3d02de01d850126d6407a053c6f3096632fa029c4a31eed00ee05b8e2301d200ec80d80570a42014c0de84590336407c7bb83bb094e405a029c03b20360f1c80a83bb202e0da41e99021003214840298ec3016e388c066807300ae371c803882f147631440798205035a404c7dd828f014e05ec8118f250d22050407a40f38032405c0298ec3016e388c06680730076406c51d8c51035a404c053818f20462cc414b8e82816f00ec80d83d50076406c05b851b203e40741df80ed893e405a05bc0b719b63c9205cc127024603ec24a40b7821240740a18f77220a015c0cd903900a606840c440538076406c68780b7030605f40c38f2500a602e421080ed1c460f5480e8d7b02863ddc9108d7f23c503b601d901b0172106480c80b702fa3eec0c18f2502823ddc97884d3203d02e605b81831e4a02e47118147203a00ec80d83d301da0b2441b40ed8076406c05b81831e4a02e47118147203a0f4c40540b980a602dc0c18f250076406c02b83cb07aa0f5c24e901d02863ddc0cd80b880a702dc0c18f250076406c290901d028e014a05bc03b2036015c3438e23016e06f4290901d1676051c0768f24816f1a1c711803b203606640cf819b1f76407c7bb81411e4a1e8420c84d32031014e3438e228077015c05b8053007603cc0dd403b80761a1c0cd8f77016e388c59d81411e4a04b6261812681e7014c05b803b00ae343468781b101e6388c096918926b63c94009814102763dda096cd0f1a1a015c01d80b700a606c4079867d04e647841388a3881e732744b0924880a7014c80b8057016e06f40cd8f77033e129c80f40b78076060c79280f3016d049671180d51a1a343c09283511906404c6429005101628e42aa8dc4824b013c02b8c0b0846367451c40f38d0e00ea029c03b0d0e014a076c04b2249014e01d80b71e4a462402581830f42388c029805701da066c8f681c502e606f2076c03b016e3c940c18e2316760f044058cad106d02de05b8e2280a700ec02b8d0d1a1e014c79280b7828203da029c7a10306462421191e103361f3459d403b9d86014c0cc8fbb024a1a347bb803b202a388c59d81411e4a124c079819d202603b405b80db00b60344093816d035a32140209004824b00ec80a80570091014e3468f7700764054029901d1676388c1dc8e3480a700ec80a80ed0d1a3ddc02d8ec301a2015c6868d0f079e388c0a08f2500a63144809812503762e8c032816d030a14642918fbb0cda407c079843509a6321480c900506e20a641318c25048d049601d90150d1a3ddc1e78e2302823c942498053024a06dc096412581da0d8c3468f771a1a015c01d9015079e388c0a08f2518a2404c0c9805b1d86034468781bd02da05ec8728fbb01e6049480f8435190a401414c826315490496068807300ae0ed480b8433190a401414c818b0b02408c80c82972542370a076c03b202a015c0248e2301da03a207bc68d1eed03b602b803b202a01241e6880a81d3407459d8147027a3c9205cc1c3218a23f46e640b181a22174044403b9d8610341be845b016200ec07680b918a203a492f40ed81b6388c02c840d18a203b41268c930d621d3c3e2850d14760d7c1b1824d19261a9c80980db1a1a343c07b828f04c619b207bd01301a201cc07b40ed98a2404c06d8e2300b20344039805701da05b413a86a7058a0a0c07bc72d032603d60c781e081db314480980db1c46016420680d100e6015c0768749058a0a0c39681810326063c80f8f7723623eea076c7c50a1a271a074d01300fa01fc0408e131f76401421382fd111500ee0588e231d86401c01d87330162388c8038ec301d200ee20686ab0e9a1e7c01d90ff049a09447e981f3204503a68038e2300b2103401e8073240e371c1158a39044a03a4792805101da03d480b813d07822cea07acf2506d210cc1d68ae1070618b423d852b024a04f42a4817b1eee1e347dd818d11ae15c2076cf2500b203b407a80f71eee2cec7dd818d11ae0f0480b836908660eb457083830c5a14c42b885490f1903a60a38141203a3ddc07483c1202d03a61b483830a7a480495440b19d8602c40088013008e01147e98f2501d240842a2918f081a00f406d81390322405c39983c3070a120480e4191881a0344355874d04ea11740b6816f0a1a0d9c7dd413987521cbc5988ccd203e129c9548f7681d3)) (q (ReplayFast.packedGroup 6 0x22e04b808b0c321954189867d0d72240c05b8a9f09be163206dc313047e0cec18640d98216431a05bced1016e2a4427086231f424e1a05bc08b01b202dc56140d99da2188c08580d90dc218e206cc32501be04241cf85c5136e203c6d7808302f1032e311810b157e4e8422d83e7227502de5018157140a042c94387b10e2a2aec0068a77051a29b2055cabb231a055c29a408b89662ac2044c20b000d0206729821f20ad015e8a18e5280a704d4592404f83f2013c5288ab105ee015a027c08100a6246c0278a051b522852027c91b03f20b0c0448a851256013a044c053233a020602981f905b63654177859900af0b0c4eb890680a70b0c41281f9140e013e17b8fe0807716c45f040379e323ccc1128de6806b00d401b8e77044a400a01bc22b044e387a01ad0691c8a08a47f54033904e1772004c0b3053e4e32003c0570802014c80a80090766406c01a9019080e3b0c65a804f0076020471180071e4a00cc06a92cb0d3e467c0b68cbd1f7603c408d86a50e9e10c401b901d095a118a02bc03b0102388c0038f250066002402990150766406c06a92cb0d4a1d3c01a92692031014e01b901d000e3c940408e230066002401a901900763434687848101d2406c22383bd204208a47e980530d3e317c0f98ec31016061c63e82c90d6636aa029c0071e4a00dc80e848100760204711803520320dac004803301d2406c1de902104523f4c02b8731233e0e0420084091d864cdc0b6817d00a630e201bc0811c46002401a901900760eec1da901b006e4052040c0090772022480e80812036002401a9019000e3c9401d9015007e0dac201848107021cd43b283c52042042c260850d01e902261e1800881030efc004c68d202e015c7bb8081094e129480f901d08b205b43438ec307aa0022040ce2301023ddc80b84a7203e001c7928033006a406480b8439007643c480d80d51b624b2a01bd14f01aa00da040cf77202e015c20080812036129c80f84490111020620080352032405c20384031d8640540278cb5197a05b47dd808101aa388c1e780da8103001c79280ef006a406480b843900be01e401d84a7094a407c80e819f079e388c01992cb024a02ac34e405381e23eea01cc1cb199d00de352874f112d00d604080f7006a129c01b901e806b00e4029901f006a3b0c80e84a3011500e6029901f006a3b0c80e83e70072406c41f80ec811715ac7bb405390a600d476180530132107402b8d0d1a1e1182029c0071e4a407401a8ec310a6106c80a8481007e106480d840100a63eec078803b00ae022c04d816d18721b1439b83850a7a07e400380351d86214c20d901500ae3c940298fbb01e2100420c901b0116026c0b6803b203a30e417086a3229e388c01f84810d8a1cdc8d09017070a3f4c2a283c52041022e0038f25203a120401f803b008601347118fd3229e1a7c398919f070a07b408e40898a3611ca029d01d00a63ddc2528081a24e405a029c053203e03f49574053806a3b0c0be8053006a3b0c1f38081203600e480e80071e4a327420d9015093a12044ef40538102406c80e816d07ce00e404480528073388c06a80388103015c01a8ec3083211148d6803502fa3b0a01ad01d000e3c9405b8e23019a02047dd816f0d7e00d40044081816e0f9c040901f21e20f9c05b8081203e449c80b800902da46c404540b7a24e405c80e80071e4a00ec05b83cb07ae405481084810196127c80f40cb93a623f424e810b12f102de80b80071e4a00240b6816f1f760224045cf77094e407c66e8029221d02268d88f511a7e4412040ce23019a00e680e9019000e3c947118033007600e409c901a807340747118057088a00e42398445000e3c94019803b00ae343468784010832105c76192cb04021a7434f816d02de1c6c9148fbb094635640e08f7705060d24641835102c6401c80982f903ea065c19a8671204500e6235901d093e0fdc80b4009800e3c940658009000e3c9401c803b0102022c711820118be191c200869f049a467c08d847b0112036419c855507c502260038f25007200ec044808b016e388a06cc24d0106015c51c90d114f9022e5aa80088113020480d80d1000e3c9401c803b2032101c04486ab0d82046c0038f250072406c80e9019080e034404486b10e9e10c4256845c8103406c0038f25007200ec0458e230102406420382008103022c7118009203603440038f250072020c01d89ab04021a943a78401076a405c1b880810301022e1e78009a036405401d8c6d1c46001c792803900124074058808a819703bc07881e0801309d435586c101a2120461c8009015902de5568200816310cc20680b0810303442198463094e3ddc95480fd081a405420080071e4a3eec0b7803b00ae14340248e230c8e09340cd800700ae04ec81c81bd0026027a01ac5052029001e06c812d203a02dc003901b0946091a003c0f31c46001c0659017006a40546868d0f031a10dc2bd9022800f00d480a812d000e02dc02b8d0d1a1e03ec80f851d033e146c80d819119b6388c040818d1d8610dc9c98743204609cc0c588c70f4a018a07dc12d0339036e252901c806b00d480b80cb825a03ec80e403586f200d41d9901a806b00d476182d7010300ec62f86a50e9e1a7c91480cd016e143422e84370862408c80c808103ea036c8034035800e) (q (ReplayFast.packedGroup 6 0x1452158c36105610cb649e81ed12d5017602e92fe815702ac55b43258b7e2c4a182c89319ca325472b40b7921202dc4e0811513510bf64fb89f9065e282217cc4eb03da0dfc63742b185622c42160cb1b131e2fac5e18bab03da04545278c72846307e465b82c11b81048e0f6897715fe2e5431782cd0416048a0a4d31f0291048e2df8d850efe1e2438586ed0e120bac116814125e5045e48888b104f503b63438c29050100de01b867b21fa03b42d08ab081db00dc1188b6b0cf6193c536893d026a022408d91ff25a63dc418c891a806f048c11881170cf6193c2fd80ed006e082c5948f43092a049c0db8b0b09ee140484b4037824619ec32785fb092a2dac08b80ed006e19ec37382f8806f00dc79340ed824608c408b867b0c9e17ec5b580ed036e125409380370112253c2588afe806f084c8ff8215241a00540599101006d03b617d820b000e046c076821485f7253c25a8b0a85cb48046e0412385ca08c408b867b16d643f41e8820b000e046c10991ff241a0c6c00a8027024600da172c2e50cf643f42d08b1285cb0df411881170a9607b49a6425f86320d9412f8e56846319ec87e85a104610b8624a894084632dac58d823105c207b408b92f30e0a1e1433d90fd0b2208c40f68e4316d62fe2170cb6b17d50b6e1bf8aef03dd08c65b58ab6822f2dac08b8ab705c2045c5b5898f022a2f0a08bc67b0c9e17ec084849705ca05b408b82db0cf6193c2fe8b6b05f6082c0038893192a47fc109920d0236395c00a8319127e306c521888d04622f2a17dc2db022e19ec32785fd21fa2dac172816d011229ac4498c9523fe084c906811b1cae005418c8c1b05f6173c83a8a69065e287217dcabb0d521f0c1978d6885cb045c33d864f021217ec5b590fd05ca0bec17e8a6b1126084c906811b002a0c6460d8497133e27742e78bc085fb022416d42fb85b619ec5b5831b02360222172c11705b619ec32781090bf60bec0db8497177625ec25a82e485f7045c33d864f021217ec24b89e285f3001c08dcc95241a0d9208bc47b022e046c0db87dc8237046c08a811705f212b44c142f985b60b965b5820b000e085410980c3018e009c0158509076204ec4e7411b9586045e1728117023606dc4db411b822e044449e411785ca06dc23d82db0cf6193c87e85f716d6185c08b81150416001c5358c9523fe084c90680150a2e0d947548c1b1226046c47842e585b60b9408a867b21fa1684177c0c113110b9616d8aab095a13dc49e81351d3a425a16dc2e115fe0b6c53642e18cf6193c2fd926285b704544a7428f95623e04589426583da2622122c32715a105c664786b71c19036676082450956189c06c826503ca042c31b92870f621c043f5810905be070206cc0d9096e262206cc0d902e212dc29e810b132a26cc61141718b7203640858542824b24f493a895a81b312cc06c82db02e2280c06c84ab021604941328d4103ca042476882df0e121eec428412589c22e9a06cc4e109be2e5406c82db09563a7c2e283950fb6049206cc7610216036423e8623218d036621f852d02e2195c085828f0c4618ec06c90db0f620df40f287930cb50a3e0858a41233a022a0b8c171095612bc27189df1f9a0a3c4f542db90ca137425584b71282042c27086230c7625a43d88061072635ec3808bef021224f400682d7a4ea2d2a164c2b305920b5c10f814714cd0b5e48282fd1c1612946f842c99492237c17e8e0e85670acc8558e3e8567227c46f42b1817e29bc1588143118502fe05f8ba5044a087c789401b915a051400d42b194de42aa152c17b024d0a5e7a98e4a852b0b3423c83292326086417342918cb22e7c384937a830f061c0be8e84851f0e7c06f8de900a202e2146c10b0c750a0e295823503da165442540b98172127213ac77f0f1615ca132cde902c109863c081ed0ff506467358fad0282064212dc5c11065091e2d089d907fe091a0dec5f91d99066630881bc830f06640c3420180620802123c7ff145d073653581cc83eb47fc51941f38732270a0f7c4eb0ff9078632a933a8397137c24441c58c462c720e0c08b1581068e30481a2837b16e413040b1807a02c20cec60f16e502f63a987690179063e2dd9190807f07c429685bd059e08c45638cd9146a1c1437f803f0d6a1e5c91c8d2104b616cc2da8c41019e05bc2048297087a063c90b419b872611ac2ef9189144d06467a086491eb1058e37f90cd0e0a1e1445c897d02c6252a0c6cc05064e2e22049c0d10125061e0be88a683030604255818589ba4c3a0c0c4c3098e2f92082c1ef020905e60bc84c7132d05e64a784ab0c4612cc4c4810b0c721ec4380893d0dc64c740f2810913f9058e4ab8dd1131504e649e898109ba0e5a096c97d12ae25ac2738832824b11ac2168687057104767338ff68237173c5344107985e391a07ecb311ca903ee3f38a5503d22ad207bc4ed056503d6345853f090903ce09e893b093503c609e893b020d03b618d8a1e81773e141cf80bb118903a62568613264502de088810f14c902ae1058a6c8117042c55d808b14ee02dc54f860f01d2240c05589b702aa188c31d87b10ed233dc2d48acb14d903a605b8a9f09be150a045cabb016e022c79d8aab02162a7c31f87b10ea6388407480ed0156160a076c08b154d03a605b808b15562a7c5488ccb1585) (ReplayFast.packedGroup 6 0xd5434687ff1052146c42f837907c20e2c01a408596aa0ffc58c40358bb2164c09385a1000209ec2ab824f006a076c2c18cd50ce2218426f80851432218c4964053837206dc01b835d0d1a1ffc00080bf00a600fc0a492eb0426005404e81f50b95014e01b87ff0cf61a341b080bf036205c4029893d036e0d740348b5507fe12740de864b126a16dc132809a837b2d5424e868700d224f434687ff00020f5c6588d3f013607b4196881911aa23920a4c0370ffe1a341b080bf036205c4029893d06ba0d5401f824f25d607940fc814904ce16dc24e888707361a0c1be859106a506c601580171222084c881824e817f00dc0b88053127a06dc1ae836106aa1ffc1d492bb00de4bac07c85b702e6005c4888375220602fc28180b7102a20642c88631041607b413a8d8482e71ffc33d817282e306dc01b83610cf61a343ff8cdb0bae301c3da8213049e140c07283bd1a7d014e33d868d0ffe014c07c817102e703941d884691a7d05c601b80171222440c15840f9842a031c8e84053837206dc01b83610d1a1ffc00080530d0e4cdc04e890d049d014e33d8053006e0d741aa81b1036e0d8434687ff000207d40b98497093a221c07c860911ce0df45768b550b22369c1858a4703aa0b2453b81bd16722d5c4e483ed02e106f631681bd16a220740cc41bd959e03045a741738ffe00dc02981f5036e0d8434680010292093c0de86cd00d2026c53681350b0605ca0a4c03706ba0d540a481b106c21a343ff800112220ffc458803f07ba4c0c43782670bb20ab20dec1f50002093c8fc8069013607b440c8173026a2c4a0b9ceff04323bea04dc6dd016e205440c820b066d014e0d881b7006e0d8434687ff000202840fc80f9013605cc36e88f1016e2054318805282e728441c182fb026a0d7c24f8f04813707e404d86dd082602dc40a8819026a082c19b81471ee503e633d80370d1a1ffc24e888716aa188428582b1018e085204dca11026a07ac005835f1dfe12c412c89fe8003000449e80f904b606f43468335036e026c5aa849d048e1ffc6cd846b09e205cc95d83710bb628448d1937881370cd401b8001127a096c3468355148e06e41b080f9037a0ac40ed81b70ffe0c1410982fd002a026c119433581f2096c19a819b024d0cd60db825b8a02096a0f5c8f103d6206212dc67b0c2e096c18d8c59066a1a1c66d8e4f0026440a19ac0f90002096c09b81f905c700dc49e8aab096a0d845578af884b700dc000893d155612d407c825b180e1e7419a8361143e475c588425b8002096c01b893d155612d41b08a1f07fe440c5578f5f1455096e000893d155612d407c82e31af6096a171d2a9248a009c65b80c3155e475c43f425b824e24f455584b5155e2e3c1cf40f9800224f412d8aab096a1f7c55785011b75000600080f904b71f7c23580370cf634fc72e850b06aa113c03740f98cf6000434681bd04b60b8c3ff8d9b08d613c40dc85df05f60ddc95d8c45002e0e1c07c4377824e20a436e859106ed0de6093839686e3160c36e435393121e0c4ad42fb83da176c4418a1123462a62171c1b70001096e1238000837b091c0fc403f90561b5c2528720800319ec12d8001037a07e2000c67b204e096c01f800106e20eb41bc8037241a0d4c1e592dd248a0bec78e8ffd1fae3dcc17180b686f319ec1d6902704b600fc000837107960de417dc38505f6260499e84ad0e0a25c4490921112e50eb62e285a11abd0de61d681e911e23cd411382191eba3c9c2d0830506f10f2e2ed888314221c8c9c043ad8b063c721cfc5011cde37b4700936b026a02da1cbc5831e190e3e0ed920d04f10e1625884b517750dde40c80b7109226d212dc5c9063200fc00083710cf61f7c49a8501003a192c12d83770daa1b940f6881886ef172434383d11c49096e4889201255203d434383d11b5d03d6433882b09461b5a01fc001006e19ec30b831b18b204dc01f809906c2393c9008696807f0dc409b80f10c2e19ec62c8001128218541bb8383070a256c1678ac70dfe1c1c91c8759246200fc12d8923123a249449384ad0c6203d4601425b92b6096c4c4403f92e224844ba87f3007d0e161b881370cf6000430b8c5901e20ddc1c181f9022a2eec25a8d371ee50e0e0f481ed1526220a1bbc1f906f23c7477c84a30a023c7a072c453188a167c3de400186e200dc09381370c2e19ec1bb80e5021231641bc8a9d000225041c184b507010e0e4a0888f22ad0e06419895a81cb0d8434b400186e2049c66d81370c2e19ec62c810901ca00043ef83788003185c33d83770002049a1bcc1e903da4e0499c918314790dde0938dc1196e480400e85e286e319ec2c98a1b1af61c4408485fb0c02192c3ef859103f20dc466d837300020bec30a8631059a4bcc38286ff0f0a1c2c345837706f2390c5ed84b513190de64c284b517a50dde1668631041617ac29782eb026a261a1b9c1e903da2942000c03702da0d541b0818302f63ff45888fe51d7e3ee40ed80011fbd0dc62c987110c021f7c0fc86090bf635ec09e867b14360cd46038213006e185c1b0911b06ee093a1b3c9410e46218c5dd435f83f23c2c78e81351421039632e85f7105623bc32583d101ca440219eca1f042902163ee808500150cee33d9026867305047b943378b2a480a0dec5a1037a192a19ac127008a))))) (q (q (q (ReplayFast.packedGroup 6 0x13844544101820223e4091c4c90001046697c82e8822f185c97585e311d622fc27588ae820b342c45d8105116d043632a8313151d041603980771a8a1bd4690410191a223e403a84dd11d6216c080928d0ee21c6491881e10fd90406080800100f2131c08288708203040449e8079020a211a080c07900ea33dc3b587551ed2202207ac71724610396124800681a30b5c55540cfa5560a0205fcb1517ae2fdc0988b52815b00b463a9148814345ac0fe409b85b20702033c91107c9012648d8a50807f1ba40064037975240ec0ab92be806b322c646866c8037067c0dd400f95ba324a000c67b204e0002002c1d31cb1000601b8361006a140401a800f000a00041c2801b220200541098c29128e28aa00dc0e1001d00060078005006a253c4cc8001007a00fc059911f042a260427b898f12ee082c6c74001800200d449e800f000a038400d803f8092026a01ec98f0b2a262200dc2c101422622007c00f0b42001400d8a9f1562006c55b801b127a00d400283850002003c2c8852b00ce2a4200dc001006a00140078591128200fc01e852b014202b490f801b0ea221a467a40ad800a00040078591007e048c01e40a19962006c4bb403d931200145df8001006a00140078591007a0276604828e807f0004002800f0b220b0201ecaab17762d3401e8bd3173625fc0f6811505b500f65a689410c5a006c4be8b05243e0b3409a820b1a05006e4a093290f0e1e243ac8709243e08d44a7400f8cf600dc0008035000a003c00d811706c2140a007c67b006a0004007801b820208547a783e2801f000401a809d0036028433d864b000a140c007823122f6331465b893d04ae09ec954883b038e075405683b31e9e448c6b18dff15be28044bb803f102600f49938119021a34f473e836d18bd02b6281917b04f60f8c62492bb12ee02d4256913d186a34f48f788128037074400d40a1813a00d40028941006e2aac5dd898114c6003c5a58305001a1a3409382b0813b19ec32585f70b8e4c0a01fc4ad12e625ec27b9036807b2934700401ba21a3122007c00523fe32dc9548dc102e5001619d8035001e00f404e849d024200dc88183550a020b8c24a847502f6338400087a106c2164c33d860109b616dc2fd864b0b220424078887b12ce028412783bd076210bc00d936b000a07a401f401b8cf6027401e84950bf6192c23a849d024200dc8818361001e03c400080350676164c050824f077a2c4443d850105c61e8425a801b16162e6c0608b98814304046268214807f04e4096403d813a03c433d803d07a202842a883b7007e136a050c03d006e028433d814904060f44320859106fa003c04e80f1006a185c81383b7060a085464a803f018e136c0ef910b0b6e124442f82e30c2a02b40f68cbf1692258c26e82251c060c0a056c6dd02c602b413087830dd62d2c11684b5067102b665f8b49096a4002050c037007a0f44007809d01e20edc1b0824e807b19ec246849719b6000401a809d001e19ec32586330b26123424b811f02120c6c49a85b71e0618740788389007a0ecc05085030406076c1828c95035a1e8413b90ed10be0b8c30a80ad017e21347e040bf859a4bcc37f870b05d604d49b59001094a3ffa056c1e9142203ec197933881430d8401b403d813a19ec18d864b126a18cc2fc85fd001e31241f180c7016a445c08081e30d5a140a007c09d063619ec007803d092a155c2aa89350c9500f6007809d0cf617ec300864b0aa6136a007c09d0cf6185c0fc891110b2003c24a849d0c02201c65784db04e6075413783ff000219ec1fe8e8f092a17ec325824d006a409c01e80e5077a0ec42178947000b027424e803701e211ec05080bf000a39b4818821f20c900160b680d119260d540bd80ad0d4e32a4002836b0e5a4184143902c817f3b1c6ec821f1dad028672f9025043e416201ec24d006a00041ee8e8f013a127401b80f102da0d540bd90f11e92217c654842f128e2a8c01e8ea7094a3bb201ecdff12c6033c144929d2452021c01e80311cbd003e01b8859122207e4900809d063603c433d861700aa07f40ea81d703b2028432083d1076e00fc00782731dee393a050c67b1222000402a902703fa074c0ea81c7013a185c0fc824d063605b401a864b0bee24d4139826f07fe204c05091230fc102862ec83fd0142251c4d190491cea404460940a1928e2c8a04ec67b0142027402385930f6a02e424b83d10919027605081e5006e027401a867b069202fc1be805502e216442aa87b5240207e40fe92a9049a0c640ea81d3204e0edc1e480f51afe16dc137816502d206c41598355148e32a42ec82c9169612d40c888df06861bea0d8c035127a058e4ad8163158d05960eb81d502ca44ba0b8c0a1017e19ec325848d0bee05c424b4173806e0d842cb4171980e1ed43ce8557260502fe05085930f6a1272050c0bf093a02fc0508037180e175c09e80350cf60d8450f911b23ae409c1d8824e817f00dc1b080be8293409c90640bf8cf602fc81380350679040607c86330af2192a05fc10116aa140c1db824e8143011405c409d806a140204dcc291631021610e92a680a7099449e40358ffe00dc33d836106ba014c2d0864b0bee21d4042803502e603e48bd8502806b19ec01b8053010a00040db835d0b42192c2fb8875014224d42c981b906c2) (ReplayFast.packedGroup 6 0xf4c2b18d6d1aee01fc10f800680ff00246a380d30cd219843338c2b0082360401a8441028e3282008c0090456351a004c009002201fc011807b1ec645e2020c051046d002633486610c36199c004812700820d842c180348083039c64440098012069c020816d01ce185c93b82f710ae070c0528d81012631ac49788a30436462c00340938c2e0bdc2c886190c36024c6bb81bd132e24f410086471d3e07a49cb40938a1a0f041e983cd0a3228846b980931ad506f633486610cce05140a38cab027a00d20d3c6170c360d840de40418cd2185c30d8667034e0f441ec83c507ae336c3438189085a0684471804103be0d844e88d7683bf185c17b82f1114a4d0c6bb40418c3219a430b8667132e220c00f804104fd06f60db89d111a5002600480c9021635f2004c00924ee0d840d681bc8193185c17940098c2e039c30c81df140e002406482c70c2e265c30c85f10bda19a42f786610c36199c1b08d7d156636545e683af022a162c01a8c910755077e30b899701ce186433486610c36199c0ef8009058e0d846be8ceb1b2a2f3490081e2801317c42f680c7057a00240f041df81ce077a0ffc61705e633aa0f7c58b1565077e30c85f10bda185c96e81d1058a077c0048ab2837b186433486610c2e186c33381270379078e6e08115006907862fa86690c2e0a7414c829f061223245d88d9083bf186430b8a5283b3185c0f681c083932fb42e78bf4837b315c01a41bb9b82393a0dcc327182106c608889a082e305c432c411d823a3fea0c9c31d060106461618fe0830f20040ff41819f422b1c550417fa63a1b645ce417da706413a04dc0d9013618fa01dc03b09724efa0bac1c102ea07a4274409b8f621c0431b809a82f725040858a9d06f505e63118547270d05de08589eb011603dc5df409b8136022a0bac5bd093242320b9c63703824c7470d415582aa1dd20b8c3291819007600e881682d32b1c4e541658c120b2c3f1849a80bb07e43f44043808601720b1c0431d11057e02186908293010c87d413f80861bf209cc37f03da16fc17c85e90a9a4b7c0f74131a3fe0e3a096c211112607748e4411999da08f208bc5a1072a4e9c2fc8650820b131400040ef8fa62a2a066c181072601846d7409f813e094c12c8d30813f338c1288ce6810f04d45da4031904219ec18c80310236202c40685f70c2e00c4043826f1905021e18c867b1042016e08d8836806300c4410867b0632046c1ff879b000e14044a3821d1fed00c6410867b063203bc08d803106b2202a018c031063219ec41080ef02360d9413688368063010c18c867b104203bc08d8007020a39443468f9b00b600041268ee50062033440582bf057a0d64839809f0526064c3cd811702da06b40438a290d4e10bc02e41179dca116488d909d0bc203f485083b50776110c59583fa81df010c00083cf20fe0c6433d868d1f36016c410824d02360ffc66d868707aa001c7fc8f4721923b941e19093039203bc8428c9306d219ba082c105057e394418c867b1042046c40685fd0d1a3e6c4c781411e8e0d649b48837040a097c47986771599041618c867b1042046c405409b903a026a080cd9302c103d684e85692105027e70985dc80f32504419407382f235ea021c043103e010c03980758c460a32039c8a100e6010c09f88da80e71ec438086df10b6220403993a3107901ce021807500e64cf437181e5021205840ab91af104605dc45f4043808601d403c807302e9010e411804311f10196261869a80870404021806480ef04545dd4071863a09fc13e8dc1135d019603a807911a2228448084d909ea1dbc3eb8cd11101010e03a807900ee010c18e806525d6027c134807102fa3f0a04fc6170cf201942f1809f1d1e19e442987ad2529027e18e80650cf2027c2628116813f01c403c8073063a019497582631da619e4778809f1de6149c98a81af01ea127c77540f580f201cc22383bd19f23bd41108ec4813f01cc03c8071063a019497582671d7a098c769809f1dd601e40398225044e37541e28ef4813f259c03980791de20864762924f02be01e403992af094a3a8a038c31d00ca185c33c85e310a61eb464f811680cb01e403980770caa330c0328c65023231c2032d26b1985010e03980770086330c936926b18c9010e0808679099203d403888eb020a149c72e81b5008601942e8896717924a0446a884f25ed010e26481b50cf23974293866b0ffe04b424e8131013e062400b80431cb504c60398187001604c41fb88d526be0f72098c07900e63bc47778ee908fe102c454412d8cd6132403c8073146244f4940800b1de211fc09687f702863684751412d8b26172a082c07101ea19e42388469035e146c082812d1d1a1884443412d80e223ac07a88af09d619ac096410580ca17440e7896680e31ffc264810508d201c497586790c2e01d403980770a36472c0bf889d1d6e3ab44b382a31b4a3ac475c867112010416975831711c219e430b807500e601dc2938e5d036a472c0bf8ead12ce062c4748eb91d5615bc95d8eb281eb216c20086790c2e04e433585c50bbe041409880f5101104163358105106104e642d86790c2e01cc9758efd23960c7c4048a5d0016045445f40f5822a03d441688891a1601cc03b811504ba03d444841318ff2236a096d2eb10b623ac33c8831020a)) (q (ReplayFast.packedGroup 6 0x27bc1668aa8810718dc0e09273138901fe2f3861f0c4a0b6453840658e024cf438a8bd9148a2d2c17f92651b2e09542678c6280b334744a14041822a461c367814a806b341c032401180123072007c19b1511002630d80090c2e135a004c009001e185c1ec82f31aed002601a80090082356c6de8059006a01046de8011001e18642f885ed0c2e09240464041801e18642f886690cce0f3c03f92e1008207e203fc00f079e0f5403f8011001e0f0c0f1407f801e15ac67f8d991b6600246b086690cce10b41408c77081a096451b4035802200d4004800f0c3217c42f686690c2e199c03f83c50382168c2c7824919f6076c0f481ed04f2294203fc0350c2e36f430c8ab3002200246ad8dbd001e17c42f68587049201661138cfa806b00d428c88c080ab1d3c0a44035801e00d41ea800f006a32e46dc83bf094e367a01ac00f006a01541ec8011001e186430b83c31b464d5c55940558cc2149c4a38db8806b015430b861b0996003c1d483cf002201649ab80090cc2199c30c86690c2e186c070807f07fe336c559803501da059c0f58cfe80ff00440048d81195635e46b98d7d1ad6351c145819501ae057a02cc00f07b2015665c84a71b7101060ea8d8c806b185c0db82f680230324008401b9776496c5554011801e006c01a8041078635f40048d47001e18642f885ed0c2e2acc008858a808300d46be80091a8e003c6bb8877044203946754035801e185c30d83d91c1235da00dc0351ae6173400786610c2e006c6be83c507b20f446b68d770a4e35ac2788041132e34643438c6a808335dc30d88031d2d006e0048d47001e186430b801b079e35ac1108007049233ac2a2810b17e5006e0048d47006a006400786610a4e038400d82a9007308840034035801e18642f885ed0c2e0f5c1df8d7d03de003c1eb8d7d0012351c008c249044e33aa007c041006a003c008803900fe01540648c3080ab199c00486690c3207e478381c7002a09f448892010ac6185c30d8059272a08ac10f8d1f1a52001c682805505ca0bdc64081470282348c65183cd07820d549578d151a2e3444692843302a6065c5bf4055850a34a412685630c32185c30d80551a2a453c34e86a50dde46dc3a7823902a6345c2ba83c11a5a348c87f8afb01b22f343ab8bf280ab186430d83b7113622c468b8d1b01324bbc095874100aa320203fc0090192351a02ac6a516cd010600780110012186430b804103f2075494f824d194a00bc02a805100fe355c6168d0918ce3534643816d192610346b08a7f1156353c0a383c11ab501fe02081d5194a014402a802f0c3207e4126929f006a003c008861700fe08ac10f8d1f18c234546408d29192610343588a7f11561d3c68b814721fe15d41e08dbe80ff0044020929f03aa329402a802f0c3207e41268035001e185c6218c27182e30dc0b68c93081a313c3588a7f0e9e30f487f857518a501060078039807201040f08c20808308944394039801230b40ef8ce6806b003c00486190c2e168c5598c4f1ac2087c694400f8012186430b800f0b462acc4498c4f1ac2069c00486190cd2199c0e9807e801f186430b8041006a07e40078c2106e60702007c093008200d400780390c3207e40418577034d020e30c81f90be217b42c283cd044a034c67d40398c2e18640208035009e0d240fc800f00220f7c2bb8083001200449ca856307ba12ac01c82251a0100e6306828b044a33cc678815302c61cfc903868f0ee61d3415d85d521fe2bec2e180388083003c0498579189e08940528cfe806b003c04985630022186430b8035189e15dc629804104020f346108c4703b203645f9404198860a2c61e843301ae183461b83dd02a6058c255873f240e1dcc3a685d50ba643fc57d85bb0073102c27c8302806b003c01a8225014a33ca01ac0110072020c219800900224e5400785630c3219a433086170cce070411280c919d635ac0028041194231ac01a810f0161020e30b82f31ae500e600486690cce08042a0400f8126004400486690cce35846ab85791a9e003c2a080090022158c0498c2d1ac215e46a785771aca355c0418c67001e339c30c8617009e281c00f8401013e03546a6889b1aa64bbc4de873b1a62486c01c40d581aa054c903874d08bd027e30c8938810700246b08d57001e339c30c86690c2e199c0418281009e281c00f8401085a0f346ad81bd03b6027a0dec4b71155003e00486190c2e080411b800503f235340178c67049a003a049c0090c3219a43338093001206f40ff8c2c8403015411b41bd8456002430c86690cce089c0498c208023002400881bd040230b41138c20840306f41158011037a00240ffc22919cd078e30c85f10bda185c2c28ab283c3087c66f41df843634220dec1bd03be0f4c62741df837a00240f083d303bd07860de801107a633fa0dec01103fe06f40f081e3187a080424f8c4a83c706f400481e3044a353a0f1c1e303c1080628d887683c7002411288770a36127c6ae41e18012311c1128d5a837b00441de81bc83bf08946b041bd8012313c6b081a7844a33fa0b6c0090446088461640d38c2e186c26b40a58012186433486670127074c0ed807f9e0e07e2008c61705e600446b5805500121864334861b0cce07e44888ca5074e107c06740118012186430b8d47186200446be85a3077a) (q (ReplayFast.packedGroup 6 0x36a44208aff135a055c041405d803e00ec01f805d0a6e040406c81e50fb625040bf8aba80bb018401f8075001a007c01d87db00b901d601f89410216018461192870f621c542de8a2306824232030c03f1282042c50b84cd0e4900ee01f8941021600ec0308f5513d90186030803f003e042c03a403b80c200ec01f801f0216023403ac15700e9023608588510f6e1ebc3c7870b017e29640468a151612298205fc6231282042c05f8b5d0e4a133434c8b20817f250405f4061807600fc030801e817f16f44f6408d944a1b445054061821621443d8860f12821c04030403b8c4600fc4a0801f021600ec046815702c2079405e88411b523e82046c10b007e01d642887b10e0201d4085808b011a12e405f403b807e042c42887b10e0218dc00689410216183c3be803b02ea033a05ec10b0e4901d657f810b10a21edc3c78cd5178e2d1c5e1406182c207940c0877c807f12f4030800f007e02f4266860f01a61a4c03a40d38216034c3d8863b0c4a242a069c4cd13ea4c345e740bd80c200fc00f8157001e036431b8bcf13ea49cc0e04061803e05840f2803f0216022c06c8a170c721ec4380933d165100fe01f809680bb042c3228e40807f00fc08592870f621c0400f808b00ba0b7c0f281e90fd2043497e405d897a007c08487eb0b0500fe00f85c7012e01cc00f8097003a05840f284bd02164a1c3d88701030205840f2808b1f9a067200fc01f007e017200fc01f01b212cc0bb403f81ca12cc5f6801f007e02f404b84b313d6195408592870f6201845d38afd156102f62598b51003e12cc08592870f621c0431b89eb0382206c93a403f81a6007c25989eb02164a1c3dc877b01b232fc8b7401f812e06dc2598097003e17cc007817a803f12cc5f684b317aa12cc08580e5250e1ec404b84dd0f9e0c8406f8b51007e02f400f8ba701aa07f466586091a0e2efa05ec4b3017a003c5df40e589662fd206fc4b3250e1ebc8668b13197e373a06ac31d1a65034e2598bd4819f00ec0b9408f871a023a066c2af019d02f626e84b90179032e52d834b16e10176007805c819307444998516817f2e444f3405f80be197418d80bf05021a1c02f865d063602fc13c929907de1c4a05fc65d00be372418d8655017e0f9400a931a817f1a1c11d405f87fe085c18d834906aa1b0c037836107ce01b402f824d0e260a2491a80bf039e214c2178899027d02fe32a800f0132210c97c81ba817731743d340b9822234ec2589340816318543e0408f8742023a030c5c900c1029e83e907709a63f12052c2570456089c8c08dde801300247bf409f80123162043c0090d0101ce00488dc80cf002488840658012178a031c0091add01860048ea880070024001405980121492016c0090c15003e016800f098e000475285fb0ded00b600784c700020bb400784c7000200b402c833f072603cc9d481210a023a942fd8593242a19444d8859f22020ae41de8061014a329c7ab8a830e52254410a84b51165016600793a90242131c0008ea508ea03b401288d880972a342508a10805b003c2638001072600b41769214805b003c9d48ea508ee131c60380632731008e3188b64801f003c011802d009601943ed810b00b2071425586390f621c0406f810901960342032c02d009612cc31180230a8e3f641c980a70c7a4e1c3d885b701c901662e28023072612546bd80b90c0a24da025c02d132e008c0078b6113e605545f2402d805a198c2e485de805b2a2452e804b09861454011ca03072603cc011849d00e600b405d82f307b21404509402d801e0e4c011849b08ee140405380870636393c04c849d095601cc870802d096601643d887b90f661da43bd806518b616dc288406595560194582402da1c22e1c0c28b4b05a2255458689e117d1008e03380090a0200b40118109072603cc00787db0b8a0e444628d39038a18d44d882f31852075c10b860b091e0ae422d83e9013e1bcc5fd88cf1f31027e31d87b10f721c043bd812501a2137425f4067814e1404016800f05e6019c2e481f91fee034c5034067872600ac0334087867e021a033c1831b5d00b61c98183013e10ac3f789db07a61f2c09084ab023e116c016800f01620c7403340b1a1c2034c54e80c917c9027e08485c9001e17142db90e101a6027c05f408785ea3154838400f801e021c0588393041a12a406a40b1801e021c058800f0726021c106842b01da1fbc090811f13b60f4c3e5800d21c2043c20a81ad012e2ea4066410fa3d207f405740ed8726083401580d59b5e02c604c800c810f280c007c393010e130c544800f109e10ec089847700c5021e04385b70b8a02c425980d902f102c604385c50b6e27a43798bf30c2202c425580d51af502c63be87770161035604383930b9219ac24a8c070345021e0df80ed01aa1bcc4cb839301e6140417980871f3103de179909c81db03543ed82f313c9035600480d51d96025a06aca1709660e4c33f80d9021618e43d887010ed203b42a38cbf01a903b600480df072619544078daf009604bc1a88ce081cb1c043b480d59fb21eac26a8b9281a712cc15040c989ba1bcc5a0406180c22fba058c9a717c902960fc82c326d6220c48f8fe6813f07045f2867309ba2a32049c1ed153101fe085863f0f621c0498e807f11ea2104392408d8c6e070407b89f1138a) (ReplayFast.packedGroup 6 0x1640a9801d003e059400880250159007e039804f01a6007c30881b880b3004404181c1003a022c02c819301a5016602c8011019a0164008811f059e035400f80df03e2057c16c86ff0e161624076408b80b2026a041c01d004a01fc0b281530382026c00f86110f46451c3fa407f801e0022039c011004a026a027c011022500760278011810e04140e081b70022034c27d813e8023021c03980f3036e070433e86550022205c00f852d01a6059408580830ed60072039c07f01160704046808701a613ec039408d82ca021c0828a94811706dc043c009001e021c04680f302da032c0e086150f82022c8a98810810f002400780868107034c6a18082810f023407981c10c2a021c0b287c122a6034c4b7810a81231404848408b819e0404087854f017900de23a8494806b18a46c591a4803b25bc07940098012024400e80d3006a06dc07480d8806b00d40e040098382002401ac165003a029a004c01d0382185401a800901160244089808301a6042c2758170806b024409781c1012e00d408984d100fd00d6089812f0136070400e8615012a042c2758c10803b007401b809101b2020c0e08149268d007607985bd00fe00dc00e80250136034c0aa862901ee19d42d38035038103de0898aeb0fb103462438fb501a1039670b8f7102823c6206dcf0703a607da053c08302921282012c1c1004a029a05fcee11f8e05bc7a040af8e560d3a056c15f0136055404180f1067e0bd459a40a78226034c07b80830e06057a01ac1491679002632a80090226070401a80d301060ca416684d080130024043408f89c2042a02cc08700b2022c04780d280b319540048058811f023c0854099951a12040ba408f81e60fb4270801f0a5a184418b816726220b2c3b68797031e08bc155408b8cc600940454087804a003202cc025009d00d603f802581e6055c00f85b9004a0c8406d81b70c22034c04388790215009606d81b700b200d40a8802502ae007c18b80a706124cfc30482cb15d2023c07986110a5a1d9c3b580ac811f0264008808f0a3d029e06d81b7006a05740a8802502ae007c11780f30a5a029c0bd87990ede02b686b810a814f090411f85c901320044237808f0859016602c8e93045e08fc0ab801f01b606dc01a812501e605740a880250c22141c05384df0121029e29686110f220f9c085846f040d01660ab81c1006a0c1c1658151003e0164079876b0c2216e429690d7021602bc0f282d90f461bfc26f868b017e18ac072405982ae070401a83070596054400f8611228e03cc29682d90a0e079405780cf1a86043a01ac0db0caa055c00f8611062e00d4186830b045e090416582d501e614b402c817b0f2a2ba43b340598b92026402c8189085a307c9c58a0e806b036c0db8035035633b4285403581b606dc012831702ee029c402810d015a00ac01a410d804e00d2053c0db0caa055c00f8317014e172404c8059031210b4214810906fa283c1f38161045e03cc66487950eaa0562053c32101b606dc0ab801f0c22054c053810d022220d45b8410d81b6055c0a981b7003e18441bf84df021905660e58090814f036c0db81b502f200940ab801f062e2ef4676834505ea0b2c2fe860702b20a9c07981cf014e22f41d3836f15d2163c559819882f7063c0854179835e036a0bbc0db035e182406d81b7062e2ef206dc0f301b605b40bc80d301b2020c08583ed02ae007c2968611062e05dc165887d06161dbc19087d71fb9036e0bc809f0cfe048406d417981b2055c00f861101a605440e080f30a5a13d4041862b059a453486a417782160fb40b340db835a027c06d836306b611b44874157838218540798157006e042c1f684e10f8e1dbc98880d2819b026c0aa809582261f940e0408782ae007c0e080870e4e1c0411a8082810f021c33f86550226026418e81570b9209ac02c834f019a0252039c1050b6e01cc09fc0f71372026a082c1b70b0606dc082813e82eb18441484173896a13dc20840cb89f613cc065416d89ba138408041678c521f52096c2a70259058618b816081d31394074416582ce003c0b24167821613bc07b4165812213b407b41639bbe088c7894097859e0b3404b416185aa0e92086cc110219007e00f8bf282bf007c4cb4155803e06320a9c01f16f5052600f8916827f007c2be412f803e2322095c01f257d049600f8ba88243007c47d411f803e2cda089c01f1711044600f8b96821f007c57a410d803e2db2085c01f1765040600f8ba081ef007c4f940f3803e2ffa076c01f15c9039600f8b0081bf007c51640d9803e2f9206ac01f1719034e00f8c04819f007c5db40cb803e2fa205fc01f17a102f600f8b3e8137007c5b04097803e2b4a048c01f1799007600f808d003a2ea2046c01f2075022e00f809106ae2fca01bc01f006d020e00f8b2680ff007c52f407583922faa030cba709ce2f5202ec7f1019500fe1058b288077076c1098c95267d00ce52b82b7170100b65a8832f1625007e01d8097007e007c08586370732003c0b081e500ba018404580d90c6a21443d8870100fe017c0b280330a7623144dd802c80c3007c01d800f02c2079401f810b00c2003404d40618c4600ec007803f07f2191405e405d803e00fc08586370b3a251c28080f6807718dc0e0801f007e00ec02e85c71c3a07944a0810b033a)))) (q (q (ReplayFast.packedGroup 6 0x19ec02f831b1a162a74032806112820454025407980120034032867b013e207403089410115003604a806500c201e44bb8981001a26240f680ef1325003603c8061128201940588929183200340f483808163002401880010c9201b433d8fbe80f3002404a8061000200c4324806d00ca19ec03c875b0e1202c457f8115027249d45898ad11f7e0032058c00900ca01e43ad870927460004018864900da018433d80b101763efc52040bb87ea0192058c06500f20b340588115004502c603280790eb61c240308235177d01e6030894100f202c45dd800900c22efc69380650c2a00042559323179d02c690f806480f3002400080310c9201b433d8fbf00c22504032800d016201e490f8a4081630194030921f168901e603281e9012a170c0308078812b01844a08065172a25b408a91a500ca2bcc4b68061172a0454945409380ca0184049404180820022027c0090b6e010600080310c920252011c0090eb61c2403282dd0da61d443858001095604d40a68022806300c40308583016200240188061024e010479e8123094e013a058c03100c2049c3468f008083002400080410062018409383c30782379c7a3822b04463ccc9068006809f05ac7a24041987e0022018c00900c206dc4a08065000212ac0188bbb12ee2f3c57f82cd187e1a345e184f7026a144c7cc87791b6e01ac6b3870f1f263e742b780228063013c020800900621d7a020c009187e013c33d81b7013e01942d080a7022a010457981391625029e4a782ef131d013e004804f187e1762045c59b1301013e0278999009e01840db8bcf001201940308941000212ac08a8b170d9e052c03280611282298c02dc13515a9013e00480a70cf60c6c61f811b000e1a3400083d9016202dc02d8061009e0a5c17283f2809f002405380b1016e00041ec867b063630fc08d80bb049a1a341e683c1036e018406492011b82013c49884fb1b11013e0db804f0a02022c6c440c9801219ec18d811b000e00041ec8217035a019451c83591bc20a4c01681ed1fde3fc47b880e5026615fc75d40bb836606dc032806103f228e41ac82c500d6047450881ed00822a6205cca9d009502de2d080088163002405385a100ca164403081b7128226cc56c8988814f00240538203006201840db894100ca185400084ab016e2eec05893bf26461df4581870d059a008a058c1b71eda02c205bc061036e250403280b714c600240188f6d00ca253c03081b7128218544cc854f130102de032895b00822b42053c007001220840db80650a02029c9b580b709e62d2a05bc061128201942798a631775029e84e909f0ace2ff44c7881d17ba2c6c5998b5880b7002418d81b70cf6016c7a4800107a600c440689350ebe032202dc00900020f4c018805b00c20a940d681b721da1a341dd83d5187e0c6c032867b013e04dc2ec917303f602dc08d8d8901fa0faa02dc00900020f4c40681b707aa30fc18d867b126a02e47a4805f026e10840c480a7030e016a05cc00900020f4c40681ad036e43b418d867b126a17f434683c7077630fc0638465088a112c05d830b01720624053821101fa00c41f5824320823b8c53d8af08177002400083d307aa30fc0d68c51025a202a05cc009063619ec499836504e2032205bc5d90a024dac7fb909f03da01d2058c00900c225040328615000212ac5dd932312f501960328a91001202dc3098abb0b7624f40918aab00c2250456184f70f8e1d8c5364065801202c433d81231556027c49e8a7714da30ec561405f801219ec02f80648163018454f89b7016224f205bc061153d02c605c8a6c815b205410580b6814f01843a3407780ee2aaa051c0690a5202941148f16810b028c0428162813b0024000864906c2287c3a28256812b0024036835d1afd01be030858280db0024030800109921404036812700de219c36a84fb0fb901be004806d0bee203400084c907aa1a1c53a911b147d01b603688ef220501b600485f7101a03c436b800900021324280886706aa01bc1f384a700d9018600484c7000101060048135059a0004255804080bb002404a80610176029c4d289410b22026c2ca809d015a16dc331866b0b8e43f432682c3095617f42fc80b10cb2463c3e3855d0e562d6c3ac837d238e0172056c0090b22025403080bb0136165404e80a71282032c2fc8651019a15841be839d079e02b46ed822704520a6c71c40cd928202c60f280b08197156c2ac81e506fa02b606580ad16e1032e25d8a4a817b045458b80dc817716440308941012a025c04e80a703da02c60568b71171648fc57140ad8d2a2f3c0b98afe814f2a14561817314d9027604e8bbe80c3002404a859100c2026c263894c80c300242ca8593001e2fd465f8b7d15622e9c0308173096a1854192830281372ff45c081731635025e00486330c9a198c4a6853721d20ed42c581cd258102565558b7917ce2c2c1668329026a02ec1138ac4811f3e7484f84a32135023600388b3236a128c4a2408b8ce22672043cb0709ee2c7a041c4f3095a335484f407f848a2b8a039c67120a501666fd84a51c91013e1ff8310804b391c7f682252095007e2ca895c803b0fac5ef8295160d00465ba8adb01822dda004c00900220074043812103e50076095807f011e070403f801d09f6034a00ec0b122a603cc6e5810a8023) (q (ReplayFast.packedGroup 6 0x173c05b802d01822c8202bc4a51f3900fe07280e9080900f60ed81f5013e037c02786630cca0eac06d402b815600ac0f6803c805702ac015803d811600f4589402b98fe2b642958ab68037006c02e920d000e00fc5fe401b80ba2ff402b80c70056029402886630bf2006c2ac855b186647fc2ec80fc803700ac05286650cc6006c09881128057044c02b80c700da4144109802b07624b3473d406d80ae0a9c063821300560774154889302063a4c1d892cd016e01b48438f9d094a426a036c07515862d8c6f18e2c80af08540894055800e020402b856f1f79006e0fc80fb0035013602680ef00250136006804d0a1e01b2026d04d01ae2f9c02688cd056a01b421a84ff00aa118a036c50121050036006805d80c602c201cc15b23fe3932006c00d212e447c035810f010e426c02e903f0072092c84585af180100e60069097223e01ac043810f2136017481f80390496422c3ae82950b5e2c82032c0b700e901768288893000e056c7088221008e075484c80b703f900e60069097021e426c03285cf00d900361f58039213200345358b2d0192056c6148e10801b13c408888b3001a32545b7400da13600e484c80b7001a16dc331866b009e01d42fe8c9516b62ca4837828300b9003600688932136045402785fd192a47fc8378e9300ea3fd40f6805c822b1994449800d071e451406d411189e200e484c80f90222034c5b7811381122ca2088c3b1016e0f144888abc807300e42ec909b0aca159c84091d1000d00e606380e9042a00e4828409b81362f72087c06b1acd0436843867120d5026e04d898e8217028c293405d9ae201ba01bc3b1186600da000c00100b9026e000809a80ff000403f401f8002007a008c001002100ce00080328013045c0044071800201c2082c0011ead040e0008e948203000448f40f780021aea079c001159103c600089d681df00041d140ed800228ea074c00112b10396000927681bf2eb400440dd8002283206cc0011b590356000891881a7000467640d180022572067c00112a103360008102819700044fd40c980024a8a05fd2eb001102ee6cd80088173194c00440b1929a0022053c4c90011029687e8008814719e4004409f8c66002204ec4c7001102560008ad6812700045b8409180020cfa045c00116f9021e00082c6810b00040e1407d8002259203cc001150101be0008a8680db00045c240698002257a032c0011701018e2cf800880c30004571405f80020b0a029c64d001101463288008809f193c004404d80022de2025c001170501060008a72807b18540b8402f800233a2013c0010231006600486791072149a009c0090096004c7f980190b42014a00cd0930002004c7f98227045208748278e4b2592001a009c0090032167c4a6909300260f0c725822b0446413c6a48006802700242cf80970026092495940138012167c04b89112402424c319801300fa35d4003858b044618140318e4a8033006400490930b42012c053893c8033002400085910f36004c0d091ff000e088482792a324ee256484a86bb0a12159c47680872121004e004804b127a018402f824d062a004c2d0801903da3fcc89781fd008e00bc02680511c963b8405f87be8033012c4c440138026009c00c909300c20c541878893000e088410e904f23e23fca00cd0930032012c3038041139a00f2013c0270011004e0048013004f1ffc02740138002009c109806105aa004c02580410f920c3c465823f058e44040be40618002012c0818e3280bf012c020404f80964dac048404b809e012c725404f801200040708cdb041e0ffc8808f411f2a3fcc00a8143211e13241ec8f572126475c10e8006809700040258f571476413c0349383044a1d147f9404b80121324847804b1e8204f47ca814519b6392a025c1470286392c1078f948083000448f8e30806300ac63a82411d25008e00082ec8037000474a8190801b00040fc80fb1d2a0b0c7f2400b80022a12001c1bf00030024032800b059a000c03081231282003400084ab0b0602147e8848b00462452005c079010a002c02f400380f2017c04280030017003402540038012000400183d5010a083c3438061001a049c03282cd0036160c00580410062103c20681e71e1204d448a40318012048c006806500c227541b3896c803700240188001010a01840918941001a192403680650b06006c3ef80b880370194030923f23ed000e027808b010a0024001800d024601844a080010956025400d80d080070034001860903b6395c0378092812b01840068583001200c4006812300c2049c000864900ca12ac66391830eb6256c3698709013a053c294822902d1024e004803100c2003409380010c9246040518529014a3792001c0090246003400080310c9201b43218a1f0005022e1b08030810b002409180611776003403289df12ee1c8c57f404f801200c40068061024e00043248583010a07940048061001a160c091894100ca013c54640798012048c006806500c2279c4c083671615017e0048123001a0194030899913ea0d9c594404b938a06c44a740418b8a0102006c0090246002418d800100621924036806500c219ec4a0800d1a16027c02f8a9d0096024c4198b4480970024006805f0cf6027c03c804b129e256c4c98929116a2662025c009000200c4324806d001a) (ReplayFast.packedGroup 5 0x29402883e3009a198c2fc886b093e09242ec80fd00661404829400f802e003c00281f900be006c00e891b1fee3f84035810f00660854788401d81e22c4c8c9808a802f001402f80f9002e0ec48bd918f078a28e200bc45508a6034c07c800500be005c05b80a500a2198c2fc85590772202a00bc00d000a006c0fc811d1422032c75783290a1e41c2007c00503f200342878eaf093e3fc2002c005001e005c00e80c501d204ec51c880b016e480200ec01d002e0684007800500ba4aa4922802901fe030c07283b10f921784003810700aa033a00ed247002f003c02e8005002e034c628800702b600c41d88059043e39ea00bc02d001e01740028021005600dc1d88029002e00f405180b9009e02dc2fe891102520d1c6f080cd1d2628e407380a9003900f6076802100ba00ac1d8800f000a00c64058a39016e2442015c021016a03140428453088e042a010c00f000a001c00d803d004200c45b7802b00b100c6010800500ba00440078501062a085c051804f0bfa3a4c05f800504ce28e2015c01b0102087c0394021800a01740088007001e006c07280e901ce254c74985fd009e028c006850900b2014410d80b7023a09b400ec0e901ca003c10b8005000e017400d895300423a4c30485fd05a6013c33180a301e60284284806724f201c4056400f80ba001400780e501d2038c07b89530d0e083c00e80111d2617f4169804f00a203cc05b8e64803b1a1c00780e301d2017461983c5077e029402b80f28023001c00d803f0079003e03283d707a2003c00880bb0b92067c8dc84248023003c051850d00ca0f5c1e883c5016e0ffc3438e9b04ee397429380e103160074008820f007900460098005000e006c01585811cf2375c22e80110e9100ae002800700ba006c11f80cf0bca03440f68532803b034c47b401180860cac1988094801f019405b8591000a001c02e801b001e25040088d350055004603283d107ae00c4032800f001a0f1405b800500ba15ac016850101062aac008808d003900b602e85d8801f003403283d1078a0ffc06c805d000a003c24a849d009a2254022833301221764016406587fe00148c740578172003402885f90bf6029433181e500ba006c1ed855905c2125495d85d91222480462284fd076247e4062813b011e01d43ae809919a900fe067820b00fd00f6837906b094a3e3a018c5c90859001601e81db007e00c404f80df009e00140fb4031807a00fc0ed807b0036084c64a91ff01f249ec966801503ee00c40528065005a426c7fa805720dd019600d90871fe241ac02bc75d03da02dc068402d8036015c3ae802d1fda07b4032402d819e))) (q (ReplayFast.packedGroup 4 0x2246f5803b14f100560048005013a250400a886317890056166800f000618bc1058089069a48348ff803b0646016c73040139322022464a920d23fe00ec06680248023253c002809d15fe12ac538800b9ed21a5405e875b044a02ba003c20b0652002c003400f801203b400283d9001e00541098047231d003e002800922020f641e180b3016a08542f080fd013500360fc888302023f82005cc95241a47fc0124003800600260538005800a003405c80b703f200241eb83bd00160174008803914723fc496684a51cc100360058009000a003400780b7077a0f5c0fc80111fe2129424f8e6101d63fda008c9390091003e006805d0012029402886650bfa003c1d4849f0026001c00b8449004e43b40d281a90021005e005805d000a03d4019905280270034007849f094a017410a92cd00d63e62007c0510bfa0294332866300ba001400d80130066003c10a8213192a03e493d8b5b00d63ad408690a5003e4212007c013000e003c1109084801f002c00780088027002c02e8009209a03e4007c3bf1015002e002805e80130174002801b00be002405c8591016e07e4007801d12363f84019800b01aa170400c8a14801736143bf90cd00260184141800a80270adc6688a14801f028c27885268013004c00b800500be003400780b70012) (q (ReplayFast.packedGroup 3 0x3e0403480170112082c01d80cd05cd001e00480130032001404e800b001e001c4b98a9b02e60052007c005013a2bfa003c009001e004c00c80070021002e00480130032002c00d893d052a004200dcfa70411002e004800f00260064002809d1282002c49e82090eee1d4c8d28109005e3622005c0050956002c4a74019800a02744a08bbb0032252403b801b0b5600d200ccaab10c62602009c009001e000c00c84fb0036004c4a4401b800a02745558bbb1282218c587401989ee0046002809d0022024c030801780de01f41668631026a461c38682eb0416012a008c009000a02744a0800f0006004400980151572) (ReplayFast.packedGroup 2 0x8c34680090006001404f806300a6002c04b80ed0cca198c40581db01b600340008105000d002e3438cdb01b9001e728880b20aa08943a28ff8800b000c0048005013a004c00c800701260184005893d00f201bc0448c3b00760102005c061059a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35028 : (runProg 6 (evenMask 217) (s35028,get4 s35028 0) p35028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h45 h56 h64 h76 h80 h84 h90 h91 h100 h107 h109 h110 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s35028 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4032 u76 76),Z7561,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5201 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1924,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z6760,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R Z7750 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,(R Z5347 u90 90),Z1128,Z1128⟩,⟨Z2151,Z6118,Z2151,Z2151⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5471 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6398,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z683,(R (R (R Z4886 u56 56) u76 76) u120 120),Z683,Z683⟩,⟨(R Z1734 u36 36),(R (R Z5644 u56 56) u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2658,(R Z6566 u28 28),Z2658,Z2658⟩,⟨Z3776,(R Z7228 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u117 117),(R Z7595 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z977 20),(R Z5231 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1966,Z5974,Z1966,Z1966⟩,⟨(R u57 Z3020 57),Z6807,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R (R Z4459 u56 56) u120 120),(R Z7768 u28 28),Z297⟩,⟨(R u71 Z1167 71),(R Z5380 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2195 43),Z6180,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3353,Z6909,Z3353,Z3353⟩⟩,⟨⟨Z484,(R Z4774 u76 76),Z484,Z484⟩,⟨Z1553,(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),Z1553,Z1553⟩,⟨(R u80 Z2498 80),Z6432,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3611,Z7093,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),Z4931,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨(R u100 Z2706 100),Z6644,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3830,Z7261,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R Z7649 u28 28),(R u1 Z45 1)⟩,⟨Z1054,(R (R Z5274 u56 56) u120 120),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z6008,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3106,Z6836,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4580 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2268 u36 36),Z6240,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3415,Z6960,Z3415,Z3415⟩⟩,⟨⟨Z548,(R (R (R Z4798 u76 76) u90 90) u127 127),Z548,Z548⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5541 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2564,Z6480,Z2564,Z2564⟩,⟨Z3651,(R Z7132 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u80 Z808 80),(R Z4956 u91 91),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1852 100),Z5777,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u62 Z2790 62),Z6704,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,(R Z7333 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4308 u90 90),Z7720,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1105,Z1105⟩,⟨(R Z2054 u56 56),Z6050,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3200 126),Z6866,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4699 u56 56) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1353,(R (R Z5439 u91 91) u117 117),Z1353,Z1353⟩,⟨(R u62 (R u45 Z2356 45) 62),Z6352,(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,⟨Z3454,(R Z6996 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z637,(R (R Z4834 u76 76) u117 117),Z637,Z637⟩,⟨(R u80 Z1649 80),(R (R Z5584 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2612,Z6526,Z2612,Z2612⟩,⟨Z3719,Z7175,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z856 65),Z5019,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1868 100),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6735,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z3976 u76 76),(R Z7512 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7581,(R u1 Z16 1)⟩,⟨(R u20 Z924 20),(R (R Z5207 u90 90) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1931,Z5898,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6770,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z269,Z4379,(R Z7754 u28 28),Z269⟩,⟨(R u7 Z1137 7),(R Z5363 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u41 41),Z6128,(R Z2161 u41 41),(R Z2161 u41 41)⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨Z440,(R (R Z4736 u76 76) u91 91),Z440,Z440⟩,⟨Z1495,(R (R Z5490 u91 91) u117 117),Z1495,Z1495⟩,⟨(R (R Z2452 u107 107) u127 127),Z6406,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3570,Z7048,Z3570,Z3570⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u100 Z1740 100),(R (R Z5650 u56 56) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2662,Z6580,Z2662,Z2662⟩,⟨Z3783,Z7244,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4192 u90 90),Z7616,(R u65 Z32 65)⟩,⟨(R u20 Z986 20),(R Z5243 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1974 u110 110),Z5980,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6814,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4515,Z7822,(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 (R Z2212 u41 41) 43),Z6192,(R u43 (R Z2212 u41 41) 43),(R u43 (R Z2212 u41 41) 43)⟩,⟨Z3373,Z6918,Z3373,Z3373⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4781 u56 56) u76 76) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1560,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z1560,Z1560⟩,⟨Z2507,Z6442,Z2507,Z2507⟩,⟨Z3616,Z7104,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4937 u90 90) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5742 u127 127),Z1765,Z1765⟩,⟨Z2725,Z6660,Z2725,Z2725⟩,⟨Z3839,Z7278,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4256 u90 90) u91 91),Z7685,(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),(R (R Z5295 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2012 71),Z6016,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3117,(R Z6841 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z333 71),(R Z4658 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5424 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u100 Z2285 100),Z6252,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3425,Z6969,Z3425,Z3425⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z4806 u76 76) u91 91),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨Z2582,(R Z6496 u28 28),Z2582,Z2582⟩,⟨Z3689,(R Z7136 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),Z4974,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1856 100),(R Z5784 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u126 Z2818 126),Z6717,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,(R Z7359 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,(R Z4325 u91 91),Z7732,Z141⟩,⟨Z1112,(R (R Z5321 u90 90) u91 91),Z1112,Z1112⟩,⟨(R u100 Z2061 100),Z6060,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3206 126),Z6870,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4707 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1364 u28 28),(R Z5454 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2364 62),Z6360,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3505,Z7010,Z3505,Z3505⟩⟩,⟨⟨(R Z650 u109 109),(R Z4852 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5604 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6536 u28 28),Z2623,Z2623⟩,⟨Z3735,Z7186,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z875 20),Z5040,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u45 Z1873 45),(R Z5852 u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u57 Z2946 57),Z6739,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3990 u76 76) u91 91),Z7520,(R (R Z3990 u76 76) u91 91),(R (R Z3990 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4060 u90 90),Z7587,(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z5216 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1945,Z5918,Z1945,Z1945⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6793,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z288,Z4399,(R Z7760 u28 28),Z288⟩,⟨(R u7 Z1145 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6144,Z2171,Z2171⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨Z453,(R Z4746 u76 76),Z453,Z453⟩,⟨Z1499,(R (R Z5495 u91 91) u117 117),Z1499,Z1499⟩,⟨(R Z2475 u64 64),Z6414,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3579,(R Z7058 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4897 u76 76) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5711,Z1746,Z1746⟩,⟨Z2666,Z6598,Z2666,Z2666⟩,⟨Z3801,(R Z7249 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,Z7624,(R u1 Z36 1)⟩,⟨Z1032,Z5261,Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R Z5990 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6818,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4544 u56 56) u120 120),Z7840,(R u71 Z320 71)⟩,⟨(R u20 Z1183 20),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u43 Z2246 43),Z6204,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3380,Z6923,Z3380,Z3380⟩⟩,⟨⟨(R u43 Z497 43),(R (R Z4788 u76 76) u90 90),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1572,Z5515,Z1572,Z1572⟩,⟨(R u57 Z2521 57),Z6450,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3633,Z7114,Z3633,Z3633⟩⟩,⟨⟨(R u80 Z794 80),(R Z4946 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1817 u107 107),(R (R Z5749 u117 117) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2740 u61 61),Z6680,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3859,Z7288,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4286 u90 90),(R Z7693 u28 28),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5300 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6024,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3121,(R Z6846 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4663 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u45 Z2304 45),Z6268,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3437,(R Z6982 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z599,(R (R (R Z4812 u76 76) u91 91) u127 127),Z599,Z599⟩,⟨(R u80 Z1635 80),(R (R Z5574 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2598,Z6508,Z2598,Z2598⟩,⟨Z3707,Z7155,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z830 1),Z5005,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u100 Z1860 100),(R Z5788 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2842,Z6722,Z2842,Z2842⟩,⟨Z3881,Z7490,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,(R Z4331 u91 91),(R Z7738 u28 28),Z194⟩,⟨Z1118,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1118,Z1118⟩,⟨(R u100 Z2074 100),Z6080,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3231,Z6879,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5460 u91 91) u117 117),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3519,Z7023,Z3519,Z3519⟩⟩,⟨⟨Z659,(R Z4862 u76 76),Z659,Z659⟩,⟨(R u65 Z1692 65),(R (R Z5614 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z6548 u28 28),Z2635,Z2635⟩,⟨Z3741,(R Z7205 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z882,(R (R (R Z5051 u56 56) u117 117) u120 120),Z882,Z882⟩,⟨(R u45 Z1888 45),(R (R Z5859 u117 117) u127 127),(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R u121 Z2951 121),Z6748,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4008 u76 76),(R Z7524 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4082,(R Z7591 u28 28),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R (R Z5221 u91 91) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1954,Z5956,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6799,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4409 u56 56) u120 120),(R Z7764 u28 28),Z293⟩,⟨(R u71 Z1158 71),(R Z5376 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2186,Z6164,Z2186,Z2186⟩,⟨Z3339,Z6903,Z3339,Z3339⟩⟩,⟨⟨Z460,(R (R Z4750 u76 76) u127 127),Z460,Z460⟩,⟨(R u126 Z1541 126),(R (R Z5499 u91 91) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2487 80),Z6424,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3596,(R Z7085 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u100 Z1752 100),Z5732,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u20 Z2681 20),Z6622,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3808,(R Z7254 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,Z7631,(R u1 Z40 1)⟩,⟨Z1046,Z5266,Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6000,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3092 u64 64),(R Z6829 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4570,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R (R Z5411 u90 90) u127 127),Z1196,Z1196⟩,⟨Z2254,Z6218,Z2254,Z2254⟩,⟨Z3386,Z6931,Z3386,Z3386⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4794 u76 76) u90 90),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1579,Z5537,Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6464,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7128 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u80 Z804 80),(R Z4950 u90 90),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1848 100),Z5768,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 Z2777 62),Z6690,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,Z7316,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4300 u90 90) u117 117),Z7709,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1088,Z1088⟩,⟨Z2024,Z6032,Z2024,Z2024⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6852,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4672 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5433 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u45 Z2319 45) u61 61),Z6284,(R (R u45 Z2319 45) u61 61),(R (R u45 Z2319 45) u61 61)⟩,⟨Z3446,Z6990,Z3446,Z3446⟩⟩,⟨⟨Z620,(R (R Z4822 u76 76) u117 117),Z620,Z620⟩,⟨(R u80 Z1640 80),(R (R Z5578 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2607,Z6516,Z2607,Z2607⟩,⟨Z3713,Z7163,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1864 100),(R Z5842 u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6728,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3886,Z7499,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4350 u91 91),(R Z7743 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R (R Z5339 u90 90) u127 127),Z1124,Z1124⟩,⟨(R (R Z2131 u107 107) u109 109),Z6100,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3302 126),Z6884,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4723 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5467 u91 91),Z1447,Z1447⟩,⟨Z2411,Z6384,Z2411,Z2411⟩,⟨Z3531,Z7039,Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4866 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5635 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,(R Z6558 u28 28),Z2649,Z2649⟩,⟨Z3760,Z7223,Z3760,Z3760⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5194 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2955 121),Z6753,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4012 u76 76),(R Z7529 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4034 u76 76) u117 117),Z7566,(R u1 Z6 1)⟩,⟨Z917,(R (R Z5204 u90 90) u117 117),Z917,Z917⟩,⟨Z1925,(R (R Z5871 u117 117) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2960 121),Z6761,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,(R (R (R Z4360 u56 56) u91 91) u120 120),(R Z7751 u28 28),Z247⟩,⟨Z1129,(R (R Z5348 u90 90) u117 117),Z1129,Z1129⟩,⟨Z2154,Z6120,Z2154,Z2154⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5472 u91 91) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6400,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3566,Z7044,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4888 u76 76) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1735 u36 36),(R Z5646 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2659,(R Z6568 u28 28),Z2659,Z2659⟩,⟨Z3778,Z7234,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4111 u56 56) u120 120),(R Z7596 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z980 20),(R (R Z5232 u56 56) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6808 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z298,(R (R Z4460 u56 56) u120 120),Z7778,Z298⟩,⟨(R u71 Z1169 71),(R (R Z5381 u90 90) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2196 43),Z6182,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3355,Z6911,Z3355,Z3355⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4777 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,(R (R Z5504 u91 91) u117 117),Z1554,Z1554⟩,⟨(R u80 Z2499 80),Z6434,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3613,Z7096,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z4933 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R Z5737 u127 127),Z1757,Z1757⟩,⟨(R (R Z2714 u84 84) u120 120),Z6646,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3833,Z7262,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4252 u127 127),(R Z7650 u28 28),(R u65 Z62 65)⟩,⟨Z1070,(R Z5276 u127 127),Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z6010,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3107,Z6837,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z330 71),(R Z4586 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u100 Z2279 100),Z6244,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3417,(R Z6961 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z550,(R (R Z4799 u76 76) u91 91),Z550,Z550⟩,⟨(R Z1603 u127 127),(R Z5547 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2573,Z6484,Z2573,Z2573⟩,⟨Z3663,(R Z7133 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4959 u91 91),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1853 100),(R (R Z5780 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u62 Z2792 62),Z6708,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3874,Z7337,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4314 u91 91),Z7723,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R Z5312 u127 127),Z1106,Z1106⟩,⟨(R (R Z2055 u36 36) u56 56),Z6052,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 Z3201 126),Z6867,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4700 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1358,Z1358⟩,⟨(R u62 (R u45 Z2358 45) 62),Z6354,(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,⟨Z3456,(R Z6998 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z646,(R (R (R Z4835 u56 56) u76 76) u120 120),Z646,Z646⟩,⟨(R u80 Z1652 80),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2613,Z6528,Z2613,Z2613⟩,⟨Z3722,(R Z7178 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z859,(R Z5020 u127 127),Z859,Z859⟩,⟨(R u100 Z1869 100),(R Z5848 u117 117),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6736,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z3984 u76 76),Z7515,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4040 u56 56) u76 76) u120 120),Z7584,(R u1 Z17 1)⟩,⟨(R u20 Z926 20),(R Z5208 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1935,Z5902,Z1935,Z1935⟩,⟨(R u121 Z2964 121),Z6772,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z270,Z4380,(R Z7755 u28 28),Z270⟩,⟨(R u7 Z1139 7),(R Z5366 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2162,(R Z6130 u28 28),Z2162,Z2162⟩,⟨Z3323,Z6894,Z3323,Z3323⟩⟩,⟨⟨Z443,(R Z4741 u76 76),Z443,Z443⟩,⟨Z1496,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1496,Z1496⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6408,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3572,Z7049,Z3572,Z3572⟩⟩,⟨⟨Z705,(R (R Z4893 u76 76) u127 127),Z705,Z705⟩,⟨(R u100 Z1741 100),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2663,Z6584,Z2663,Z2663⟩,⟨Z3784,Z7245,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4197,Z7619,(R u65 Z33 65)⟩,⟨(R u20 Z989 20),(R (R Z5244 u56 56) u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1975 u110 110),Z5984,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3031 57),Z6815,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4528,Z7824,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6194 u28 28),Z2242,Z2242⟩,⟨Z3375,Z6919,Z3375,Z3375⟩⟩,⟨⟨(R Z491 u90 90),(R Z4782 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1563,(R (R Z5508 u91 91) u127 127),Z1563,Z1563⟩,⟨(R u57 Z2509 57),Z6444,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7105,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R Z4941 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1779 43),(R (R Z5744 u56 56) u120 120),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩,⟨Z3841,Z7279,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4260 u90 90),(R Z7688 u28 28),(R u65 Z66 65)⟩,⟨(R Z1075 u117 117),Z5296,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2013 71),Z6018,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3118,(R Z6843 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z334,(R Z4660 u117 117),Z334,Z334⟩,⟨Z1235,(R Z5425 u91 91),Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6256 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3427,(R Z6972 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4807 u76 76) u91 91),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5569 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2584,Z6500,Z2584,Z2584⟩,⟨Z3690,Z7141,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4976 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1857 100),(R (R Z5785 u117 117) u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6718,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3878,(R Z7360 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4327 u91 91),(R Z7734 u28 28),(R u20 Z155 20)⟩,⟨Z1113,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1113,Z1113⟩,⟨(R u100 Z2067 100),(R Z6062 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3208 126),Z6874,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R Z5457 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2365 62),(R Z6362 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3509,Z7016,Z3509,Z3509⟩⟩,⟨⟨(R Z651 u109 109),(R Z4853 u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5605 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z6538 u28 28),Z2625,Z2625⟩,⟨Z3737,Z7202,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5044 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u45 Z1876 45),(R (R Z5854 u56 56) u120 120),(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R (R u57 (R Z2948 u41 41) 57) u61 61),Z6742,(R (R u57 (R Z2948 u41 41) 57) u61 61),(R (R u57 (R Z2948 u41 41) 57) u61 61)⟩,⟨(R (R Z3992 u76 76) u91 91),Z7521,(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4064 u91 91),(R Z7588 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5218 u91 91) u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1948,Z5930,Z1948,Z1948⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6794,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z289,Z4402,(R Z7761 u28 28),Z289⟩,⟨(R u7 Z1146 7),(R Z5371 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z6148,Z2177,Z2177⟩,⟨Z3331,Z6898,Z3331,Z3331⟩⟩,⟨⟨Z454,(R (R Z4747 u76 76) u117 117),Z454,Z454⟩,⟨(R u126 Z1530 126),(R (R (R Z5496 u56 56) u91 91) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6416,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3589,Z7082,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1749 100),(R Z5713 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2668,Z6600,Z2668,Z2668⟩,⟨Z3803,(R Z7250 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4216,Z7627,(R u1 Z37 1)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R Z5992 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),Z6820,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4546,Z7841,(R u71 Z321 71)⟩,⟨Z1184,(R Z5406 u90 90),Z1184,Z1184⟩,⟨(R u43 Z2248 43),Z6208,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨(R u43 Z500 43),(R (R Z4789 u76 76) u90 90),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1574,Z5516,Z1574,Z1574⟩,⟨(R u57 Z2522 57),Z6452,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3635,(R Z7118 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z798 80),(R Z4947 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1845 100),(R (R Z5750 u56 56) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2741 u61 61),Z6682,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3860,Z7290,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4288 u90 90),(R Z7694 u28 28),(R u65 Z70 65)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6026,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3123,(R Z6847 u28 28),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4664 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5429 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u45 Z2310 45),Z6272,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3439,Z6986,Z3439,Z3439⟩⟩,⟨⟨(R u45 Z606 45),(R Z4813 u76 76),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1637,Z5575,Z1637,Z1637⟩,⟨Z2599,Z6510,Z2599,Z2599⟩,⟨Z3708,Z7156,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),Z5006,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1861 100),Z5838,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R Z2848 u56 56),Z6723,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3882,(R Z7491 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4332 u91 91),(R Z7739 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,(R Z5327 u90 90),Z1119,Z1119⟩,⟨(R Z2080 u120 120),Z6084,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6880,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4718 u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5461 u56 56) u91 91) u120 120),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u45 (R u43 Z2402 43) 45),Z6374,(R u45 (R u43 Z2402 43) 45),(R u45 (R u43 Z2402 43) 45)⟩,⟨Z3524,Z7024,Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4863 u76 76),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5616 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,(R Z6550 u28 28),Z2637,Z2637⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩,⟨⟨Z897,(R (R Z5054 u56 56) u120 120),Z897,Z897⟩,⟨Z1894,(R (R Z5860 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z6750,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4009 u76 76),(R Z7526 u28 28),(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R Z7592 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z973 20),Z5224,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6802,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4412 u56 56) u120 120),(R Z7765 u28 28),Z294⟩,⟨(R u71 Z1161 71),(R Z5377 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2187 u110 110),Z6168,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩,⟨⟨Z462,(R (R Z4768 u76 76) u90 90),Z462,Z462⟩,⟨(R u126 Z1542 126),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u80 Z2489 80),Z6426,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3606,Z7088,Z3606,Z3606⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4921 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u100 Z1753 100),Z5733,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2694,Z6632,Z2694,Z2694⟩,⟨Z3823,(R Z7255 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4240 u117 117),(R Z7633 u28 28),(R u1 Z41 1)⟩,⟨Z1047,(R Z5267 u127 127),Z1047,Z1047⟩,⟨(R u7 Z1992 7),Z6001,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6830,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4575 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2255,Z6224,Z2255,Z2255⟩,⟨Z3388,(R Z6949 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1581,(R Z5538 u117 117),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6468,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,(R Z7129 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4951 u90 90) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u100 Z1849 100),(R (R Z5771 u56 56) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u62 Z2780 62),Z6692,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3864,(R Z7322 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4303 u56 56) u90 90) u120 120),Z7715,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5308 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,Z6036,Z2030,Z2030⟩,⟨(R u126 Z3195 126),Z6857,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4683 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5436 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u45 (R Z2320 u41 41) 45) u61 61),Z6288,(R (R u45 (R Z2320 u41 41) 45) u61 61),(R (R u45 (R Z2320 u41 41) 45) u61 61)⟩,⟨Z3447,(R Z6992 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z626,(R (R (R Z4823 u56 56) u76 76) u120 120),Z626,Z626⟩,⟨(R u80 Z1642 80),(R Z5580 u127 127),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2608,Z6518,Z2608,Z2608⟩,⟨Z3715,Z7167,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1865 100),(R Z5843 u117 117),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6729,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z3915 u91 91),(R Z7502 u28 28),(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4354 u91 91) u117 117),(R Z7744 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,(R Z5341 u90 90),Z1125,Z1125⟩,⟨Z2136,Z6104,Z2136,Z2136⟩,⟨(R u126 Z3303 126),Z6885,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4724 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1459,(R Z5468 u91 91),Z1459,Z1459⟩,⟨(R u45 (R u43 Z2413 43) 45),Z6386,(R u45 (R u43 Z2413 43) 45),(R u45 (R u43 Z2413 43) 45)⟩,⟨Z3545,Z7040,Z3545,Z3545⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4867 u76 76) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),(R Z5637 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z6560 u28 28),Z2651,Z2651⟩,⟨Z3762,Z7224,Z3762,Z3762⟩⟩,⟨⟨(R Z913 u84 84),(R Z5195 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5866 u56 56) u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6754 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4022 u76 76),(R Z7530 u28 28),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4036 u76 76) u117 117),(R Z7568 u28 28),(R u1 Z11 1)⟩,⟨(R u20 Z919 20),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1927,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1927,Z1927⟩,⟨(R u121 Z2961 121),Z6762,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z267,(R Z4364 u91 91),(R Z7752 u28 28),Z267⟩,⟨(R u7 Z1132 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2157 u41 41),Z6124,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4734 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R Z5488 u91 91),Z1487,Z1487⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6402,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3568,Z7046,Z3568,Z3568⟩⟩,⟨⟨(R u80 Z690 80),(R Z4889 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R Z1738 u36 36),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2660,Z6572,Z2660,Z2660⟩,⟨Z3780,(R Z7238 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4112 u56 56) u120 120),Z7609,(R u65 Z30 65)⟩,⟨(R u20 Z982 20),(R Z5234 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1971 u110 110),Z5977,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3022 57),Z6809,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4464,Z7779,(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5397 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2198 43),Z6184,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3359,Z6912,Z3359,Z3359⟩⟩,⟨⟨(R Z488 u76 76),(R Z4778 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1556,(R (R (R Z5505 u91 91) u117 117) u127 127),Z1556,Z1556⟩,⟨(R u80 Z2500 80),Z6438,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3614,(R Z7097 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4934 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5739 u117 117),Z1758,Z1758⟩,⟨Z2722,Z6652,Z2722,Z2722⟩,⟨Z3835,Z7266,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4254 u90 90) u91 91),(R Z7651 u28 28),(R u65 Z63 65)⟩,⟨(R Z1072 u117 117),Z5292,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2007 71),Z6012,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3114,Z6838,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z331 71),Z4650,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5417 u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2280,Z6245,Z2280,Z2280⟩,⟨Z3420,Z6965,Z3420,Z3420⟩⟩,⟨⟨Z555,(R (R Z4800 u76 76) u91 91),Z555,Z555⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5548 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2576,Z6492,Z2576,Z2576⟩,⟨Z3675,(R Z7134 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1854 100),(R Z5782 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u126 Z2815 126),Z6712,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z7354 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4316 u91 91),Z7724,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5317 u90 90) u91 91),Z1108,Z1108⟩,⟨(R u100 Z2057 100),Z6056,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 Z3203 126),Z6868,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4704,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1360,(R Z5441 u91 91),Z1360,Z1360⟩,⟨(R u62 Z2360 62),Z6356,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3501,(R Z6999 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4837 u76 76) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1654,(R Z5586 u127 127),Z1654,Z1654⟩,⟨Z2619,Z6530,Z2619,Z2619⟩,⟨Z3729,Z7179,Z3729,Z3729⟩⟩,⟨⟨Z864,Z5036,Z864,Z864⟩,⟨(R u100 Z1870 100),(R (R Z5850 u56 56) u120 120),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2939 57),Z6737,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7518,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,Z7585,(R u1 Z18 1)⟩,⟨Z943,(R Z5211 u91 91),Z943,Z943⟩,⟨Z1937,Z5906,Z1937,Z1937⟩,⟨Z2965,Z6773,Z2965,Z2965⟩⟩,⟨⟨Z271,Z4384,(R Z7756 u28 28),Z271⟩,⟨(R u7 Z1141 7),(R Z5367 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z6132 u28 28),Z2164,Z2164⟩,⟨Z3325,Z6895,Z3325,Z3325⟩⟩,⟨⟨Z450,(R Z4744 u76 76),Z450,Z450⟩,⟨Z1497,(R Z5492 u91 91),Z1497,Z1497⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩,⟨Z3574,Z7050,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4894 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5652 u127 127),Z1743,Z1743⟩,⟨Z2664,Z6588,Z2664,Z2664⟩,⟨Z3786,Z7246,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,Z7620,(R u65 Z34 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5245,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1976 u110 110),Z5986,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6816,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4540 u117 117),Z7830,(R u71 Z318 71)⟩,⟨Z1177,(R Z5401 u90 90),Z1177,Z1177⟩,⟨(R u43 Z2243 43),(R Z6196 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3376,Z6920,Z3376,Z3376⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4783 u76 76) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1564,Z5511,Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z6446,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7107,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z787 80),(R Z4942 u90 90),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1788 u36 36),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2732,Z6668,Z2732,Z2732⟩,⟨Z3854,Z7283,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4274 u90 90),(R Z7690 u28 28),(R u65 Z67 65)⟩,⟨Z1076,(R Z5297 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3119,(R Z6844 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4661 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5426 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u45 Z2297 45),Z6260,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3428,Z6976,Z3428,Z3428⟩⟩,⟨⟨(R Z570 u28 28),(R (R (R Z4809 u76 76) u91 91) u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5571 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2585,Z6502,Z2585,Z2585⟩,⟨Z3691,Z7146,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z4978 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1858 100),(R (R Z5786 u56 56) u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2825,Z6719,Z2825,Z2825⟩,⟨Z3879,Z7367,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4328 u91 91),(R Z7736 u28 28),(R Z163 u36 36)⟩,⟨Z1114,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1114,Z1114⟩,⟨(R u100 Z2069 100),Z6068,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6875,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z387,(R (R (R Z4712 u56 56) u117 117) u120 120),Z387,Z387⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5458 u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2367 62),(R Z6364 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3515,Z7019,Z3515,Z3515⟩⟩,⟨⟨Z652,(R (R (R Z4856 u56 56) u76 76) u120 120),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5606,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,(R Z6542 u28 28),Z2630,Z2630⟩,⟨Z3738,Z7203,Z3738,Z3738⟩⟩,⟨⟨(R u20 Z879 20),(R Z5047 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u45 Z1879 45),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u121 Z2949 121),Z6744,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z3995 u76 76),(R Z7522 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R Z7589 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5219 u56 56) u91 91) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,Z5942,Z1951,Z1951⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6795,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z291,(R Z4406 u117 117),(R Z7762 u28 28),Z291⟩,⟨(R u7 Z1148 7),(R (R Z5372 u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u110 110),Z6160,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3333,Z6899,Z3333,Z3333⟩⟩,⟨⟨Z456,(R (R (R Z4748 u56 56) u76 76) u120 120),Z456,Z456⟩,⟨(R u126 Z1535 126),(R Z5497 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6418,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3591,Z7083,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1750 100),(R (R Z5714 u56 56) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u20 Z2670 20),Z6608,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3805,(R Z7252 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4226,Z7628,(R u1 Z38 1)⟩,⟨Z1041,(R Z5264 u117 117),Z1041,Z1041⟩,⟨(R u7 Z1986 7),Z5996,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6822,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4564,Z7849,(R u71 Z322 71)⟩,⟨(R u20 Z1187 20),(R (R Z5407 u90 90) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u43 Z2249 43),Z6212,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4792 u76 76) u90 90),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1577,(R Z5517 u117 117),Z1577,Z1577⟩,⟨(R u57 Z2524 57),(R Z6456 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3637,Z7124,Z3637,Z3637⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4948 u90 90) u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1846 100),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2744 u61 61),Z6684,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3861,Z7308,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4294 u90 90),(R Z7695 u28 28),(R u65 Z71 65)⟩,⟨Z1083,(R Z5302 u127 127),Z1083,Z1083⟩,⟨(R u71 Z2022 71),Z6028,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6849,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4665,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R (R Z5430 u91 91) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u45 (R Z2316 u41 41) 45) u61 61),Z6276,(R (R u45 (R Z2316 u41 41) 45) u61 61),(R (R u45 (R Z2316 u41 41) 45) u61 61)⟩,⟨Z3441,Z6988,Z3441,Z3441⟩⟩,⟨⟨(R u45 Z609 45),(R Z4815 u76 76),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u80 Z1638 80),(R Z5576 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2602,Z6512,Z2602,Z2602⟩,⟨Z3710,Z7158,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5009 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1862 100),(R (R Z5840 u56 56) u120 120),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2850 u56 56),Z6725,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3883,Z7494,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4342 u91 91),(R Z7740 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5336 u90 90) u117 117),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6092,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6881,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4720 u117 117) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5462 u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u45 Z2404 45),Z6376,(R u45 Z2404 45),(R u45 Z2404 45)⟩,⟨Z3527,Z7025,Z3527,Z3527⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4864 u76 76) u117 117),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1700 65),Z5632,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R Z6552 u28 28),Z2645,Z2645⟩,⟨Z3758,Z7216,Z3758,Z3758⟩⟩,⟨⟨Z909,(R (R (R Z5055 u56 56) u120 120) u127 127),Z909,Z909⟩,⟨Z1898,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1898,Z1898⟩,⟨(R u121 Z2953 121),Z6751,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4010 u76 76),(R Z7527 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R Z7593 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z974 20),Z5225,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1960,Z5964,Z1960,Z1960⟩,⟨Z3018,Z6804,Z3018,Z3018⟩⟩,⟨⟨Z295,Z4416,(R Z7766 u28 28),Z295⟩,⟨(R u71 Z1163 71),(R (R Z5378 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2188 u110 110),Z6172,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨Z464,(R (R Z4769 u76 76) u91 91),Z464,Z464⟩,⟨(R u126 Z1546 126),(R Z5501 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u80 Z2490 80),Z6428,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3609,Z7091,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4926,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u100 Z1754 100),(R Z5734 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2695 100),Z6636,(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3824,(R Z7256 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4243 u56 56) u120 120),Z7639,(R u1 Z42 1)⟩,⟨Z1049,Z5271,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6832,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4576 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R (R Z5413 u90 90) u117 117),Z1210,Z1210⟩,⟨Z2258,Z6228,Z2258,Z2258⟩,⟨Z3390,Z6953,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1600 u91 91),(R (R Z5539 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2560,Z6472,Z2560,Z2560⟩,⟨Z3645,(R Z7130 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4953 u91 91),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u100 Z1850 100),Z5772,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u62 Z2781 62),Z6694,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,Z7328,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7716,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5309 u117 117) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2052 u36 36),Z6040,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3197 126),Z6858,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4684 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z5437 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 (R u45 Z2351 45) 62),Z6292,(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,⟨Z3451,(R Z6993 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z628,(R (R Z4825 u76 76) u127 127),Z628,Z628⟩,⟨(R u80 Z1644 80),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2610,Z6522,Z2610,Z2610⟩,⟨Z3716,Z7168,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z851 65),(R Z5017 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1866 100),(R (R Z5844 u56 56) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6731,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R (R Z3962 u56 56) u120 120),Z7506,(R (R Z3962 u56 56) u120 120),(R (R Z3962 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4356 u91 91) u117 117),(R Z7745 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,(R Z5345 u90 90),Z1126,Z1126⟩,⟨Z2147,Z6108,Z2147,Z2147⟩,⟨(R u126 Z3306 126),Z6887,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4725 u56 56) u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5469 u91 91) u117 117),Z1461,Z1461⟩,⟨(R u45 Z2415 45),Z6392,(R u45 Z2415 45),(R u45 Z2415 45)⟩,⟨Z3550,Z7041,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z680 80),(R Z4883 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,(R (R Z5640 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2655,(R Z6562 u28 28),Z2655,Z2655⟩,⟨Z3763,Z7225,Z3763,Z3763⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5197 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2957 121),Z6755,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4026 u76 76),Z7535,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7578 u28 28),(R u1 Z15 1)⟩,⟨(R u20 Z921 20),(R Z5206 u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1928,Z5878,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6766,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,(R (R Z4366 u91 91) u127 127),(R Z7753 u28 28),Z268⟩,⟨(R u7 Z1135 7),(R (R Z5351 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2159 u41 41),Z6126,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨Z436,(R (R Z4735 u76 76) u90 90),Z436,Z436⟩,⟨Z1490,(R Z5489 u91 91),Z1490,Z1490⟩,⟨(R (R Z2451 u109 109) u127 127),Z6404,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3569,Z7047,Z3569,Z3569⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4890 u76 76) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u100 Z1739 100),(R (R Z5649 u117 117) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2661,Z6576,Z2661,Z2661⟩,⟨Z3782,Z7241,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4116,Z7615,(R u65 Z31 65)⟩,⟨(R u20 Z983 20),Z5241,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1972 u110 110),Z5978,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3029 57),Z6811,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4514,Z7791,(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5398 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2207 43),Z6188,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3372,Z6914,Z3372,Z3372⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4780 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1557,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1557,Z1557⟩,⟨(R Z2501 u110 110),Z6440,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3615,Z7103,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z4936 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R (R Z5740 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2723,Z6656,Z2723,Z2723⟩,⟨Z3837,Z7267,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4255 u90 90) u91 91),Z7674,(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),(R Z5294 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2010 71),Z6014,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3115,(R Z6839 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z332 71),Z4654,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5420 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u100 Z2282 100),Z6248,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3422,Z6968,Z3422,Z3422⟩⟩,⟨⟨Z561,(R (R Z4803 u76 76) u91 91),Z561,Z561⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5550 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2581,(R Z6494 u28 28),Z2581,Z2581⟩,⟨Z3677,(R Z7135 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z811,(R (R Z4965 u91 91) u127 127),Z811,Z811⟩,⟨(R u100 Z1855 100),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u126 Z2816 126),Z6713,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3876,(R Z7357 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4319 u91 91),Z7727,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R (R Z5320 u90 90) u91 91),Z1109,Z1109⟩,⟨Z2058,Z6058,Z2058,Z2058⟩,⟨(R u126 Z3204 126),Z6869,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4706 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1363 u28 28),(R (R Z5442 u91 91) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2362 62),Z6358,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3503,(R Z7000 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z649 u109 109),(R Z4849 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1659,Z5603,Z1659,Z1659⟩,⟨Z2620,Z6532,Z2620,Z2620⟩,⟨Z3733,Z7185,Z3733,Z3733⟩⟩,⟨⟨Z869,(R (R Z5039 u56 56) u120 120),Z869,Z869⟩,⟨Z1871,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R Z6738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7519,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4058 u90 90),Z7586,(R u65 Z19 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5215 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1943,Z5910,Z1943,Z1943⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6775,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z287,Z4396,(R Z7759 u28 28),Z287⟩,⟨(R u7 Z1143 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z6136,Z2166,Z2166⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨Z452,(R Z4745 u76 76),Z452,Z452⟩,⟨Z1498,(R (R Z5493 u91 91) u127 127),Z1498,Z1498⟩,⟨Z2459,(R Z6412 u28 28),Z2459,Z2459⟩,⟨Z3575,Z7055,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z5710,Z1744,Z1744⟩,⟨Z2665,Z6592,Z2665,Z2665⟩,⟨Z3789,(R Z7248 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z7623,Z35⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1977,Z5988,Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z6817,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4543 u56 56) u120 120),Z7831,(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5402 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u43 Z2245 43),Z6200,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3378,(R Z6922 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z493,(R (R (R Z4784 u76 76) u90 90) u91 91),Z493,Z493⟩,⟨Z1566,Z5514,Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7108 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u80 Z788 80),(R Z4945 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u100 Z1797 100),(R Z5748 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2735,Z6672,Z2735,Z2735⟩,⟨Z3858,Z7287,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4276 u90 90),(R Z7692 u28 28),(R u65 Z68 65)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6022,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3120,(R Z6845 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4662 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5427 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u45 Z2299 45),Z6264,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3433,Z6978,Z3433,Z3433⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R (R Z4810 u56 56) u76 76) u91 91) u120 120),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5573 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2586,Z6506,Z2586,Z2586⟩,⟨Z3696,Z7147,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z828 1),Z5002,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1859 100),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2836,Z6720,Z2836,Z2836⟩,⟨Z3880,Z7396,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4330 u91 91),(R Z7737 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R (R Z5325 u90 90) u91 91),Z1115,Z1115⟩,⟨Z2071,Z6076,Z2071,Z2071⟩,⟨Z3229,Z6878,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z389 1),(R Z4714 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5459 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2368 62),Z6368,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3517,Z7022,Z3517,Z3517⟩⟩,⟨⟨Z657,(R (R Z4858 u76 76) u127 127),Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5607 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R Z6544 u28 28),Z2632,Z2632⟩,⟨Z3739,Z7204,Z3739,Z3739⟩⟩,⟨⟨Z881,(R (R Z5048 u56 56) u120 120),Z881,Z881⟩,⟨(R u45 Z1885 45),(R Z5858 u117 117),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u121 Z2950 121),Z6746,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3996 u76 76),(R Z7523 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R Z7590 u28 28),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R Z5220 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R Z4408 u117 117),(R Z7763 u28 28),Z292⟩,⟨(R u7 Z1149 7),(R Z5375 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u110 110),Z6162,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨Z459,(R Z4749 u76 76),Z459,Z459⟩,⟨(R u126 Z1536 126),(R (R Z5498 u91 91) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2485,Z6422,Z2485,Z2485⟩,⟨Z3593,Z7084,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1751 100),Z5715,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u20 Z2675 20),Z6620,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3806,(R Z7253 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,Z7630,(R u1 Z39 1)⟩,⟨Z1044,(R (R Z5265 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z5998,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,Z6825,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),Z4567,Z7852,(R u71 Z324 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2252 43),Z6216,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3385,Z6929,Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4793 u76 76) u90 90),Z514,Z514⟩,⟨Z1578,Z5519,Z1578,Z1578⟩,⟨(R u121 Z2535 121),Z6460,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,Z7126,Z3641,Z3641⟩⟩,⟨⟨(R u80 Z800 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u100 Z1847 100),(R Z5752 u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2772,Z6688,Z2772,Z2772⟩,⟨Z3862,Z7309,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R Z4296 u90 90),(R Z7696 u28 28),Z88⟩,⟨Z1086,(R (R Z5304 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u71 Z2023 71),Z6030,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3191 62),Z6850,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1296,(R Z5432 u91 91),Z1296,Z1296⟩,⟨(R (R u45 (R Z2318 u41 41) 45) u61 61),Z6280,(R (R u45 (R Z2318 u41 41) 45) u61 61),(R (R u45 (R Z2318 u41 41) 45) u61 61)⟩,⟨Z3443,Z6989,Z3443,Z3443⟩⟩,⟨⟨(R u45 Z615 45),(R Z4820 u76 76),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1639,(R Z5577 u117 117),Z1639,Z1639⟩,⟨Z2605,Z6514,Z2605,Z2605⟩,⟨Z3712,Z7159,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),Z5014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1863 100),Z5841,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2851,Z6726,Z2851,Z2851⟩,⟨Z3885,Z7497,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4344 u91 91),(R Z7742 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z6094,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6883,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4722 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5463 u91 91) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2407 43),Z6380,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3530,Z7037,Z3530,Z3530⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,(R Z6554 u28 28),Z2646,Z2646⟩,⟨Z3759,(R Z7217 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5193 u90 90) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1919 u109 109),(R Z5862 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2954 121),Z6752,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4011 u76 76),(R Z7528 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R Z7594 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),Z5229,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1963,Z5968,Z1963,Z1963⟩,⟨(R u57 Z3019 57),Z6805,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z296,(R (R Z4458 u56 56) u120 120),(R Z7767 u28 28),Z296⟩,⟨(R u71 Z1165 71),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2194 43),Z6178,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3352,(R Z6907 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z473,(R Z4771 u76 76),Z473,Z473⟩,⟨(R Z1547 u90 90),(R (R Z5502 u91 91) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2497,Z6430,Z2497,Z2497⟩,⟨Z3610,Z7092,Z3610,Z3610⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4927,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1755,(R (R Z5735 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u100 Z2700 100),Z6638,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3825,Z7258,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4244 u56 56) u120 120),(R Z7648 u28 28),(R u1 Z44 1)⟩,⟨Z1051,(R Z5273 u117 117),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6004,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6835,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4579 u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1222,Z1222⟩,⟨Z2261,Z6232,Z2261,Z2261⟩,⟨Z3413,Z6955,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4797 u76 76) u90 90),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5540,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2563,Z6476,Z2563,Z2563⟩,⟨Z3649,(R Z7131 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4955 u91 91),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u100 Z1851 100),(R (R Z5776 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 Z2789 62),Z6698,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3868,Z7329,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u90 90),Z7719,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R (R Z5310 u56 56) u120 120),Z1103,Z1103⟩,⟨(R (R Z2053 u36 36) u56 56),Z6048,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 Z3199 126),Z6860,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4698 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5438 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 (R u45 Z2354 45) 62),Z6350,(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,⟨Z3452,(R Z6995 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z631,(R Z4833 u76 76),Z631,Z631⟩,⟨(R u80 Z1646 80),(R (R Z5583 u117 117) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2611,Z6524,Z2611,Z2611⟩,⟨Z3718,Z7174,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5018 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1867 100),(R Z5846 u127 127),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6734,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z3974 u76 76),Z7508,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R Z7746 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,(R Z5346 u90 90),Z1127,Z1127⟩,⟨Z2149,Z6116,Z2149,Z2149⟩,⟨(R (R Z3315 u120 120) u127 127),Z6888,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5470 u56 56) u91 91) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u43 Z2420 43),Z6394,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3563,Z7042,Z3563,Z3563⟩⟩,⟨⟨(R u80 Z681 80),(R Z4884 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1729,(R Z5642 u127 127),Z1729,Z1729⟩,⟨Z2656,(R Z6564 u28 28),Z2656,Z2656⟩,⟨Z3775,Z7227,Z3775,Z3775⟩⟩,⟨⟨(R Z915 u90 90),(R Z5198 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),Z6757,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4030 u76 76),Z7549,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35028 ok35028)
