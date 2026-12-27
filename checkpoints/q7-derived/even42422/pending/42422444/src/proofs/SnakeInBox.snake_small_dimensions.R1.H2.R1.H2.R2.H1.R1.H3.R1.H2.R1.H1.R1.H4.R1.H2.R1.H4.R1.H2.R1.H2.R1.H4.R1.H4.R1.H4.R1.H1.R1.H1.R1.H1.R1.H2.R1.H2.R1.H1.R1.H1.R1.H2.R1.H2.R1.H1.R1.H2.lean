import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 7453277330577507614758) (lf 90117)) (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1117009263874359380) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 6272559592575707807752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 1138740) (lf 8191327257303536304202) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1008900881645305900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 8781623031379431981064) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 8043618185729653817398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564352151) (lf 1130514567479771162) (lf 14564352151) (lf 14564352151)) (node (lf 141303889002688) (lf 7453178241490100633620) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 103364630364308) (lf 954857684640038952) (lf 103364630364308) (lf 103364630364308)) (node (lf 864796144030826654) (lf 7822338327135587500096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510338129) (lf 1130525564072607792) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 7969786155846221561878) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3416479) (lf 8560081977201117233194) (lf 1335435)) (node (lf 57727649128487) (lf 126450951569448) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 15033253984) (lf 128107668971721) (lf 128107668971721)) (node (lf 893035) (lf 828747002958528520) (lf 893035) (lf 893035))) (node (node (lf 6346382602072256233604) (lf 1035930178205564986) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 954865381221548084) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 1130485979774369812) (lf 5436465225) (lf 5436465225)) (node (lf 958517) (lf 8781316788803793485836) (lf 958517) (lf 958517))) (node (node (lf 954848892909928580) (lf 8043600157037493141532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 954863183272247350) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 1130514568150859812) (lf 5973385289) (lf 5973385289)) (node (lf 3178765) (lf 7231871355800711905300) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 7113965608) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119024) (lf 12885721152) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 1103492972131467326) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8560262110191096102934) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 1008892087766876188) (lf 8560262124484747264048) (lf 9463472261)) (node (lf 102816082665643) (lf 11543150636) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 138003608412254) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449927759) (lf 7969741112153366380552) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433739) (lf 14228217940) (lf 1433739) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 109958276907060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 1130517865612050452) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583256) (lf 8560027917512914272268) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5972860937) (lf 9150449837458353291292) (lf 5972860937) (lf 5972860937)) (node (lf 105015911276715) (lf 1035927976967716918) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 1130517866820010022) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244315) (lf 1044936278552674324) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 102261695397928) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 123158724870216) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 1130525565817438282) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3375445) (lf 7453232293481722200100) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4899282953) (lf 819749699509993516) (lf 1044949475108126800) (lf 4899282953)) (node (lf 11068532859376786292772) (lf 105564659515436) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306155323595) (lf 1130507969201946632) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385143260479536) (lf 972878683709308936) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5436219409) (lf 85765396955164) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 14630469684) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1130514567211335702) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 7674755338759085572108) (lf 2056379) (lf 2056379))) (node (node (lf 120409073885339) (lf 1008892085149630492) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 918836585679126586) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 1130525563669954602) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408169) (lf 6272586621870053474326) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 1035937872303685672) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695945) (lf 112157300392012) (lf 1695945) (lf 1695945)) (node (lf 66527500755045) (lf 1103509466953613406) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 882806693040783396) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548871) (lf 3506547) (lf 936849888703545382) (lf 548871)) (node (lf 100617059360931) (lf 119853881704488) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564335817) (lf 1008926170412744794) (lf 14564335817) (lf 14564335817)) (node (lf 136355080093896) (lf 7453151213295266594824) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 24740957888517) (lf 918834388870463542) (lf 8560289163674697580624) (lf 24740957888517)) (node (lf 1433647) (lf 1116987273641754668) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1130496974353940492) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777815) (lf 1103509462390210586) (lf 1777815) (lf 1777815)) (node (lf 3219847) (lf 6272631656766815633428) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1035922479140667432) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 954868681233039424) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 1130534360165761072) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359031) (lf 972878684648833046) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3539325) (lf 7453340383171314171946) (lf 1597603)) (node (lf 57727112224777) (lf 868392) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 15435874404) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 6272631650169745866760) (lf 893029) (lf 893029))) (node (node (lf 7527046286980775231620) (lf 12885426183) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 900825483422728244) (lf 12819226795) (lf 12819226795)) (node (lf 6510223433) (lf 1103473178103300116) (lf 6510223433) (lf 6510223433)) (node (lf 8121147495) (lf 7453160222693544607756) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 7527109337371195686940) (lf 116558702747780) (lf 116558702747780)) (node (lf 12886417590) (lf 116560447045686) (lf 12886417590) (lf 12886417590)) (node (lf 8120967257) (lf 1130525563267301412) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 7453250299084138692628) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 918834384642424872) (lf 14966841503) (lf 14966841503)) (node (lf 1614019) (lf 12885770304) (lf 1614019) (lf 1614019)) (node (lf 57731139018789) (lf 1130525565012131902) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 828755800259641370) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 936853188446388286) (lf 10000375941)) (node (lf 783720904639398026) (lf 8043600165833586163756) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 1130484879457419272) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 6494019600652427411464) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 123154631311456) (lf 1695919) (lf 1695919)) (node (lf 105564995961004) (lf 1035940071326974004) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107603027) (lf 1130531059751780372) (lf 6107603027) (lf 6107603027)) (node (lf 141303956054201) (lf 7969759128750899150860) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 50031738724379) (lf 8265060165114212745244) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 7379562422871689527354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 50033349713947) (lf 1103512761730449446) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 7453367392674450538516) (lf 3490077) (lf 3490077))) (node (node (lf 11208532131) (lf 918839882200645672) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 126457259802696) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726957799) (lf 972891876976427088) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 8560036937906308562980) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960827576452) (lf 954857688331354156) (lf 7453367415764194721854) (lf 109960827576452)) (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871693) (lf 1130514566271811592) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 7453340364479616499720) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 918820090991149084) (lf 11879456905) (lf 11879456905)) (node (lf 837769598262853778) (lf 126450683117620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308436063486623764) (lf 1103509462121775126) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056429) (lf 6051207677487115059220) (lf 2056429) (lf 2056429))) (node (node (lf 8043618172539944263818) (lf 85769021325340) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 981886980462428218) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312102422429726) (lf 134702523875376) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195179) (lf 6272631657866327261206) (lf 3195179) (lf 3195179))) (node (node (lf 88253503491431971867082756) (lf 981896874993221672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126457663258818) (lf 9150621000632472748108) (lf 126457663258818) (lf 126457663258818)) (node (lf 7047274569) (lf 5460866824533992112136) (lf 7047274569) (lf 7047274569)) (node (lf 3539301) (lf 999900283352629284) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 7453340380972290916390) (lf 548883)) (node (lf 126455515504802) (lf 1035951066443415592) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270217) (lf 1035947768177016922) (lf 14564270217) (lf 14564270217)) (node (lf 61030211084331) (lf 6051207670890045292552) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81000834017453136398098442) (lf 100064887078966) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 11543593004) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1130507969470382092) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 828743704692031500) (lf 2056371) (lf 2056371))) (node (node (lf 29139004465171) (lf 954848888547082268) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 900819988146356278) (lf 135802102669463) (lf 135802102669463)) (node (lf 2023647) (lf 1130494776941264932) (lf 2023647) (lf 2023647)) (node (lf 3285391) (lf 7231862348601457147924) (lf 3285391) (lf 3285391))) (node (node (lf 778271) (lf 100059182432296) (lf 778271) (lf 778271)) (node (lf 141300197744825) (lf 981890278997311552) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668568) (lf 114361558278224) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440955) (lf 7453367393773962166294) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 85771235524636) (lf 972878686393663536) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 900814488306352172) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 58829979623499) (lf 15435907174) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 7674584199774221926408) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 1008916277022687304) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 105559827677236) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 1130500273425743892) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 6272586616372495335436) (lf 2040055) (lf 2040055))) (node (node (lf 100066162565266) (lf 837755299711893532) (lf 100066162565266) (lf 100066162565266)) (node (lf 136352328261814) (lf 1008906378800791606) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885013) (lf 1103475378334548006) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 7453277320681902964756) (lf 3293455) (lf 3293455))) (node (node (lf 794653) (lf 100062269456424) (lf 794653) (lf 794653)) (node (lf 1663171) (lf 112163608428616) (lf 1663171) (lf 1663171)) (node (lf 107598678058756990325784612) (lf 1130514570298343492) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3490121) (lf 936849887898239002) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221666949) (lf 116553870016519) (lf 909834889216999492) (lf 13221666949)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 1130493675550572552) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976913) (lf 828759097586614280) (lf 7449976913) (lf 7449976913))) (node (node (lf 139277) (lf 819211) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 1008922871206674484) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1130493676490096662) (lf 14698586323) (lf 14698586323)) (node (lf 9445854497302812229816) (lf 7969786150348663422988) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227823600260169882) (lf 864793389747929146) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 101166479269930) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293473) (lf 8191264177221939052564) (lf 3293473) (lf 3293473))) (node (node (lf 11476983971) (lf 1035933474257109032) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 954875277900152908) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911075) (lf 1044949471014486096) (lf 16040911075) (lf 16040911075)) (node (lf 3473755) (lf 8560054952304818077732) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 94567328989228) (lf 8560199081786545356862) (lf 1138699)) (node (lf 103915460059277) (lf 954857685714108460) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 1130525561388253192) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007699) (lf 7674755336560062316552) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 85768618180636) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 126450951569460) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 119311307530389) (lf 1130494776270176282) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105533) (lf 7010438369321756573716) (lf 2105533) (lf 2105533))) (node (node (lf 1946378261) (lf 1116978477548781596) (lf 1946378261) (lf 1946378261)) (node (lf 106115691372719) (lf 12483067962) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321423) (lf 1103489672657010736) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 7969732112650693017622) (lf 3457325) (lf 3457325))) (node (node (lf 94569074278532) (lf 1117004865827602472) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 136353133035596) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258153) (lf 6493884492663606050824) (lf 7047258153) (lf 7047258153)) (node (lf 3359083) (lf 7969903257133114802212) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 8560289140584953397286) (lf 1204357)) (node (lf 26940786663461) (lf 126450683117608) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 14630600794) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261609034) (lf 7231799291609604079624) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293049477) (lf 918836587893719098) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1008906378532012084) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 1130525561656688652) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 7674512144379207122956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 1116978477548339228) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322647) (lf 8486421108292781178934) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 1130500274499485732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 8560027921910960783380) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 119852807651368) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118384) (lf 1008911876761583680) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 134705745166440) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 8191264178321450680342) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 864776899690758172) (lf 7969903263730184568880) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 94564711301164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 137999850315814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 6494001586253917896712) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 1008918476045942860) (lf 1302673) (lf 1302673)) (node (lf 3288703017) (lf 918844280247222324) (lf 3288703017) (lf 3288703017)) (node (lf 123709085524113) (lf 882786899080019988) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023607) (lf 7969687071156861091852) (lf 2023607) (lf 2023607))) (node (node (lf 729111) (lf 8043645193033766928412) (lf 729111) (lf 729111)) (node (lf 34638576050203) (lf 1035927976699265078) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493385) (lf 138001058676774) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277079) (lf 855785094202769428) (lf 3277079) (lf 3277079))) (node (node (lf 794689) (lf 12214255656) (lf 794689) (lf 794689)) (node (lf 1613893) (lf 981894677043822664) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 1103512763743715396) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 8560199061995336056858) (lf 3457357) (lf 3457357)))) (node (node (node (lf 188423) (lf 123154631229480) (lf 1044942878038360132) (lf 188423)) (node (lf 59926403964965) (lf 9150422824656682041388) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1103478674856214536) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 855785093397463048) (lf 7449747505) (lf 7449747505))) (node (node (lf 3288473609) (lf 136348770959466) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 1117009263874179124) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 101165137092630) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 972878683977744396) (lf 1007723) (lf 1007723))) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331803290) (lf 1103492970789290026) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211559) (lf 8560226080294565445652) (lf 3211559) (lf 3211559))) (node (node (lf 15235113123) (lf 918844280247222312) (lf 15235113123) (lf 15235113123)) (node (lf 954873085387358340) (lf 1008918473428697164) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 1130525566756962392) (lf 16577781927) (lf 16577781927)) (node (lf 3408225) (lf 7969786163542802956324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 614411) (lf 102263909990452) (lf 7969930296323065118788) (lf 614411)) (node (lf 103915460010125) (lf 981879283881033772) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062962225558880396) (lf 1130534357481406472) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 679987) (lf 8781559980984648679432) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 10469310492) (lf 5570256915) (lf 5570256915)) (node (lf 34638307581975) (lf 16643981364) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 101165405528090) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1153058959936815292) (lf 6051225691885624573972) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1279038238836817932) (lf 819749693805658152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 136351925076026) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926708908190) (lf 1103496269726875696) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 6494019608349008805910) (lf 3244337) (lf 3244337))) (node (node (lf 1368103) (lf 116554944118824) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 116555346903124) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 5534689829625983565832) (lf 8121032777) (lf 8121032777)) (node (lf 3539307) (lf 8781623046772594769956) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 7969786164642314584102) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1008926169741606952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 14227947604) (lf 14564270277) (lf 14564270277)) (node (lf 136355080093896) (lf 6493920521460625080328) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 837769590141796359) (lf 8560262138778398425162) (lf 1155085)) (node (lf 8707709976289488486540) (lf 9150593961442522431532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 1103472078054785036) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 8560289124092278980616) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 774704904525938716) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 837769592960401462) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827033) (lf 1130517866014703642) (lf 1827033) (lf 1827033)) (node (lf 3162371) (lf 7674539170375017906196) (lf 3162371) (lf 3162371))) (node (node (lf 103364630364300) (lf 981879282806915112) (lf 103364630364300) (lf 103364630364300)) (node (lf 860289795624386718) (lf 8265060184905422045248) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510288977) (lf 1103509463866605616) (lf 6510288977) (lf 6510288977)) (node (lf 3473717) (lf 882806692101259286) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3441021) (lf 909828291207708714) (lf 1597579)) (node (lf 57727112241161) (lf 1117019159478976552) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 136354475212896) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742821) (lf 7453178234893030866952) (lf 7315742821) (lf 7315742821))) (node (node (lf 7526974222789667537028) (lf 102263910383674) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1035930175722176564) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 1130488178797658132) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 6051207673089068548108) (lf 2040053) (lf 2040053))) (node (node (lf 116558702747794) (lf 819740900799725596) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 8486457137089800208438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 1103496268921569316) (lf 8120901717) (lf 8120901717)) (node (lf 3195149) (lf 7453232284685629177876) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 136347495333928) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620096901296) (lf 1035933474525855808) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007331) (lf 1130514569895690302) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7453223280784909303834) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 85771235917852) (lf 8781623053369664536624) (lf 10000343173)) (node (lf 102815948431523) (lf 6863008545114027376684) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 134705744666728) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076833871) (lf 8191102041038283653128) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695883) (lf 1008926172627337306) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 13422362676) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322158224) (lf 1103500665894404116) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988130267224) (lf 7453232280287582666764) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 729097) (lf 105563585773596) (lf 729097) (lf 729097)) (node (lf 105015911276699) (lf 126456051843126) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1130522264866586662) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 1071957876316946452) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 1116994970222805032) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1117002666804543560) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 1103509465611436106) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 7674593222366639472676) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 837764098019508268) (lf 1044953873154637912) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 8043681230626878980140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 1103489669972656136) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260282928) (lf 999900281473581064) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9731940489) (lf 819740897712603164) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 123152013983796) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1130517865746268182) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007725) (lf 7969903243938975268876) (lf 1007725) (lf 1007725))) (node (node (lf 120409073868947) (lf 9150593952646429409308) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 9150539925943575281722) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1103509463463952426) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 828747003898052630) (lf 3457321) (lf 3457321))) (node (node (lf 55528894308389) (lf 1117002666804314152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1892553) (lf 1117004865827799116) (lf 1892553) (lf 1892553)) (node (lf 57731273498697) (lf 1130534363252768862) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424613) (lf 909828290805055524) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3252619) (lf 972878685722574886) (lf 155659)) (node (lf 127005875298467) (lf 1117012562409111592) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638077641) (lf 123159932829786) (lf 15638077641) (lf 15638077641)) (node (lf 136355080093896) (lf 7674512142180183867400) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 80999653353768227677749252) (lf 954863185889493046) (lf 8781695128555888640080) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 11543543852) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 1103478675124649996) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 819740897712701468) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 102266795671606) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667223) (lf 1130531060154433562) (lf 16577667223) (lf 16577667223)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 94565113888808) (lf 253979) (lf 253979)) (node (lf 106115691421881) (lf 9150539929242110165056) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441489) (lf 138001461477438) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408183) (lf 1044936278686892054) (lf 3408183) (lf 3408183)))) (node (node (node (lf 873787397950750852) (lf 3383707) (lf 7969903260431649685546) (lf 873787397950750852)) (node (lf 57727649128457) (lf 16643981352) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033081294923) (lf 136347495776356) (lf 50033081294923) (lf 50033081294923)) (node (lf 893005) (lf 6493992579054663139336) (lf 893005) (lf 893005))) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 918839882200645684) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 1130494775867523092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 7969669056758351577100) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 7822257242551085383708) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 981884781439172662) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901705) (lf 1103509463061299236) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 7969759133148945661972) (lf 3211535) (lf 3211535))) (node (node (lf 999903581552459926) (lf 954863182198259752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624713411) (lf 136352327729216) (lf 13624713411) (lf 13624713411)) (node (lf 59930162274341) (lf 1103509464806129726) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227973) (lf 7453250302382673575962) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 94567328481320) (lf 972881985465417790) (lf 11074117765)) (node (lf 837765199746654346) (lf 819749696892747820) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 1130485978969063432) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040706222) (lf 828755799051681800) (lf 16040706222) (lf 16040706222))) (node (node (lf 927837191354318986) (lf 126453166162020) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 97318457409680) (lf 1117004865827602484) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586627) (lf 1103512760522489876) (lf 6107586627) (lf 6107586627)) (node (lf 136904835801273) (lf 8560054939110678544396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738740763) (lf 918820093004709916) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 7527136375461634375738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002698) (lf 1130534359494672422) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178785) (lf 7969876226739257507860) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 981890277923356712) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1117002666804592712) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040927463) (lf 1130522267685158992) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 828755800930730020) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13422895236) (lf 981879282806915079) (lf 7674755366246876266558) (lf 13422895236)) (node (lf 97318390292621) (lf 918828889097732140) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1103496267042521096) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 7453367386077380771848) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 954848888546983964) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703204) (lf 7114358836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974708232082422267924) (lf 1130531059885998102) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056381) (lf 6272568606372032331796) (lf 2056381) (lf 2056381))) (node (node (lf 8043618171440365453450) (lf 1116978477548732444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405495) (lf 119859250413626) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321435) (lf 101166881923120) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 6493992586751244533782) (lf 3244331) (lf 3244331))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 126457528238156) (lf 1646665) (lf 1646665)) (node (lf 7047274537) (lf 5682227753418909384712) (lf 7047274537) (lf 7047274537)) (node (lf 3359079) (lf 1044936279626416164) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 7969903258232626429990) (lf 548899)) (node (lf 126456052375714) (lf 123152416636968) (lf 126456052375714) (lf 126456052375714)) (node (lf 15638012041) (lf 9150621008329054142554) (lf 15638012041) (lf 15638012041)) (node (lf 61030076801099) (lf 6124994647185017716744) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 95118293082253) (lf 100064887128118) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 136350985551916) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 1130514566540247052) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 3557007381) (lf 981870486713958428) (lf 3557007381) (lf 3557007381)) (node (lf 105015642841255) (lf 109963377180726) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 1130496975964553252) (lf 1826967) (lf 1826967)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 105557411659816) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 9150566950839874437184) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668560) (lf 138002669437008) (lf 140752589668560) (lf 140752589668560)) (node (lf 3506491) (lf 8560172038198548529174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 819740903416971292) (lf 1044936280431722544) (lf 2483101701)) (node (lf 1400875) (lf 954857684640104492) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 136354877866086) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 7969732104954111623176) (lf 7315497005) (lf 7315497005))) (node (node (lf 647215) (lf 109960491728968) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 1035933474257109044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 134702523645972) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 188437) (lf 9150422815860589019164) (lf 188437) (lf 188437)) (node (lf 16644571321) (lf 8486511180285328752694) (lf 16644571321) (lf 16644571321)) (node (lf 15101272265) (lf 1130496976098770982) (lf 15101272265) (lf 15101272265)) (node (lf 3326223) (lf 7674638249566820237332) (lf 3326223) (lf 3326223))) (node (node (lf 6510092317) (lf 1035927976698888232) (lf 6510092317) (lf 6510092317)) (node (lf 1728707) (lf 954873079279550536) (lf 1728707) (lf 1728707)) (node (lf 107598678076771388835266596) (lf 1103496271069052996) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195211) (lf 972878684917268506) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 116553870016523) (lf 936856486981271620) (lf 13221798021)) (node (lf 26941055131685) (lf 7084387488397454164012) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921869) (lf 1103473177297993736) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976881) (lf 7453277314084833198088) (lf 7449976881) (lf 7449976881))) (node (node (lf 3288473613) (lf 1138788) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 116554944118836) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 9187586568371679461560) (lf 8560081960708442816524) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85232590957989897477251082) (lf 954848889621086236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559227) (lf 8486367067296275890234) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 138001058709546) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 8560199058696801173524) (lf 3178789) (lf 3178789))) (node (node (lf 12013854883) (lf 105560230330408) (lf 12013854883) (lf 12013854883)) (node (lf 954875284611965122) (lf 9150539935839179931724) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 15504007335) (lf 1130531063778312272) (lf 15504007335) (lf 15504007335)) (node (lf 3490139) (lf 828759099465662500) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 1116987273641295879) (lf 8781695118660283990078) (lf 106507)) (node (lf 97318390243469) (lf 954857686116761644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697860) (lf 1103509461182251016) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1007667) (lf 7969903241739952013320) (lf 1007667) (lf 1007667))) (node (node (lf 1543675923) (lf 1035913683047612444) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 15435874356) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 765696606900404250) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 7453160227091591118868) (lf 2007277) (lf 2007277))) (node (node (lf 1946378253) (lf 10469851164) (lf 1946378253) (lf 1946378253)) (node (lf 106115691372703) (lf 1035930175990972474) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321375) (lf 1130511270421233712) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 8560027923010472411158) (lf 3522861) (lf 3522861))) (node (node (lf 11074289796) (lf 13690830888) (lf 11074289796) (lf 11074289796)) (node (lf 48933166948361) (lf 119860995244116) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500738633) (lf 828739306377019400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 8560199067492894195748) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 828759099868315690) (lf 1335429)) (node (lf 22542605918217) (lf 7114358824) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 136354072559706) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288176133265261609002) (lf 7453160220494521352200) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112710479093893) (lf 981886982677020730) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 100062269456436) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 1103509461450686476) (lf 1958095) (lf 1958095)) (node (lf 991349) (lf 7969660049559096819724) (lf 991349) (lf 991349))) (node (node (lf 117108525670547) (lf 10469408796) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 918834386655871030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 138001058660388) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 123151745187880) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 123158187999296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7181475939) (lf 138004280049768) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 8560199059796312801302) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 900805696709787676) (lf 8560199074089963962416) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1035922479140732972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 138000521404464) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960551) (lf 828753600028393480) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 112159514984524) (lf 1433745) (lf 1433745)) (node (lf 4362477613) (lf 954873077803057204) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 1130511268542185492) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2039929) (lf 828752500785184780) (lf 2039929) (lf 2039929))) (node (node (lf 5972877321) (lf 864776897073512476) (lf 5972877321) (lf 5972877321)) (node (lf 11585104751532957909034) (lf 100062672486454) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930389) (lf 1130507971215212582) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 882806691967041556) (lf 3293463) (lf 3293463))) (node (node (lf 10625756967207314882576) (lf 954865381221548072) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 55530505150531) (lf 9150566955237920948296) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 1130534361507938372) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 8560226083593100328986) (lf 3490125) (lf 3490125)))) (node (node (node (lf 319495) (lf 9328951336) (lf 972888582535184458) (lf 319495)) (node (lf 59926403964941) (lf 8043645201829859950636) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124497688531386436) (lf 1130500272620437512) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315726385) (lf 882806691161735176) (lf 7315726385) (lf 7315726385))) (node (node (lf 5435957257) (lf 868363) (lf 5435957257) (lf 5435957257)) (node (lf 3959840803) (lf 14227767348) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 138001058545686) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 1044936278015803404) (lf 1007707) (lf 1007707))) (node (node (lf 120407194837147) (lf 981870487788011548) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559197) (lf 8043681238323460374586) (lf 12953559197) (lf 12953559197)) (node (lf 1126020317460381850) (lf 1130514568553513002) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227943) (lf 8191327227616722354196) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 954873077803057192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 8486511192379956658252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870068535266394278) (lf 1103509466550960216) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490145) (lf 8560081973902582349860) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155211) (lf 116557561364532) (lf 8560226106682844512324) (lf 1155211)) (node (lf 130303739076749) (lf 9150566939844758159404) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027648652) (lf 1103463281961631756) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 111830139851395718072385586) (lf 7969930263337716285448) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 774704901304713244) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 7084387493895012302902) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098995421161226388) (lf 138001058578458) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018081) (lf 6125012668180596998164) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 837764092583575592) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 7822320312737077985344) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 1130517867491098672) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 7453250300183650320406) (lf 3309873) (lf 3309873))) (node (node (lf 56627600613411) (lf 1035944469373550632) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745161) (lf 1117009263874310228) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032745) (lf 5682263782215928414216) (lf 8121032745) (lf 8121032745)) (node (lf 3285391) (lf 8560289139485441769508) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 8560081975002093977638) (lf 286725)) (node (lf 88859811120685952419553286) (lf 119853479051304) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638012101) (lf 136353669906516) (lf 15638012101) (lf 15638012101)) (node (lf 16644907238) (lf 828743704423596040) (lf 16644907238) (lf 16644907238))) (node (node (lf 24740152582149) (lf 837769595577647158) (lf 8560262142076933308496) (lf 24740152582149)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 1130493675819008012) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 5534689831825006821388) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 774704904928591900) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054487) (lf 1130522264061280282) (lf 14967054487) (lf 14967054487)) (node (lf 3187075) (lf 7969687075554907602964) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 1008900880973791272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 918839883811356736) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 1130531061630828592) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506485) (lf 909828289865531414) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3473789) (lf 972878685991010346) (lf 1335443)) (node (lf 26940786647049) (lf 15435874344) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 126450951569508) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742797) (lf 7969687068957837836296) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046280383705464964) (lf 1116994971498381370) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 102261695397940) (lf 16040468655) (lf 16040468655)) (node (lf 5436448841) (lf 1103472078591655956) (lf 5436448841) (lf 5436448841)) (node (lf 2007253) (lf 6272568601973985820684) (lf 2007253) (lf 2007253))) (node (node (lf 116558232961156) (lf 819740901202378780) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 954863183674900534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 1130517866685792292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 7674593213570546450452) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 426024) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 126456722931776) (lf 1597507) (lf 1597507)) (node (lf 126459072495778) (lf 1130517868430622782) (lf 126459072495778) (lf 126459072495778)) (node (lf 3522881) (lf 828753601236353050) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 85769020735495) (lf 882809992917844030) (lf 11074084997)) (node (lf 102816082649251) (lf 7527091331768779194412) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 1130480481410842632) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040902862) (lf 8560036922513145774088) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433759) (lf 119856096428122) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 954875276826345524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 972858891627593748) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303956185305) (lf 828755799320117260) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269787) (lf 8265042150715703230492) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 12214681654) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1130525563401519142) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293467) (lf 7453340371076686266388) (lf 3293467) (lf 3293467))) (node (node (lf 3422871587) (lf 12482723880) (lf 3422871587) (lf 3422871587)) (node (lf 97926090784102505085681668) (lf 13422592072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257891) (lf 1130531063375659082) (lf 15638257891) (lf 15638257891)) (node (lf 3424597) (lf 7969741127546529169444) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9664798852) (lf 900814492802809900) (lf 1071975470918910040) (lf 9664798852)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657384043480219696) (lf 1044936277747367944) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 11879456909) (lf 837755296490520604) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 123152416636980) (lf 12550824099) (lf 12550824099)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915397509228) (lf 8560226075896518934540) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 6862900449933387776138) (lf 123155772080156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 116560715481146) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393756454942) (lf 1130531061228175402) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 7453178242589612261398) (lf 3522857) (lf 3522857))) (node (node (lf 55528894341157) (lf 13422362664) (lf 55528894341157) (lf 55528894341157)) (node (lf 1892547) (lf 13691027532) (lf 1892547) (lf 1892547)) (node (lf 57731273498665) (lf 1103512766159634536) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457381) (lf 936849888569327652) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3375481) (lf 1044936279760633894) (lf 286731)) (node (lf 127005875364007) (lf 14630469672) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399305) (lf 119853881786458) (lf 14027399305) (lf 14027399305)) (node (lf 16644907208) (lf 7969660047360073564168) (lf 16644907208) (lf 16644907208))) (node (node (lf 81000833945388945089052676) (lf 981884783653765174) (lf 8560289168072744091736) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 1130500272888872972) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 6272559594774731063308) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 864776894657495068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1130534358689366042) (lf 1827027) (lf 1827027)) (node (lf 3252619) (lf 828752501322055700) (lf 3252619) (lf 3252619))) (node (node (lf 253975) (lf 1116987273641295912) (lf 253975) (lf 253975)) (node (lf 106115691421873) (lf 116561118134336) (lf 106115691421873) (lf 106115691421873)) (node (lf 1153045214564909264) (lf 134703329247300) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359035) (lf 1071957876451164182) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 100064886702087) (lf 855785096081817648) (lf 1089541)) (node (lf 10920940892388331929636) (lf 819749693805723692) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 50032947060803) (lf 868452) (lf 50032947060803) (lf 50032947060803)) (node (lf 892973) (lf 828752500516749320) (lf 892973) (lf 892973))) (node (node (lf 385035) (lf 954873081494143048) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 954868679756480564) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 1130496974890811412) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 6051225687487578062860) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 8043618171436002656284) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 9150566945342316298294) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272277) (lf 1103512761596231716) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 828759098391920660) (lf 3244303) (lf 3244303))) (node (node (lf 237585) (lf 981884780365135912) (lf 237585) (lf 237585)) (node (lf 14161584323) (lf 7822338331533634011208) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 1130531062570352702) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408201) (lf 7453277323980437848090) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221601413) (lf 9328558120) (lf 1044939579503476798) (lf 13221601413)) (node (lf 837764100167843978) (lf 819749697295401004) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982089117834) (lf 1130488177992351752) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 7453250292487068925960) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 9329000548) (lf 1187857) (lf 1187857)) (node (lf 105564995960976) (lf 13690830900) (lf 105564995960976) (lf 105564995960976)) (node (lf 6107586579) (lf 1130534358286712852) (lf 6107586579) (lf 6107586579)) (node (lf 9445854497302812360920) (lf 828759097855049740) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 50031738707987) (lf 9150503880653881835548) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150619963546) (lf 7822284280641524072506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 1103478677137915946) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244321) (lf 7674755343157132083220) (lf 3244321) (lf 3244321))) (node (node (lf 12013838499) (lf 1008911876090232872) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 13422641224) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 1130525566220091472) (lf 16577798375) (lf 16577798375)) (node (lf 3359067) (lf 7453250307880231714852) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13422952585) (lf 981879286095626284) (lf 7969903271426765963326) (lf 13422952585)) (node (lf 130304007577771) (lf 9150503889449974857772) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1130517864806744072) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 7969876220142187741192) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 981870486713860124) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 136347495727156) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12544308434414017740820) (lf 1130534358420930582) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105589) (lf 6493929535256949604372) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539877081226) (lf 10469802012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 123157785346106) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 138001058758704) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260715) (lf 828752501456273430) (lf 3260715) (lf 3260715))) (node (node (lf 94569074278532) (lf 112156897542184) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 1117004865827848268) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032805) (lf 6051162634893771505672) (lf 8121032805) (lf 8121032805)) (node (lf 3424615) (lf 7453340379872779288612) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 8560226090190170095654) (lf 77978150488493595035746308)) (node (lf 126456052433063) (lf 1117015860944044072) (lf 126456052433063) (lf 126456052433063)) (node (lf 119311039013061) (lf 126458467762266) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076801067) (lf 6493929528659879837704) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112710479126669) (lf 864793387331960839) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 837769590141796404) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1103496267310956556) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 5704491029) (lf 85768618278940) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 8265060179407863906358) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108007568621060246) (lf 1103478676735262756) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 109955995041832) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 119859653066816) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589619408) (lf 118759604838488) (lf 140752589619408) (lf 140752589619408)) (node (lf 3522875) (lf 7674755344256643710998) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 837755301926486044) (lf 7453340386469849055280) (lf 4630585349)) (node (lf 58827831877675) (lf 981879282806980652) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 16643981418) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906480301) (lf 8191093033839028895752) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 954875280517398604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 105560230330420) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 138001058529300) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023655) (lf 7453178237092054122508) (lf 2023655) (lf 2023655))) (node (node (lf 1543675913) (lf 102265050841116) (lf 1543675913) (lf 1543675913)) (node (lf 1531963) (lf 1008906379203444790) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1103478676869480486) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 7969786154746709934100) (lf 3211543) (lf 3211543))) (node (node (lf 532497) (lf 100062672109608) (lf 532497) (lf 532497)) (node (lf 1859779) (lf 9150539933640156676168) (lf 1859779) (lf 1859779)) (node (lf 107598678076773038304034852) (lf 1103500669115629636) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260747) (lf 7453340374375221149722) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7231862348606289805445) (lf 116557561364520) (lf 972885284000301124) (lf 7231862348606289805445)) (node (lf 26941055131661) (lf 8043618180232095678508) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1130494775062216712) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944145) (lf 7969786148149640167432) (lf 7449944145) (lf 7449944145))) (node (node (lf 5435957261) (lf 126453166194790) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1035944469373550644) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 9445854496202495295672) (lf 882806691430170636) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85232590957989897410068490) (lf 954848890023739420) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 864793390150582330) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 1130507971483648042) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3195173) (lf 8781559987581718446100) (lf 3195173) (lf 3195173))) (node (node (lf 15235080355) (lf 1116998268757737512) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 116561923440716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577847527) (lf 1103512764549021776) (lf 16577847527) (lf 16577847527)) (node (lf 3277151) (lf 7453277329477995986980) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 7969903274725300846660) (lf 221195)) (node (lf 103915728511117) (lf 9150539918246993887276) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 1130531058946473992) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811091) (lf 8191264170624869285896) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 85769020833820) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 136347495776308) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307415701) (lf 1130496975293464602) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 7969669061156398088212) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 136349911810076) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 126456320278586) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 1103492971191943216) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 828753600967917590) (lf 3178801) (lf 3178801))) (node (node (lf 94569074278532) (lf 981901273039798312) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 7453115184498247565320) (lf 66527500738601) (lf 66527500738601)) (node (lf 3441003) (lf 8560226089090658467876) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 7453277332776530870314) (lf 1597573)) (node (lf 57727112241189) (lf 136347495727144) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 1035951066443448416) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288167125515646877738) (lf 7969669054559328321544) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552835717) (lf 1008908580441292858) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 12214255668) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1103512759985618956) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 8191020978444014092300) (lf 958565) (lf 958565))) (node (node (lf 117108525670533) (lf 6863008536317934354460) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 112162400469046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 1130507971080994852) (lf 6510288981) (lf 6510288981)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 6711312424) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231151800) (lf 1035933474257403968) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778806339) (lf 138004682702958) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 8781559988681230073878) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 954848892238331932) (lf 7969930285327948841008) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 94565113954348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 16443179131) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960527) (lf 7453232278088559411208) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695889) (lf 1008922874092453972) (lf 1695889) (lf 1695889)) (node (lf 3288702993) (lf 981894675969933364) (lf 3288702993) (lf 3288702993)) (node (lf 8265082710607389065360) (lf 1130514567077117972) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543863466164312) (lf 7453223273088327909388) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 172041) (lf 8486367050803601473564) (lf 172041) (lf 172041)) (node (lf 11585104751532957909018) (lf 1116992771199893558) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136903762026697) (lf 1130514568285077542) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 909828289731313684) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 981886979388424232) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 119860189937736) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780391) (lf 1130517869235929162) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 136348770959400) (lf 1044946176573243466) (lf 1122313)) (node (lf 26941055082509) (lf 864785693166534700) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 134702523547656) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7047094321) (lf 909828288926007304) (lf 7047094321) (lf 7047094321))) (node (node (lf 401425) (lf 16644137080) (lf 401425) (lf 401425)) (node (lf 3959840787) (lf 119853881704500) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 1130507970141470742) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 7453340366678639755276) (lf 1007675) (lf 1007675))) (node (node (lf 102814874558611) (lf 9150566931048665137180) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684992669) (lf 109963645616186) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956382669815962) (lf 1130517867088445482) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 8781623037976501747732) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 981894675969933352) (lf 1351717) (lf 1351717)) (node (lf 954875284611965060) (lf 9150593979034708475980) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 1103512765085892696) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8781442902787499622436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 119856096297012) (lf 7969930299621600002122) (lf 1269899)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1130484879725854732) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 8560226073697495678984) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 6862963500321660567580) (lf 10403094675) (lf 10403094675)) (node (lf 65425170161687) (lf 7379535399074901999670) (lf 65425170161687) (lf 65425170161687)) (node (lf 1098997070629994644) (lf 1130507970409906202) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17249018049) (lf 6272586620770541846548) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386137229) (lf 864785690750451752) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144299327646) (lf 900825485301841984) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332690018385) (lf 1103500667773452336) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 828759098526138390) (lf 3375413) (lf 3375413))) (node (node (lf 56628540153895) (lf 116555346772008) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101532535098593321028) (lf 14227898452) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047028777) (lf 6051198663690790535176) (lf 7047028777) (lf 7047028777)) (node (lf 3408241) (lf 7453250308979743342630) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 548869) (lf 3391859) (lf 909828290939273254) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1035947767908483112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1008926170010091610) (lf 13490495625) (lf 13490495625)) (node (lf 15638249672) (lf 7010429355525432049672) (lf 15638249672) (lf 15638249672))) (node (node (lf 24740957921293) (lf 864791188308672523) (lf 8781623070961850581072) (lf 24740957921293)) (node (lf 8707709976289488437388) (lf 94565114347564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 5682263784414951669772) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 837769593363054646) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023641) (lf 1130525562596212762) (lf 2023641) (lf 2023641)) (node (lf 3195139) (lf 6125057704176870785044) (lf 3195139) (lf 3195139))) (node (node (lf 103364630315148) (lf 94564711235624) (lf 103364630315148) (lf 103364630315148)) (node (lf 4362592305) (lf 8486421113790339317824) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179345) (lf 1103512762401538096) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 936849887629803542) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3506557) (lf 1044936280029069354) (lf 1597587)) (node (lf 57727649128485) (lf 136347495776296) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 1117019159478976612) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742765) (lf 6125057697579801018376) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980976582794) (lf 12483387450) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 12482723892) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 1130493676355878932) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 6493929530858903093260) (lf 2023543) (lf 2023543))) (node (node (lf 954848892909928580) (lf 100066027552796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 9150539923744552026166) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288969) (lf 1103500666968145956) (lf 6510288969) (lf 6510288969)) (node (lf 3293453) (lf 7969741118750436147220) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 837769590141796392) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1116998268758081600) (lf 5033730115) (lf 5033730115)) (node (lf 59930430972003) (lf 1130522266477199422) (lf 59930430972003) (lf 59930430972003)) (node (lf 3547567) (lf 7453232287984164061210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 909831590682116158) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 7822239236948668891180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 666607519896076296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902830) (lf 8781397851398063046664) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695903) (lf 14630871130) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 112156897542196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1103509461987557396) (lf 1728595) (lf 1728595)) (node (lf 141303956185273) (lf 7453250294686092181516) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50029725442067) (lf 109961632350236) (lf 50029725442067) (lf 50029725442067)) (node (lf 102816351084699) (lf 136351656640566) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909840411) (lf 1103509463195516966) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7969849205141493235732) (lf 3326235) (lf 3326235))) (node (node (lf 6644097059) (lf 900825483422728232) (lf 6644097059) (lf 6644097059)) (node (lf 97926681079912863791333380) (lf 9150620998433449492552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643239) (lf 1130534361910591562) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473749) (lf 8191102056431446442020) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109960827576452) (lf 918828891312324652) (lf 1071984267011932264) (lf 109960827576452)) (node (lf 11068532859376786243596) (lf 900814490588217388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 1103492968507588616) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 1071957875511640072) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 864776894657396764) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 15033172020) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623812) (lf 1130525562327777302) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105595) (lf 5682272796012252938260) (lf 2105595) (lf 2105595))) (node (node (lf 8043492070650799079562) (lf 1035913683048103964) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 8265123232001670463546) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1576312652513787934) (lf 1130534359763107882) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3162411) (lf 7969687076654419230742) (lf 3162411) (lf 3162411))) (node (node (lf 55528894275589) (lf 954875276826345512) (lf 55528894275589) (lf 55528894275589)) (node (lf 1892559) (lf 1035940071595622476) (lf 1892559) (lf 1892559)) (node (lf 8121032807) (lf 1130534363923857512) (lf 8121032807) (lf 8121032807)) (node (lf 3506533) (lf 972878685588357156) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3408249) (lf 1071957877524906022) (lf 286739)) (node (lf 100067236438178) (lf 123152013983784) (lf 100067236438178) (lf 100067236438178)) (node (lf 15638143177) (lf 14630551642) (lf 15638143177) (lf 15638143177)) (node (lf 61030211084363) (lf 8559955857719852957704) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017446539126980612) (lf 1008906381418037302) (lf 8781695132953935151192) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 1116987273641803820) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 134702523580428) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 6493920523659648335884) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 918820090991247388) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728663) (lf 1103473179177041956) (lf 1728663) (lf 1728663)) (node (lf 3260675) (lf 7010501419716539875348) (lf 3260675) (lf 3260675))) (node (node (lf 516127) (lf 11543085096) (lf 516127) (lf 516127)) (node (lf 106115691389105) (lf 8265123235300205346880) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062288) (lf 138002266783818) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391803) (lf 7453340372176197894166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 909828291610361904) (lf 872488965)) (node (lf 10920940888539839889416) (lf 864785690750517292) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 58829040083011) (lf 16643981412) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315693645) (lf 7453223270889304653832) (lf 7315693645) (lf 7315693645))) (node (node (lf 253959) (lf 981894679258415176) (lf 253959) (lf 253959)) (node (lf 16040452263) (lf 1008911876090232884) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1103478675661520916) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 6125012663782550487052) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 8264979100320919928860) (lf 12282224791) (lf 12282224791)) (node (lf 16644513974) (lf 119858981978166) (lf 16644513974) (lf 16644513974)) (node (lf 14564368585) (lf 1130534359360454692) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 7231916391796985692180) (lf 3260687) (lf 3260687))) (node (node (lf 532509) (lf 1008906378532012072) (lf 532509) (lf 532509)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 1130534361105285182) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457353) (lf 909828290133966874) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074183301) (lf 102263909990440) (lf 1071961177267748926) (lf 11074183301)) (node (lf 837765199679471754) (lf 9150404810258172526636) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 1103472077786349576) (lf 1679437) (lf 1679437)) (node (lf 131407076245678) (lf 7969759126551875895304) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 136348770959460) (lf 1140957193) (lf 1140957193)) (node (lf 105564995944592) (lf 981901273039798324) (lf 105564995944592) (lf 105564995944592)) (node (lf 1745107) (lf 1130488178931875862) (lf 1745107) (lf 1745107)) (node (lf 9445854497302812360888) (lf 7453277316283856453644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224218816401005428890) (lf 8043645209526441345082) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 1130500274902138922) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277089) (lf 7969903248337021779988) (lf 3277089) (lf 3277089))) (node (node (lf 15235063971) (lf 105559827677224) (lf 15235063971) (lf 15235063971)) (node (lf 117111478853765) (lf 136352864600136) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1103509466014089296) (lf 15638257831) (lf 15638257831)) (node (lf 3440987) (lf 7969759141945038684196) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109960827576452) (lf 1008900883859898412) (lf 8191264200311683235902) (lf 109960827576452)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1130522262853320712) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007715) (lf 8560172030501967134728) (lf 1007715) (lf 1007715))) (node (node (lf 936845489248239752) (lf 1008892084880736284) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11363716796102272647188) (lf 819252) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486509076) (lf 1130493676758532122) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2105581) (lf 828744804740546580) (lf 2105581) (lf 2105581))) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 102261695742010) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195679) (lf 1130507971886301232) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309867) (lf 7453223278585886048278) (lf 3309867) (lf 3309867))) (node (node (lf 11544076450) (lf 1035940071326973992) (lf 11544076450) (lf 11544076450)) (node (lf 57729796874309) (lf 13691076684) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258185) (lf 6272523563778688778248) (lf 7047258185) (lf 7047258185)) (node (lf 3457383) (lf 7969876235535350530084) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 8781623047872106397734) (lf 1138821)) (node (lf 1035927981531652258) (lf 15033172008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035269) (lf 1117012562409242714) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 900822189384204346) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 981884780365135924) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1130517865075179532) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 5704687637) (lf 85769020932124) (lf 5704687637) (lf 5704687637)) (node (lf 105015642742935) (lf 918834386253217846) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 792723702625468452) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 7969732111551181389844) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 116553870114856) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 1008911876358930496) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 7969903249436533407766) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 864776894657298439) (lf 7969876242132420296752) (lf 1409392645)) (node (lf 58827831894059) (lf 1008900880973856812) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 137998776573974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906472108) (lf 8560027915313891016712) (lf 15906472108) (lf 15906472108))) (node (node (lf 1187979) (lf 981896878281670732) (lf 1187979) (lf 1187979)) (node (lf 35737416605737) (lf 12885426228) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 1130507970007253012) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 7674539165976971395084) (lf 16577781943) (lf 16577781943))) (node (node (lf 188425) (lf 7822284264148849655836) (lf 188425) (lf 188425)) (node (lf 34638576115739) (lf 123157516910646) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885001) (lf 1130500274633703462) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 8560081965106489327636) (lf 3227927) (lf 3227927))) (node (node (lf 794641) (lf 1116992771199516712) (lf 794641) (lf 794641)) (node (lf 15235375299) (lf 116561655005256) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103509465208782916) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7969903251635556663322) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 119856096297000) (lf 999906881764573252) (lf 73735)) (node (lf 24741897609229) (lf 837764095804915756) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1130496974085505032) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449944113) (lf 8560081958509419560968) (lf 7449944113) (lf 7449944113))) (node (node (lf 139273) (lf 15436177510) (lf 139273) (lf 139273)) (node (lf 3557187603) (lf 116555346772020) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 1130500273559961622) (lf 1794259) (lf 1794259)) (node (lf 2056315) (lf 909828289194442764) (lf 2056315) (lf 2056315))) (node (node (lf 87421711769747) (lf 9150539909450900865052) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685107357) (lf 9150449853951027707962) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331868826) (lf 1130511270018580522) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162407) (lf 7969930269934786052116) (lf 3162407) (lf 3162407))) (node (node (lf 12013887651) (lf 12885426216) (lf 12013887651) (lf 12013887651)) (node (lf 918844288368394372) (lf 119860458373196) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 1130534362313244752) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 7674638258362913259556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 100064886702132) (lf 8560199085085080240196) (lf 352267)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 1103512759717183496) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 811059) (lf 8560199052099731406856) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 1116978477548240924) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 868404) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098997070630109380) (lf 1130500273828397082) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1941693) (lf 8559964871516177481748) (lf 1941693) (lf 1941693))) (node (node (lf 1946329101) (lf 94561490010152) (lf 1946329101) (lf 1946329101)) (node (lf 105015911309471) (lf 12483117114) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 1130514568956166192) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 7453232285785140805654) (lf 3211569) (lf 3211569))) (node (node (lf 11544076420) (lf 1008922871206674472) (lf 11544076420) (lf 11544076420)) (node (lf 48933703852041) (lf 1035944469373681748) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139051561) (lf 7969624018563054534664) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457387) (lf 8560262117887677497380) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 7969786166841337839658) (lf 1204363)) (node (lf 26940786663433) (lf 819240) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 15033204832) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 8559964864919107715080) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 102263910334522) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 864793387331960884) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1130534357749841932) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 8559955859918876213260) (lf 958549) (lf 958549))) (node (node (lf 85771907383428) (lf 7527091322972686172188) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 8265096208204882935862) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1103489671851704356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 7010510426915794632724) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 126450682724392) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231151792) (lf 105560230625344) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 8560226081394077073430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 981870490002604060) (lf 8560226095687728234544) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1116987273641361452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 138002266234954) (lf 113813212455107) (lf 113813212455107)) (node (lf 7449960495) (lf 7674593206973476683784) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302667) (lf 116557561544788) (lf 1302667) (lf 1302667)) (node (lf 4362477609) (lf 1008916274136809524) (lf 4362477609) (lf 4362477609)) (node (lf 941365585509941392) (lf 1103496267847827476) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1693419988264583272) (lf 7969732107153134878732) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 729109) (lf 864776897476165660) (lf 729109) (lf 729109)) (node (lf 11585104749883086422042) (lf 12214632502) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930377) (lf 1103496269055787046) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195163) (lf 936849887495585812) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 1035930175722176552) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 9150593976835685220424) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1130522267282505802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244369) (lf 828753601907441700) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2751602697) (lf 94567328546860) (lf 972891881070067792) (lf 2751602697)) (node (lf 59926403915789) (lf 9150449846254446313516) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 138001058430984) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260479568) (lf 936849886690279432) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 663569) (lf 774704900767809564) (lf 663569) (lf 663569)) (node (lf 12550856883) (lf 1117012562409111604) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1103492969447112726) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 7969876222341210996748) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 119857237147676) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 918836585276473402) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1130522265135022122) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 6051225692985136201750) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 109957874253864) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646787) (lf 1035940071327170636) (lf 1646787) (lf 1646787)) (node (lf 7047274597) (lf 1130534362850115672) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 855785095276511268) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1400971) (lf 123154631229492) (lf 8560226109981379395658) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1008900881242652716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 1130485979237498892) (lf 5436465227) (lf 5436465227)) (node (lf 2056437) (lf 8560262102494514708488) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 7527109351664846848054) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777875) (lf 1130511268944838682) (lf 1777875) (lf 1777875)) (node (lf 17248821441) (lf 828747003763834900) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321998758028) (lf 900814488306286632) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144299262110) (lf 900825485704495168) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510338137) (lf 1130522265537675312) (lf 6510338137) (lf 6510338137)) (node (lf 3391797) (lf 7453277321781414592534) (lf 3391797) (lf 3391797))) (node (node (lf 56628540137507) (lf 1117009263874179112) (lf 56628540137507) (lf 56628540137507)) (node (lf 99135754527527676485861384) (lf 126458065109076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 6124985639985762959368) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441009) (lf 828759099599880230) (lf 3441009) (lf 3441009)))))))
set_option maxRecDepth 524288 in
private def p36264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b840d48de3228602d4396870d0eb64534179916aa33b463c8c380d72333457463c516ba2d60dea8b7c37d1a5e352c0df918f00f608dc12886eb0dd21b8415a827f0552093c01291771a1a01d48b780dd22c145be154918f00f6461c23e9143019606a46f15161851a016c37080b522921cb41c2870d06f61d6c179820086fb463c8c3823704a21b8413782730096359c6c4807705160df40c481a9034a378c676914300b2037405a872d0e1a1d6c8cc8d4b22c245248a6838505e60dea8b0c21f22dd1d5e8b08756a3370ab41905199a31e465e0259175839207ca1bec37d232e31e21bed175026e0df28cbd18f0096461c0325195858243dc100519390321d5a8c7d18f017e464a8c7c237231a1bac374918f050a464c0d28ced026e04cc8ca5193846e463415186e1232546566668c79009e440a8c9d16b06fd464640d873ea31f327c11b918d01a24544151807304a21b8436f8269049e34bc0128029007245dc686817301161c84382873d231e0dfc06381a9034a11346f18ced1b8e03dc2a38150a31f08dc8b5918d8dd61ba43708283050e01fc1549188a30f08dc37586e90dc202dc05c80bb06fe0b148c3828323170a1c8c4c1cb049d461e11b86e1017202ec1bf82c51b120e1489f80bd016e094437586e70dbe025c07380e30896375c1d18c791b8e4544184805700f2352c146821f14a91ed605a873f0e23206c395400982a21cfc3a187090e221cac3da80b5001210da11bc2371b3946163a187fb0f6944ce37586e70dc244ca8c1c6e10dbe460603e8168a28f451c0b9807b193d45fe37586e70dc20dec8b8c38305460e8a11bc6e122e208dc6c4838f06fe02e41634237a2d2359c11b82531a5e095464f917122f631e48bf81a522f945fe3708383061645f609b8ceca2f7012c8bcc0e300c945de0d09124a2e308dc8b48d67017603141518d8904a609546978c9f009645c48b79175827a04dc6668ced22e703ec0985171817645a46b38237054636241298d2f04aa327c1858ced009604dc8b7c06518f1458640c8718846f45846ce838f1b1208dc4c786e103de34bc10c8d4b22de0c241c15161846e1b848b7837e846f458411b516f931e0ab41518d4b1b1208640f78d2e846f1b7c436886b22a245a46b380b9035206940d08de319da343407b8237228145b62278436a2d70e3c6ce51698dc2455603f9154a2cf05cc417516588c6112a86cc08121b1458e389875ea2c31b7c0d481a11bc634348afc5472281457602080648fe720843f9515b861604c28acc0e50595455e3af80b50e261cc28a5c6e10dbe452a8aac2a9049507be0f7801b03ed454e20e806aa2a3062437086df031606346868ced229f01f48a540af816202bc8a6c1c304010df61be8ceca297040c0b65149858202d43ba88190e51295636f80e105821dd43828729016a11fc8a042379a1a451c8a180750dd61b8436f854714f2295411b890102a2060c0c0873f0e86012405287090e22113c39587b5086e02d41d380df1b7611b46eb514782de05c40b98ccd193e451602480a0a2871b7c2429141a1f6371a89fc6e1227b02e489dc0bb070544e60e4820ea26f0ab489ac1c90421200633087178e2e2002899c0bb01d244c61d1837ea25f007401481eca25b011c85b512b81c601a240ec81d0dc944a607482caa24f127c23951258dc21b7c891c07d02d944863478687223f0fa424c851486fb0c2c6ce437b86fa03141bd511d818e0dfa88dc6a5079a13da886d10d0f19446635285310da1445e0e981d50d3144561ad84cca227025423d47a3901e1dfe410877e8e2b204438a87a30711444635986a30dfa0c9c368510fa1ba00aa3c4c82b0f114436415877ca1bf0bb43c0c6e521be1e02360c69b0d811f1640987c4a217013c0f847938fa61f743c951098f821f3641587cca06f1b841a5834d05ca09223d4c8130f011c0e01280270b49133604a8182848f0aa412344c5854e09221e2c4c9099a0f1400a87a910321c0a25dc4bb017a131276fcedf04ba40da883c34b21e601fc0e582a904914416289850d0219440e0748064a203109c03550ff81fe047a87ec3b1218943ee0408493076211325f4c0fb023d2f7e5ef85df0bda2fa25efcbe30bce2f7a36ac6fb0da943e608f802503e543de3ab90f590321dd21a7c6e106aa0d3a879c6e1069d43c635886d2a1df0d6437c50ed8ff61ce2875c49321d30fa42e6c5c50b9a1a62873c0c30055439631490e38d3a16d4870c6e50fc6437e4098822a1bb07340e78698a1b71ad424983e8a1b3125422650d78d621b3286ac42300cd434e24e80caa1a31abc3694b5794be0d545ab50cf884a01a2866c48f0985432e3708b76a19303a403450c7854a1932862c0810926111a2c4c5890df1430e24784c3017215e2860cc690a8e31c285fc5150d6a42f6246840121770ea41f450b9891a10341f450b781d6106403350b58dca0e2440f88210f4142ce35585290d8142c61ae86f8a15f0d6c37c50ad8db610c4312854b21571b943e690a990562072853c69b0d7e16bc852c80f0fc320843f050a38db610c42a850a1896212e4065509f8216059a84ec69b0d561b0284dc4d309aa00aa84cc63d0c7e02d284bc62d0576199284ac6dd05b20d8419d421783a20a9c10b50938c56116a848c2bb0c5a098235ec69b0d792f7625284a917b9) (ReplayFast.packedGroup 6 0x624905801922b6481a905d20724130c2c89f8064a40b1c240c49205240e4494012801903da47ac4c75207831a062c66752058e12062465a818b189a087c4c751e18312062c0c68cf5196a3352384c2b50e11374e11d8711816a1c443b44c85a3c2321464447098e1208dc902806500d603ac2098dd2a40b08dc9028413081a374a902c01d10d61b84346868700da02e405d80bd227e0dfc1f483270c1a176a880c0452201480e36f90fb1b7a03ac8fcc40d00d947de243848323b6324c6de840d11eb01048954709846e1c1447a91f70e12121c4224709846e1c1447a91f701ba016c14891f918ae01dc05a91990e561c243b482910572070c03b823b0c2e21128fcc6e100fe0aa4125824f04a246341378025037a47ac8bb916100ea31328fbc0dd0dc2087c8fb807f0552092c127918d004a00a48bb91f923e601d4900c137199d47e636f847d0906121c244844d1b7a370407381a9019547de8fc91f723ff121c8ed91fd826e33828fdc6df21f6356a8fcc07723e947de10f80dd233247d609b8cd4a333070c8b09199145147ce03f82a90dc2092c1278251037a45828f8c80b0eb547be07b877aa3d7086410f8c50a3c3097412a8d1291eb1b840d2830b227e0e0c06080c9055223d4098801901f60194656813d18ad46d6405871c91eb23d465a8131003203ec0328ca3027a313247accb50dd61b8436f81310032009c07d8065089a06048da8c49197a087c30b89c11412052447a51b58dbe05c409e813f18d231bc30b85052182256a422c6df21f631a2382c237052221ac37091e1236a47ac0d2830b06f60e0c1c280c101920aa46998131196a33c40c591e50dd61b7c01380fb089a32ac0c08d3d02e2185c422895b016a151c3948d450e0a15e43a5857b037547b632c8d40a36b1b84038807500ee33c469981a12369478606691e0a3d721ac6698137026604e462a8cab1a8647a602191e7882201aa8f2c6df090e478e87d8d3c8ef701643bd51e181b2034c62a915d190d477e415878c9ba7196432b8dd2a3bb031c1c151db8dbe43ea642c25319091c8e40d8722a3b30bcc8a650a98cf61b948548804a3af144c6e651d58a2632628e9c0e723a3012c05051cf80ee016c0e191b704761d648e6c81b0ed146a68d4875aa397016c8db51c9831605cc8e3c0b5011a471639488190e41470e03d80410141470603391bf8dd601040218184a37b1cb405a51bb8cb235728dcc1bd049d46de0e18202a36b44941548025049d465e154824ea30f1b7c243914ba1f635da65ac07d229521ae11b886b230e0ab437586e70dc20e8c1bd837f062e02e466d9197026601940218cb4a36743ec68050cf808a433a8d8c0650086011465351af8cb2364a8d6c08b05821c8c8d1c81b0eed467e0218064a33b020424580caa30f46348b482ad0dd61b8436f830906f644fc1c1820f070a02fc06381890352068400d8029037a07240c1844d233e461c67b8c8d1a32353c6c08d7702e6151c12b8900a30f01648d6919d230e094c12a8c84a33b016469091a3233946b637581830dbe32246898cf51ab6358412e81730a8e24028cfc1a5017e45a48cf8cd4a357202c39b51a990161cb28cbc13718bd21ae8cb886a8ef702d4396870d8e1a1cdc09547138e261dea8d3c6591a0546868d08d070336333a8d0c193032e339a8c7c61719c1461603a807719e9459607080d918d921ae15686eb0dce1b84435837f07060c241d1513199ee064c66b486b817206944358cd1026604dc6538c511adb0124032486b834a02e44358cd7026e457462d486b846e0ab403d837d10d635b40e081a50312031c129913100f61b7c32c8cdb1b2601648c391651b1d44c6184820e9adb0ab410783091aa521ae37586e9055a01ec1be827f046e1b7c00d8025005245dc4358d6d0172031c0c481a9014a0284226844f02de44c40d2918ea26300948bb81bd003601dc14b91a100b244c48d18cf71b0235dc07b84890a8e185c21d918502a146963fd8742a3470894129918700ca31a28c3c29700ee121c30b823b0ed21c2439580dd016944c668c8cef1a52348407b80dd230d35b615686e107060c2489880651a3635b41128c5ea3431bac37482ad06fa09fc370919f07060c2418b8cdaa33f00948bb80290dbe031c0d481a5089a335c6688ccf19c2339c12986170a8e29e28c7d18f19a921ae37586e9055a01ec1be827f046e21ac184898f145246646a951318dd61b9c37080b9226146663708235138921ae01291770052006c37586e9055a01ec1be827f0dc21b7c1bd913f07060e1405280a1018e06240d481a5089e05bc226919919ae33546738cd1199e3384148807701ba12242a3825310d645228ccc059231e46648cec29700ee35dc6908dc104a603742449148a333185c514518f9a9e33d46b08d5b01ba0a4403a80f7230f12242a3800886fb1b848cc42378dd61ba43708237231e01ec1be9151055a461c13f919983a2093a8c3d15122d636726ddc1c100ee11b42318dbb1b8e00fc1d38014a2d71b841c7830906f545461be8d2f231e461c6a59151043646628a8d15122d545be1798385232943de87b82c0a2d70df46978d4b037e016c8c7807b230e08dc370916f1b120a8c1358d6700ee0a4c8ce916b07060bcc100875b10161cb4065847d016945ae11b918f04d6359c149807700b6)) (q (ReplayFast.packedGroup 6 0x1c92936c3390471499637081a124b70a8c1bf520180ee08e24aad261016905a603e86eb0dbe1b8415082c7017203940b4879da24a03f40c34751853e093a2b0c6e112a90df602b878d196a01f40ab82f314521b7c34886870dc248041c2925b018a06240d081a3064a0df402f8c1911b604f409b8ca12476339c66a80fd052a05ac1b3816f0f3a1f5c3988751016a15840dd525ba49e1e323c7c8210f1d49563fd876ca49f449407e8cb5026e48e609e8ca0a4031e3465a81570d221a1c3709201063e0c840d082ad06fd48063c68157145232d403e86eb0dbe1a4434386e90dc2480409e8137194248e466b921b01fa0c940b682a101720df416391750509491e02781f2a43b02e4166520180ba497c672822b026e493c675478d82ae28a49238cf70f1a313410f8cfb19e20c34900478da48e33dc3c68ca30086019405d80eb243a340c32c8d0ca2eb013c8ba52478f1a328c9198c4d24021e346518a2901f6491c1508cf1043633bc0a1804f1a0a0494282852d24aa341a923c78d194603ec51486eb248e33c410d8cef009e047c0c180e524d9493e3658332a48f055c1868cfaa3a31dbc3eb872692d3039413982c6922f01ec072827323a11e3667d878d19de043c48b8c4d12d201148bc9243909225ca48bc91702ae28a419981350282333c682830d0d9633c41118d0a8f1b245c0ab8a2915ee33ec199878d189a086c678830d026a333a3c6c10f0cfe1a3c4b4878d09f213ec29e8aeb808e01aa4b4c6eb030a46fc8bc491782ae28a467d8327027a31344b48af5122e33bc5758d0b248603a4036813f084e3412921c6eb0dce490a4b4c10f1452044c48b8cef03c625a2921ccf7043233c4904c309073d25a6375818112d1245e09e8c4d19f6043c904891692ab0744153824e922f1bac373925b021e1bac33f868f00a6012c27d81850f1a2b5c08a89168f1b044c08b895482af1bac9278157194606044b9811315ed055e514878d2196493c5a28cb524ca491c05c80c500fa1b9c37590f524620d7c1cf86df0dc2055c0b5818724861b9c37590f524620d7c1cf926d84e60b2a0abc0b9196a328403e801902ae490c4b9817718fe09cc0505247996a499437386eb21ea48c41af839f248e490e668924315ed49ae150820ea4d31afc933c6e5101e208440f52658dce1bac87a923106be0e7c57b86a105f20b6415a8c2d03c617c4175822d24c71e0c3b1c8030ec5494e00c8041030e05aa927c78d1452494c03e8cb5243603f489280c50346495c93181370dce1bac87a923106be0e7c3748c45168a0be462a924f06fa314462b828504ae2a42931d25f19ca339c6258061179a14cc2048c210b02338a930c7fb0e5d497e09c814318953396672813718dd4976343868f0a29494e3c690f524620d7c37586e724a6333c09b8c4d0086496e03280e9073d4966365832ea4af02e48cf525381f604c405c81a71a0e494c92acc210afe1424682525394521b9c2c8853300da31340308bcca4a3192c676524f854244e2926c32f07391e363c690caa4971b841c7837a8f1b1e345a25249804a00640f9524780fa1b7c370816d02d21bac012801901fa07b413981868e0b1c1469b5245881612fa575c5f515d548266518133027a333c626804524111e3616c8af70d4228a436b833d0f1a20ac3be8af705d6490e0f18c2ca4831aac35f82ff04420e2291fc2bf071120464098810a47b1cc405a523b99fa32d466e5239999e45146505237996a33ea3e1c8210f8548d635082d505d948ce074919ea45b093c6aa50f5870a48b486547678ece43d416052318dc248b45aa522f871e33ea916cb4506c22ea2915c23f0ed6202c3ad9229a36e489e2db8644a44b0b5417552239b46121c6d7521f80fa1b8490f522183420e0a90fc24d049600940629124996b067c65a521b80fa1b7c37080fd02f605aa907c2b1235f124432540af815e263a6cdccf50c2e3402057c2b5241e21ac11b80af1a72086410f82211a36317c6cd91af226702e489951afa19e46ba907c0af0562486c4c78d390432087c68d8c5f008a483a860d0c11899486e15885d70c8d485e24e864a83ef0a2c1468d32815f0ad405787050562263c90b921b0612487462a82251a22013c0fb521d8086483a90dc0af056a1c1415886e124160e0a90cc48523c5485e1589215242e0c242eb8214a42f334c0998caaa42b1b840d2921386160e0a902c0e323854586158864aa28b03f48bb4ca7817202fc8a24849909231f40b88c80909305dc0b98ca2815f21240579205056245a4375867f0d1e483c00c804100860114023917722b6060c27d80dd194e461410c9160994f329c0998cd0a2c345a48b088df13020454656520f80ca02f43254849815e48148b480dd109200648bb918522b6483c8b0821f23d6312c027921182663122424c8492422456e0d2915aa42345a44249177230a481406e80af241e45840fb91eaa41f47d462b51618562070c87b91609093481415888492417031c3254849804a481415880dd015e0a3402d86e106fe0e140f691eb1092452487bc47d0c9502be90282b1051a45a437586df0dc2062405591e107060dfc179830b070a481c03e912502d2009400c80fd030e07b48bc91eb21ee02ba902c709240a482c0c4912501fa006403e86df0dc205a43759179030d48360c68ce0a417) (q (ReplayFast.packedGroup 6 0x202c38c87530eb6457c6b3824f049606f40e582511a5e086c01991570402018c0f5814305e6178c6ce8ddf24b2379a8afc42f1a1a01d40c48057228602d4395881b0ed21cfc05c86df0672070c11c8251228e457c0a948ab81ae33ac0d28643085e1b7c4558d451b52341c9498d6106724af4962c48725554af69498d61038610bc68380750312015c36f80b50e56206c3b4823f0c2e4aae87d8dc0a52710bc68380750312031c06280bf00ae1b7c370824f005206f40e5844d1a52370410d8033090e4b22455c0d719d6069437586df0dce4aac1cf929311564b1495e8d3b1a7a4b2c69b52cd870e2e5295ec0c5259a4af410f821b1a314b3637386eb034a0e7c06280bf0dbe1b840de81bf245a093c68c8d5b25970e1c2a38b94a57b12240c4805700ea02d439787fb0faa1cb4405875b0dce1bac0d2839f04020bcc95e848903124b1c6d152bda57a0e1c96592a4a57b01d424486df172a4af4965c5471aed22ae37386eb19d606941cf8489085e062406280bf0dc233c467e8cf719ea087c1c3824f115606f495e52938dce1bac67581a525560e7c244842f031201dc9498cf119fa33dc0e1821f070e4af2955c48901ae10bc36f92ab06fa33c496590fb1b354b2e2178189018e031405f80570dc2093c93d925f005206f46408cef00e600bc10d92c9816a4aee8ab87290b6e206438c92baa557122406b818900ae01d405a9293258a1cbc3fd87d50e52206439080c5017e1b8496485471ab6092c93d82512556324a964c1890ad14b1e2a38568a58b031c06280bf0dbe1b84214844d0052093c8fd52938912035c0c4805700ea02d439787fb0f3633ac0d286df21f6062436f92972526368a94bc6df0dae1b8419c8b6b06d22ddc2a385450c2a184469e8c3f252b0bec17a90a8a4a3185c5b44ceb8c8604dc2178189018a02fc02b86e1199e334c6738075258a4a549288cd5049e00a40e58cd104364abc676829b19d6455c06c80cf252e335a675c0c70d0e1a3c2db85b919d60fa4961c40f0a29455e8ab8202a4a304dc06380c524a204dc3218ce7085e333c36f91db19c24a4e2a390998c2e3062321c137034e334c321821f19ae4abc2178ccf0352337410d8cd124be335419c92c500ea0a6406b818900ae426467686df047e1da440d90fb0e56338424380b4a1331b7c67686172525190e09b81a719a606a466e86910d0e0c9432190f5254a4b142178ccf00ea0a6406b818900ae42643af87d70e6202d421991db19c1426614c86e104020d844e24643826e069c66992c5085e333c03a81a919ba0a6406b86910d0e0c940c480c7018a015c36f9099040616dc321864f19ae33b487d8ce1090e02d4394872b1032206c39087692586335419c8617047d190e962842f199e01d466e81890dd61b9c15a839f24624abc676864325794b1606280bf0dc206f40e1824f19a9426602b8137034e06a466e842f199e035c03a86910d0e0c940c480c7018a1bac373875f0fae1cc4962839f2462426492852c5834e04dc2178ccf19a606a466e829903121d7c3eb875b10161e6439392c319aa0ce41b252c3885e069c667807501ae031405f86e1049649ec12892ab18fd4b0619c8b0aa57f185c6aa52bd8536015c06c80b50e5a202c3ad82030c762ea295dc3e907d6018a403c821100e19ea95cc2010ebe1f5c39d812aa56f094411c52a58dbe1b84952836116d54ad636f8b94a56718f459552b186720d8a957c0c7255b0314325522d818a02fc37081bd038648b2955c02f02e6022a954cd6724be34ba94ec295051635ba217c137085d4a6e06380c5090e46e46f152198dbe486294cc29d1acd344e9378d132273031489c442f885e05141be8cb519a649bc66a91db19c2185c6769239818e03148dcc5d70c9d221e1c282cc885f05141be81a3034232d40c480c5017e015c36f86910d0e1b840fc8325253604dc66e8ce701ae0a6494a8887253248e405a8c7f0e521cac396802f1032206c40587210e0e1d6c8dc821b19a2497c66a81c3085e05ac0b7808b046a2c2a8dcc0c5017e1b848a6820123723352443ccb5034204dc66e829901ae4a6c348868703f20c940a2837d00ae1bac373839f19ae087c1c3888725394a9e2449142a35346a410252a58dbe2cba951c7fb0f354a863fd879b06cd4a6e09b929aa53f02e406282cca53705141be81a1196a015c37586e719ba035c14c929b073e4a3c10f838711564a7665a81a119ba0e1c0d18ce7252a0624370914904a2487c66a823516b14a6e65a81a319ce4a540d08cdd0532035c0a2837d0312031c06280bf00ae1b7c3709299016a1ca440c8721247231fc017813d194203f40b5816f011a022c22782510896487c6708cd50c2e4942217ccb5018e02fc36f802701e203f42268015194233842178177011948e665a921b24714a6603b807319aa4a5e93d8c7ea52b1b7c2429293a1f63382948c48501694a3e6b782f919ad4a3637082a324414a2e87a8b54a5131f5c3b74d198dc234646a7918980fe4622941d2831a19497e0e5925ea50f113469052858192130a941c3391acd1eae40587aaa503072c141527f81f6456a93ec39f066549ee03d86e104d6092a93cc2a50c9549de8e280b4a4eb012c13781cb03d949ce39580b4a4e3353c19c8d6ea4df01fc2b0525f8dc201fc134824c99cb497c6724725a36a) (ReplayFast.packedGroup 6 0x48aa973c49100ae4b9a978d1af25df4bac6e0807500ae373406d847f25c2032414482a5055e0ac41558d811a8a36a46b0821f0386065497352ed871e365a2f1c0570dc215841278d4503960a642f18d28a5d74b8415892e525c2151c0cb814b00ea1b7c87d82ab055e0a9414480c900ae356c6bb8d3d043e070c32285b704061d6c405876b0f3208e415d8364885f10bc05a52e7a44e455a970c49b0c954b466bb8d5b06be1bac37386e90dc2039c1cf8c9305064a6e12a8a52a3731bac37486e100fe092c12780cb03964b420a5c14b25ce46e494d82b125c94a6e970929aa5af094c057529b8296485609b918e8297052c96b929b1b520ac490a8d96a53701d437083391ac201fc2b082ab2536093c6a28dc1037a072c14c8d2904364bac8d78dcca5d7015c06d847f22ae193e2db849b0c9d4b5e8dc92e50562151c96b92e1892e192a96bcda3056248546c751b98a8e052c03a86e106724b8c03f85610556093c0de81cb253646bc8dc52d181ce0a1a94dc6e100fe0aac12780290dbe125c22651b980ae36f469e8d210936036c24082990436193c2db9156a28f1244689c2ab0c95178e05a821b006610be39691b500c502ce06b85e3018e031436f80b321f646e496b40b3816610bc2f1926f230a062406380c500ae1b7c3708d130352069c21592af228e43ec968929b0e7e206c39592e101694a6e0a8815301ee0ce466e5147a55e344c0d480b30dbe1b8494d914721f64b8695e9222a28f4a6c95780c5018e178c68981a90856069c059842f24de46140c480b900ae1b7c05a872b10361cfc3b487b3228e43ec09b8cdd19c24a1c21e529ba5a2344e2f1926f25364abc06280c7085608dc14b8d1322d6354a94dd2af0bc6344c94d80b3085e49bc8c2818900ae02d4970916b034a336a970c72f0ff61f54395881b0f661da439f91850312031c05c86df25c2054c0a8801125d20ce46d790fb087a368a974c72f0ff61f54395881b0f6647ec6b08437089e15942bd85810afe35746af840909794b860c480b9017e1b7c0b79239228e4b6487d817102e6368c65b8c910c2e012421d844f01454b6636f86e1257b0ce45b551479b5e451c19c825102aa003c11c52399ac206c42b247338e6602d28ffc33923fb1b84964518f99ce151c6704dbb9bc6151c8a040b38bc6031c06286df23fa06a40d3842b016643ec8dc8ca1826e2d86676848719c11c2e93791b9247110ae2158295052e46e46d7442ba4de35548dc9298816702cc8fe81a7085e178c93791850312031c06280570dbe02d4395881b0e7e1da487d91b925a210ac0a7800f01ee08fc8c78cec885747f496881a90abe0ce495e40b3a3fa069c65092af0bc649bc91c8d13085e461405c805723fe05cc059814702921b848a09147193e11fc219842b04a209cc6eb8b61047a34bc6dd876b10161c2a91cd1fb090e359a650d1fd0352178c93792391942329e94c92e0994347f421785e324de46140c48057016a1cac40d8769029205bc0d38d13085e178c937918502e205cc09b8ca118fe245c6535239a472178a8fed2d923fa4b9e09b8ce6a3fb4b6436f854721f647f296cc5e3253649bc971842f230a062402b81a525ca0ce414a80b525ce1cac40d873f0ed2053c007823904a210bc2f1926f230a062402b80b50e5e1fec3cd8d130172031496c8364a537031c06286df0c964a9c94d92aaa5cf178c93792e3034a4b9414a842f230a062402b80b50e5e1fec3cd92e5052a0ce40d78364a2831b7c8a052e58dbe36a487d85471b454b8e8fd85471ac14b866aa82971b5d4af609b92bc99b704dc66d52df8b02159295bc2510595329e66a8c7f19a2329c0e092b6a5bb16045b652db8172031416552d9870a0b1a96bc5e324de10bc96ac37d25a7366c686443d8c2e10f2968c5e324de069c8fa52cf8dbe151c4af5299852a4a628f7c121109144e68b58d969a27344c89c8d6f034a47ba89ccd13018e031489c91870c963622964c61716ed4a1e14a83390022004c0aa8435047d44e621785e324de46146898d4f052a062402b80b50e5e1fec3cd842f1a2633dc2f18189018e031405f91391b02069c8f7c13719ad44e69378d4f052a0ce436f86e116d60da42a382f31aee1134014820e85fb0ce45ac42f785fa0bdc8544d9da3de3352689c5e324de031c06280bf0dd61b7c37386e90c9621ac1cf92cb1a260e1c15f8daf1aaa362c6ce80290392113413f8da30c2e262a6cec5e3018a083c18692c89a27178c06380c50c9621ac37386eb073e4b2c9379259085e1ba437091391a2634346b38a5304fe07242f180c5041e3674186917c9a2710bc2f1926f230a062406380c5017e015c36f92cf22920894968820f1a2648c401481c90c2e4a1a968c42f0bc649bc8c2818900ae4b3c05a872f0ff61e6c1798366a27310bc2f1926f230a062402b8daf259e44e48a452cf8c7a2ea2965c2b90576275a89cc22522724b2609b8cdca57b36a40d38cdca5271ca405a4a53870e0ce452951399a3a362c1869138a4b34a741478d548bc7031c062864b0bc5457e8c28cf50386455a8a1c6df090a46ca675c5cb1b0922ae36f848521f6368a2f1cceb034a178c321c64305360a7469d46439a960a646d745e381ae33ac0d28643085e062406280bf00ae1b844558d4b1a1a36bc6f1914300ea02d4394872d1032)))) (q (q (ReplayFast.packedGroup 6 0x475e1f884aa9943020436f844d0756112c37482a1252a4a5c06541c580be475c02f81c5194211f419c848708664b9c3298d28a5db144c2818ce4a5cf1b8423e835f0d221a1c97392791a72352c28982f9064a2c1a973c35f0dd61a4434386e70dc2144c19290f5073e2d5293dc38716a932860e2805f194247fc8ebc51319c2140c09d8dbe9943017c24c8d290ca6017c24c81c5052a01d40ca8339038e070c17a8d39194244e66758644a243475c6714ceb80ae16dc8ab821f044633aa650c2a5194134e62898cec85eb065403a82f4994312641af80b30d221a1c370864b0a2645f41928ced05f2221261bc0bd01920b2a3bac48f093a375a0e2c6df21f6017c2de81c50a2632820e2c05f038a49bc216c51319aa140c09d8d5e838b44e414e8075032a017c216927b038e071428982f519c1071602f819500ea071c2a481c4838f144c66985030276350a0e2c07f053a015c05a872d10161d6c39488190eea0d7c34886870dae1b842898503064a35fc10f8d39049a094416090f50c76455c10281c505f230dc0e34d398e5a202c3ad872910321c6402b8029037a072c10182010b6e0be48908cd107d634e26bfcd7f0276335a954c5030b2949ee03f805f01660a7c8bec6df0dce12642bc80cb0a0603b42ca442d853a01d40ca8d330a2610b289cc05f0b7a34a6289917c98831cb4405875b1ace01fc2b08d4b06be190c05980570dc24aa414f821b037e093c100802505e60be40988cec8ca70abc32545bd893a144c2818d131abe04ec66a45bb851e0a6469b442d85ea335219bc49d24f10bd607b82f90ef5017e36f90fb00bd052e179836880bf035c02f4147853e49ea02fc14b00be378c6e08487028e36a417a8d610c2e0cdc6a2913910d50cde02f82fb1b02087c51442fb81661b8415192ed06fd0bd603a80b300ae1b8403f8561055235141278383053606f40e582f31a52086c100875f0fae1cc40c580b4828f052c02f8de3028e49bc8ff8d60828f052c02f8de3090e01d40ca8057053a02d4395881b0ed235140a38d610c2e0ce40e1823e828f017c6a2814b1bc6121c03a819500ae0a7405a872f0ff61e6c2a48c410dae051c6c0821f0ca60cdc1b490cb05f60bd430990a8866f194c03a8195053a0cdc0e385bd0b7642a20a3c07f0e56206c383872910321c8402f807500ae1b8414f927b0496093c64c8251037a00bc90a808b085a051c00a4d398066018a382c7051a714a560409294a5a30eac94bc0e508f54a5624580ed0195017e36f90fb00bd36be11b8dae910f221c1b25215805e023a14bc973029b18ec4b7405f8a8e052c953819700ea0a5c0a68d5b00be368c15682a301ae4bca02fc547029a356c14b828902964a9c0cb807500ae0ce402f82a11aee036405a872f0ff61e6c6d84c3f8af6159a02fc14b0a8e371c0a68d5b06720a5c14492a7032e01d405980571a7a070c2a280b500be0bcc17c918f0262142407d8dbf028232f202fc05706d21e64405875b00be08022a2c5471a7a1b8419c8b770c2a184461f8545032e1b5c39787fb0f364a541b4414d852e0a240a58547254e065c03a805705520a7c6d18d7701b202d439787fb0f3605346d8c38706c905360a592a700ea065c14b828900ae151c14f8d7701b202d4395881b0e0e1ca440c87190182158469e821f1b8e0aa46d180c9252e30fc2a286d7029a0cdc0e385b70b7242f46e28db1081600d41f48063074a0fcc00a8dbf03fe14243bd918e838f02d4396880b0eb6455c10281c705f6194c8544297a52e052c2a38dc70a8a4a9c0cb80750166015c37092e71ab60a5c97892d11b460e0c06b80b50e561cb4397881b10161fec3b4875b0f36485497752d19ab61b8419c88a7019603b496852f18296151c6e392e71ab60a5c953819700ea015c97880d701694bc60a585471b8e4b9c6ad829701661b84396880b0eb64bc439787fb0f36371c14b819706720d941c292eb070e35da975c0bd05994b9e0a585471b8e4a9c0cb807525d64b9c95d52eb81b2033c6bb927b19254a5e0a58547254e065c03a80571b7a036c9758289016a1cbc3fd879b25ee356c94b8da3055a0a8c979cd3d1aee087c8cc52978a8e36f46e3929705424bca94bc547252e371a97bcdbd1b8e0a7c97952eb8a8e36f406d814b1b8e1514953819700ea02cc02b86e125d64aec6ad8297016a1cac396872f1036202c3fd87690eb61e6c97792f51b460e0c90ac31724294bd619c92dca5e719646bb52dd9b7a1b9c370859325b94bbe14b80b30dc234f49798da307060dfc17992eea5e734f40e18297187e065c03a86d7067208e411f83690c4e185494a52bb80ae1b8403f8561049e34f401481bd03960a6c69080b5043600cc95d52eb8a8e36f406d814b1b8e4a9c0cb80750166015c37080bd25ce356c14b80b50e5a1cbc40587fb0eb61e6c97592f1a5ca0e0c1bf82f325de34f41848d8ea5df015c8a6821f1b1e0e3c6bb52eb8a8e371c14b8dbd032e0ce41b283850cb20b346bb5297832e0a5c94b52e78186052c2a38dc7254e065c03a80b300ae1b842b0824f1a7a00940de81cb0536348405a821b0e5a202c3ad820105e604c41c1918f05f2368a0a5c6df21f6052a915d1b50ed5052e975814b00ea015c6e092ef09224bc414482a5055e0ac41558d811a8a36a46b080d90386087c0ca92e70866) (ReplayFast.packedGroup 6 0x4ace24d8652a3c7478c94bc1950326302c2898cdca3c74a5c24d82fb00ea478c69d8d13051a49446aa51e380ea015c94b828f016a1cac40d87b30ed21cfc39488190e32126c17d805f0dbe1914959833921320554008800f094a33ac21b91e2a5674a5c24d86450c960aac91385cb07f2359294bc2fb00ea35bc0ca849b1a26194c6a78d370b7649460e19138a44f01d4699821f244e4c0a8ddc6591b5d426602f807500ae0554001800f00c60ae411c4ca1a4e22daa385c64325ee4542215d1bb1acd07de0fb82931a6d0bee02f80b30dbe0bec93782a1085611f494b870b0c9649446d7848721323282928d2a700be02cc36f86e125664942650cca11b794a5e23e848308fe4a5a215c42b05f60a84937805f028a02cc37586df0dc24aec1c18317258a192c11b91f5257e03b494a80cb00f623140c18617107e05cc64952c5891a4afe09b8ce2a57710ac17d82a124de017c0598b610c964aec96c92bea57736946d780ed252a4aec06552bf8dbe357484cc0ed118e032a5b0ccdb25b22d8266dc48d1ab910b624e84911b9910ae0c5842b05f602cc15086e119b510ae84c82fb0542017c05986df0856194c2168daf1b5243ec8be92bba242368a216c2a124de017c05986df0dc2494421692b38672226c8be52518dbe1b846b08de321f60ce49288dc0885701d402b909905f60a8421580b50e5e1fec3ea805f25bd45ae22988b6a1330bec15080b30dc2426466dc38322d60c5c66d5099a1321264605509985f649bc24d805f0dbe4acc6aa8daf21f642646d152b385f649bc24d8ca700ea015c05a872f0ff61f5402f86df0dc215a495e9199893235826c7c0b50e5e1fec3ea9198981706540cb8da88bc7127c37385810b261b7c60542fb8bc6017c95982fb24f208dc37082a301660dfc1c786df1b2643ec0768d8f019601fc46286171aa50bee95985e30166127c98282faa5674acc2f186e1054602cc1bf838f091a364a959c5e301860a8c059917d05f7127c373859305f6017c36f91a8a553127c36f86e70b2635148d4c581181534a68d480b48ea70a4c8a645e38bc61d4c6d280ed00be02cc36f8d2924f236bc87d8da32242032c14f9306a2431b7c03f92bf118934a62f1875316c312346d2475380be1b7c34886870ea611f4890927921f6144c1928b611a52479417c92b2a2431b7c89092a7258a378a890c47d24f11d4e3a981c70ea6178c24c80b324f2190c36f85790abe017417a930f22411d4e0ca807500ae178c3a992790c8602d439787fb0faa017c36f86e1257a02cc9548dcd1ac203b46af52a9832a466602f85689bb305cc9674753832a178c02f807500ae1b7c37080c30192126c32180b50e5220643908753091a35045b583391aba4bbc92f824f049600bc692801b004a06f4128821b03d2022c089816f023e33025ebc81b0f65178e2f1849f01661b7c3738bd71b3f4aa42bc4d5f80fe0a7c0654d578102112a5ebc4990bc7127c02f807500ae1b7c2f18c4117ae36a469d819721f6368c93c86431b5e02d4394872b1032206c38c873f0f664be41d280131b3e0fac6ab4c418dbe120423f92aa97af06542f1805f00ea015c93c8643016a1cbc3fd87d517ae4b7c6a24bd78dbe43ec03a819500ae02d402f86e11882357c95e872f0ff61f54395881b0f66065402f807517ad357e1f58075032a015c1d280131aaf0fa42db806122ad310636f805f0dc2466495e86df21f61cbc3fd87d50e56206c3d9819500be01d46208dd90aca2ef42be8d57053e4aec25384369aaf47ec6af8437080611446ab530b81ca032a981c057016a1ca440c871900c600148ab45e380be01d402b86df0186032423e85e31b52065c87d849b1b46190c6d780b50e521cac40c881b0e421ecc97c800726064c1e84c8d54a6071b840a3824b19220944229808ea5f310f421b8d5508a6051c6484d9f8dbe43ec6d1805f00ea015c37483a5000e00441d3806302a2367c111821b02de36b468e840500a6245c23b83d697af127c36f86e91bb21594251843717ae47ec0a384769bb337046b08437028e114c64c45e380ae017c24d847d00ea065432180b50e5e1fec3ea92f90bc60fdc0ca847d05ea15a467385091bb14be60ca847d16b715a46a245e3a3321b7c87d872f0ff61f54395881b0f66017c37085e318820ce41f08b5a8bc7065423e80c90186017c03a85690bc6370421e8d60a3331cac40d873f032a017c03a801102a2127c36f86e70b2606c46054da79922051c6aa405f81ae017a0e2c48f0195017e02f81c52332369c156921710d546660e286df00be02cc97c857900ba1b841508da707060c5c983858719c9071698586df00be02cc97c85790abe01740e28da726064664987c5870a2633928ccc0750dbe35046bd9121043e43ec0c98dbd090e46648f98d5ca607369c02f80b30d221a1c37082a306fe0e0c1c785130641071697c81c5260636ba986d1611b5d4c2e24f86df00be02cc97c93098af24c1e37392a8a60b1b7c2bc86910d0e1b9c37082a306fe0e0c2ca838f0a0a0c82981d1611b4f017c0e285130a06337409d8da6a60336942c38da6a5ff039497852fd8dbe4bee040844ca5f3126402f52f785220a6c69b51bba376353a0e2c0d703894bce17c8617160d4bc615080caa5df325c0a38d5c838b1b7c87d81c4a5cf120c94bc6532281)) (q (ReplayFast.packedGroup 6 0x333c09d8d049397017c6898cf5038601e467b80d9014e341c8a19138889b334c09a8caa8897017c05986df0dc2112c67e923b00fa272a225c9bd01661b7c3748cbd1a2249bc15082fb1982333424f80810896113496892f09a231b7c87d89bd0c8632f40598d1105f60a7c36f86e100fa02cc0b680fd196a346464b8d658dbe1b8403e80b302da03f465a805f06fa185c3984d198dbe1b8403e80b302da03f465a8cac9a23017c1be80b300ae34346788d01199a01e4243807f24be051c14f917d19de320405381bf0436033c31d915685f71bac36f86e105f5333602f92d49983017c1be80b31a06343494a8d9a997b017c65e80c9018626f405986df0dc233042468d02997b032406189bd00be02cc36f86e10932029c666926f253232f465a816d004a03f410890fb24de017c1be85cf1a2232b430b86551b8934466b386551ac9333602f8499014e26f432180c9018602cc36f86e1197a330665a816d004a03f412790fb00be0df43988cad0c2e325a65ec0db08fa0324061805f06fa015c36f86e11a1a43ec6cd8d0124be051c125807919de320412880b50066114c8e2808e996f185c66a4cad99da328609a8ccc992f338409a8cbc988348ec67e86df0dc201f405989cb82da03f409a8cb6937b0a9497048ab8dbe1ba403e807b0102320423b916b1a011cc666a870b826a32b231cc2991a650bee03e918302da03f406580e5030d054e2489278814f06640ce8ce7196a341a02fc0d700be0bec05381530c7208dc43581c71942479231cc153014e11f48b0415380be1b7c3708153257a18e2382c387169d18e605386390dbe43ec9114639814e18e415790f68c73029c02e863911564bb46d4463985f6017c37586910d0e1b9c31c839f0b7a144c19246398c721b8436f805f02a60ce46208d45043e26f231cc0a71882486410f815306721b8402f86df137916f695292b482a7029c17d805f0dd61b7c3738153038e10b4243839f21f6368c2b0c387256910ee36f92aa885b1bac36f86e71b5e359c03f85611a960e7c10f83871395071e8c38d8882a7029c05491fb090a16f46b040a988fa344a053c2fb00be18e405380a910d61c1436f8a0c8153029c15880a901661b841c1863902a60a2c0e391af05e601d46a0831719c603dc0c9877a838f18e40a9828b0166029c37082b107060bcc054807500ae087c8a6875f0fae1cc405a8197085a192a0a9c6390152029c158920f01661b841c182f306fe0e1402b8d5d00fe15848b4824f1a8209440de821f051a4652053c63901520bec02f807500ae1b7c94b81c724de496405a872b10361cfc3b487b302a61c2c96c8da51b5e43ec6d191210c2e10f421d80110026113c0a8823b02de094412a8c9101ce029a385c1c724de354c0e3926f1aaa4a5c31c82fb24b2017c37586e70e162d6e952839f25691c2e937807505e60c346ce415381524a5c03a80570c720bec0e3926f24b202d4395881b0ed21cfc5ad81530e1636920a9c2af0152017c03a86df0dc20ce444d815502a6003c07a816f0472094412a8253235e330464b8d250ca6013c05e80a096b749bc6ae870b8922194a0e3d29700ea015c3858643016a1cbc3fd87d500be34440e38b5a9a2318e402f8ca18dbe087c506470ba52e0bec03a849b0e164a746888ca124a234ea650c07500ae02d4395881b0ed21cfc24d863905f6017c36f86e10672226c0aa8153001e05bc11c825104aa094c89c8ca09a2302a494b807505f61c2c94e849b24a23502385c49b0e16344c6aa470b8e164a5c24d8639051e344c8fd8d33244e0fac03a8057016a1cac40d87b309360bec02f864b0c8a02ec67584bf002645b2650cc8723a63442385c63901521b846a08d5d1b4a0a6403f82ab049e092c0ca81bd04a24a1a31cc0a905f6017c05986df1af6328431c8d8910d634dc385848d1a32353c30b8a090446361420580611771346615491b88c7332841af80a905f635ec31c84912619328617d807500ae35bc0ca8c411b120a7405a872f0ff61f546b7819500be35fc2b48d80988302a417d8d7b0922017c36f86e11a263282054c05f0dbe1a4434386e1015211f4241847f18824504973916121f6144c6d18d3d0b7a0c946708ca786720be4580470b8dbe452a054c2fb23c602a443591510cb21c2a382c21f0e091c2e17d91e3015221ac8a8870b00ea051402b8d37194e02d40cb91310a263602653c0b300ae1b84395872d1036202c3d9875b194e353c03f82a9049e0e0c68c81bd05e6086c1004ca78dbe43ec6bb805f00ea185c21e843b14120e9c11184a51ae636142028bb88153363c32c91e3015249bc653807500ae017c6c791bb032a02d4395881b0f661da439f872910321c640a2909881534a5c8f18d8f2376363c32c928300fe478c321807500ae02d439488190e32363c8a08d4b043e02a403183f71bbe142417a8cec815301d402b80b50e56206c3d9873f00be00b40038003000a00bc21b8151250e327c227816f04a202a2941d1e30c864a0c6c7528780ea015c05a872d10161d6c02f821f2292080417992a4a50701d402b80b50e56206c3d987690e7e1ca440c871923c6017c0a28659213345046b39283250e426425284369b1f0bec8f18d6f1b1235fc6c78d809aff144c2818d7e9b1f065403a8057053a363a8f1d1e32577126c8b051e3a3c6) (q (ReplayFast.packedGroup 6 0x93a008c075066e1b84008807f053e092c128814724be06542a2844b0e1d1cee074801b0e73104c034470f80be029c634454581da1234065444b802201fc370829f049e006c07480cb07c201a2053c05f18f2121c62a805b014d071607681c4885b03a417d43378022126c14f864a85f7006c03240a780be31546368c51188a0a6401c845301aa021693b808e8023004404292970c7102160428cfd066e029a042c337181500468c2805f0dd61b7c37386e900220bec31c842d010a31846d18daf01d2185c22580b30af2140c2ca840d00d2010c0228041237e21241428d1d1922095c48240b380be318436f92e50a8a10340348043008246fc424895a810b1a4434383250dc20ce40428d3d19c20be4585408586721a44343832501661b7c370843b01d202143878b691396185c17c8d4a8e1f0ce421d80e9010a1c3c281873919a604e46a1473985f247fc676444b8932112a387c547231e0be46a2408586721b7c3708883110a2c0458384331396185c21a80f71a96070c17a812b0e721cdc3fd880b0e1e1db43a080150472053c016808504a205bc0508c9e8877017c3708c5518964bcc63c442d85f618e4348868700220c94059805f18ae35546ad8d3319aa359c07482f9090e10b417a843b081a03446448731808201a221dc6df09324c22216c6df25c62cba17dc6910d0e0044192805f0dd20a940a9842d0f1a33f46808c4d19e2333c68180e905f2126c065807b05f622aa216c15300221b7c373842d0936367c0a982a50d221a1c19286df0dd210ec07480cb00f611dc3988da325ca36948b58c908e631b7c3708339110a226c4518899231e10c417c8d3c88771a44343832500be1b7c3708c55189631848608ca6885b054c15286910d0e0c9402f86df0dd2315c6aa8d5b1a66335407482f90936032c03d8893111a0bee23b84311111004600889bd0c72144c21680e901661b7c21d8da325ca36bc30b8545081a470417d895b02e632422a2cda90dbe1b9c2c98da50b02302221dc5130c72461419c873123fe34f421d805b254e4b6496e8545081a02d417d80d119251cc62898dbb25b1194e19c86e125920c5c6f14639a5a61e32225c48d0896368c97a8dc088971b9c2c9844b1b5247fc6f1444b8dbe151c5b092d91b5e160430b8c08885b017c36f86e118c231a463c83390c2e2da428990c086fb037c6d243178a8e4b620fbc05f01be31b2008cd5b137a359c2438d3300b6017c62b80e919ea02cc8c281f7002202d4068915d19110bee02090c88023144c39787fb0faa1cac40d873f1ace121c02f8c5701d235842a3923902a2004497441f79ab6359c2438d3300b602cc0fb80b501be336a0fbcd6703ee4662037c04700dd07de39787fb0faa121c963416d808245e2059c0b3052a0a4c69d40b38c723552058c5471b2d017e37080b3085a07dc05882ad07060c5c02f816d240e194c24a82fa82db017c058844b0859017e21680b101661b84156838306120dfc37586e7074605b421680b101661b841568383062e49bc17d805f0ca6127411b416d885a02c405986e1055a0e0c18b926f03ee46842268ccc81631b7c87d842d01661b7c37080b100fa05b40129197016232d42168731046e017e0fb805f06fa478430b920c8e6310b415892170ca732d40fb81370322339a058c65303ee02ac058842d00be02cc02b86e119e233dc10f873100fe45a4154824f04a20dfc1c181bd22dd1cc621692bb1999112e225886a83ef476c39d842d03ee02cc37082ad07060c2402f8cfa83ef035c0fb470ba4ca4a341c7832083ef10b405986df0d221a1c370870b05120dfc1c1873100fa32d40b68321004a0e3c12781f723e91cc6370842d01660a241bf805f19e20a349178cf68e171cec329842d06be017c67b8d0119e21c2c23e848726191c2e10f805f1a0201e421680b300ae1b8405a91f30e5a333467a880b05621d6c8ec83828ca710b402f80b30d221a1c37082a306fe0e0c1c79237064110b602f842d1881113624e86528897125c329442d8dbe43ec398842d24de333436f86e100fa02cc0b680fd196a325c398842d24de333436f86e100fa02cc0b680fd196a017c1be926f0e1510b60c7844b0e62190c5ad86df0dc201f4059816d01fa32d464b87310c86112c5ad8cb50d221a1c192805f06fa3284119844d038e121c219842c889b487c36f86e100fa02cc0b680fd01ae32d46568cb1089a01e402b80b50e5a202c3ad872910321c84128805f06fa087c8a4863b254a455c1028431000a06fc17c808f19a209bc63f4ca19aca34625adc05f1a1a33dc6808cf100f2121c5ad8199014e144c6674b5b843e036402f837d00ae02d4394872d0e5e206440587fb0e321d6c3ea8b5b199e0be431d8d2896b7087c06c805f16b603ec09e8ca296b7017c05985131a0e015c09882f30a1208042b38d05000a149c031470b93961c2c30b8ca0939732dc676475f9aee353c30b8d888e7702cc92747318936194c0c7844b0936272c03e8cb501661b7c370816d01fa113424d864509361b7c059844b139601f465a80d70dc205b407e864b055603c42dd80570b6e32f410f8731236e01dc0e1875f19d61f5c39d8b5b19c2330617c812a96b71a4434383250896017c1be86eb0dce10cc5ad4cbd889632c666b81351961272e2dd805f1a0233c44e585130a06) (ReplayFast.packedGroup 6 0x15ec329437d8dce0a5c36f86910d0e12641be489999120e1c44ac1731285222602f86e118f2315c30b833924f51d06370875f24e22dda033c0670dc20aac03f824f0396092c12880110b76065403a87411a7a35dc690805b04320e1c06e80a922911d0600880670556482c37486eb00fe0aac370824b049e072c14382510b76065403a805f01521d0424e80cb01c6222462d47418b76065403a87411112038c24d80ca9113017c62a80dd23d6016c1c391488e83017c36f86e718b636040718547019612442c991a91af5019e95780668e774a6c64340678022019c053470581c2120405a40a79ab60ce46bb86eb0dce0e7c1c386e116b1019e0538491002216ec0ca807500be1bac36f86e70dc20e7c3828c551a6634dc0758339070e037444a8b55169e10c42198547169602d46a287290af220642bd84b30e9606ec0b881731956321c02480668e0b1b9c3758011073e029c24885bb0dbe0a5c2bc857b0ca61c1419c873b02da1d02441c4b300d11d0602f86df0dc203741c38b55169e10cc39fc2f50a26312a39dc011014e0a5c2dd86e70dd60e7c24886df0af215ec329870f80be05b462d470580be05b462b465380b61bac374828303061c14387873b0672194c37486e1070e294c5aa8c85086201145a590b708f11cee02f86e125363112387c33900b601d402f86df0dc2316c64680eb01a205cc47e8931125a095c2188433239200dc8d84705832a01d436f8d4f191205cc06983870cff06ec49f89390e9e10cc4aa46438e5e02d214bc6e70dd600441cf823902da1bac37486e10506060c14b83390c86194c2a3929b1931194e36f86e10e09190e36f86e1191a36040b9854712590a5e36f8d4f191235840b983870a8e24e211cc05f0dbe1b8462b8c5b21820ce438240a7847234cc19c80111a6e029c37586df0dce1b841cf829701c601041c38b4f0a8e190c6a242398022029c2dd86eb0dbe1b9c1cf829701c6010411c8643893a15e4225c595087714cc033423980b6065403a842d0672070c225872b10361da411c82510875112e2258d7b1b9a0374948444b88fe037c05a443b8082038c03d86e9238602948e0840708e510b637385930dbe353c6b08d5d070e151c2c08b8e852f1b9c3758011073e1b7c34886870dd211dc0c18297093a0df62bc85950a0a0c9439f42978dbe1b9c3708593052e0ce43a08547125a2d9c0d98b4e852f1b9c2c98d4f191235846ae8453070e16045c140a78b76065403a805f18aa31b462b8c5b00b6038423f80b50e5e1fec3cd8339032a017c36f86e70e1e0e1c24e85792562165417c8505189500463708011017e03140c480a719fa3404678807900b60a6495786391a1a497c0a3824b049e121c6778c8104a2006c01c829701a2021214bc05f189a11542298cff216e340a053c0110312031405f805f0d1a1a1c3708075014e318469d805b245a22243218daf24460a5c6aa8da724be093c68e80290e76176c6d690b90b7208746d280d522ad0a5e0538889244636bc32180111a7648b46d1805f18c2062405c8617052e1034398805b00be318403a8c9101a202d4395881b0ed201a411d804504ae347214bc011014e34ec6d188891b5e185c34392230c8648b402d805f18c201d40c480c7017202fc34686e906fa02d4395881b0ed208ec12882970082029439c84730bb60ea420383e8852f36946d186eb0dd2324423b818308a605cc4a540a78022031405f805f0d221a3434386e11112029c6348d3d1b8e0a5c1928ce105f210b46ad824f00521cec2ed8dc5217219546de442d8dc24b0214bc0a700be31a400880c5017e1b840d38297067210b46ad42979b82017c63492dd093e480a053c8890c86004406280bf0dd61a4434686870dc2194c192843b24be051c12781830052029c44c807500be1b7c62a8c4b18f23144622805b05f2121c01c817301a224948e484311241029e3708011018a02fc21d824f0052009400d824b04a2051c92f8687111201d40c480c70cfe1a3437386e90d1e029c23b873b0bb60fa420884070d9a13dc22586eb030647bc14b444b9bae327c6f3845317bd10ee00886910d0e194c19288890c8602e421d844b081a1cc43488687064a10ec37586e10306220c19c88ab0c2e24c448ed257109122ae3708d4b193e33b417c81731239220e6998c8919aa0be40b98926889710ec05c873f00821ce4441833923fa1a3434385db0dd21b846a58ced1bce0be4582844b08e617a42038afc91331cec2ed90b88ca7222400880b9018a02fc37081a70ca621ac20691c11156006c020824f113122ae05c80689133226419c92d90dc2151c6dd8c990c2e05cc4984899991237646b0486b80be1bac8608c7125b2315c0a381831bb23112329c011034e222406280bf0dc22264216865310d52266373859300be1b7c8608c71235231b2444d2af0021220e6ae8d3319aa11fc06f82f48e7f1bac37486e108ee060c44183390896222417c8d410e7e321a444c6e119c61cfc63f48839aba34cc6448cd508a605cc17c891e90d71b9c2c986df1aba4b8c8d48d608e831b8464c8dcd0e7f05cc22989288e1f1b9c2c9805f0dbe1b848608c7118da16045b3444b8dbe1b845838b0108622bfa21dc05f18ae0ce421d40118022017c2258c4c885b10b412740118022017c2258c60866f1b8403f829f05f6))))) (q (q (q (ReplayFast.packedGroup 6 0xa943274011802249bc05992b30c7102ce008926f00be1bac37480b3038e31846d18d6f1aaa4acc6d78617047203ac17a80690086011402091bf04fe3214424890485eb36bc6b7805f18c210942a44239838e004405992b305e9071e37386eb01660e7c008926f0dc2071c6bb8d5b070e0bf20e3c01101661b9c375839f038e08e418b842b0672112c21681c70672112c8bc442d8dd649bc3748283067210b48fe86eb0dd20a0c3708d89190a294a216c1c903e110ae07586e70dd60e7c9378d4f070e103439886eb030622546444317802202cc37386eb073e071c937823908560ce4225831700ca1b7c37380b9017a15e42ca853300d50c5e2168317067236041c3843a88971b7c37486e1008601048df8047109211e44968931086224a211cd2b30021071e937805f18b608e42268888816702cc008805f038e3182059c0b300be31a40e380108167004405981c724de017c63c91ff18ad02ce05980110542485a059c01124de017c2258c611b4635546d480e90a8e15846d78617016515866d481530bc63692225c44b002249bc6ad805f18d21bac374843300ce324c0c182851a4205cc12b8908889700440e3886a886703a48ae424d8e2208fa0e3c6eb00ce03a4150926f0dd20b2c8ae828480cf0114881401180ce33c402d8d0100f2004467e85bb19ee1e3437586e70dc20e7c0c7838701ba071c21986391a1a01fc243844b0aca4524128863b049a06f48ab444b9a1a469c67b443399fa33c43c6844b08661582225c0dd031e112c68185650b79112e24e865d0c8a172c68541c78022019c67e86e70dd60e7c67885bb19ee03740c78d0722860e1c02f8c4d038e15942de86391a1a01fc22586571a1516f602d84910c96191415585b722bd159602f8c4d01d608641108cef219e342a0e3cd0700be3134680878d0dbe1b9c3748d030b2616045c78431170605b423b406780ce00446d180750316071c91185651ade037469d805b051a02d4395881b0ed236bc02f8c6105ea03ac21285bd00d2355400b844a8b7b0a3402f8c610386185c11d825304aa34748bd8c908acb36bc6b785498cae36b2225c0eb0dd61ba43708425219e01a400d8041050e093217acdaf1ade19646d241c79b1634ec02f8c61038e0bd4206849f0dbe430c98085130272337217bc04500d10bd624e86e70dd60e7c95686df0d221a1c37385790b2a14d428283250661071e0c586e70dd60e7c03a8da9090a151c0e39147092235bc06e805b051a02d4396880b0eb6355417a828d00b60afc91442f59aaa017c63080eb1ade0a3402d86eb0dbe1ba43708b4f172208d452d914904fe08848678dac838f062c03a8d6f01ba016c1468da9090a02d439787fb0faa151c96f8da4814f18ec60a406780ce00442dd86eb0d221a1c373839f014e071c69e8d7700b60e1c06e844b1b82069c1928ce105f22c320e3c0a7018a02fc37386eb00220e7c03386e1038e157c0d382f50496194c13782510d221a1c19285bd0a9216ec0ca80750dae15941c380dd246210cc33f86130c1e1c3c61c8cd305ee2c32387c05b2292086458682f919a119fe6a58d2f00b608648a445658d221a1c19285bd0a921b8469b8c3b251e2c3487a90ad161616f40a48927013e2c7217ac6910d0e0c9437386eb073e16ec2b285bd032a01d41c380dd246210cc4e58059016a1cbc3fd879b0cfe185c17a8d328cff06546a58d6705f24ac22b2c6e10ebe49c494541c78dce1bac008839f00ce1cec69b81c71b02016c2b2443b8dbe1b845a78b550a8e0a5e30b8de2814f1b9c3758011073e019c2dd819500ea017c36f829718d234f46bb8dc700b60e1c06e80a700fe112c6e0867f01060104071870f0af210ec2ca88370e9e1fec39791f701691c3e23e874c8cff1bac64981831129112e02f8c69032a01d437586df0dc24a9c05a8b9516b21ca40a4881912861d2c8df81830376038c2c0857f1b7a43546df42978dce1bac008839f00ce0a5c387873b0cfe01fc2dd819500ea017c36f86e7070e03742258d4b18aa479402080e30e6e15e421d8595106e1d3c3fd872f016a01642898cd28e6f352c24791ec889703741c3807f032a01d436f86e700b61cdc24380b50e5220643a5873f0082038c3a68579106e112a3a6c05b00fe1b84064848f04960944137865922920864692473f81ba121c02f873e8e6f016c06e838700fe065403a805f0dbe1b9c63c804101c61dd42bc843b0b2a20dc3a6880b0e6e34e407b8cc0906f15ec0718041037605bc44180a28eeb016c03f86e101921dd4125825104de295410c8d2e8cff157c2dd86eb0dbe060c32980c90af215ec0ca8075070e037444c8c8702e620dc33f4899832a01d402d867f02e6327c24382f523aa31fa33fc6df0cfd1cee37386eb00220e7c033873b02da017c36f90c125991cee37386eb073e060c1c388a90e751d068cf88488e770e1c39d84870aca225464c473b8dbe378c64f854702e624e2387c6e70dd60e7c2dd8d37038e016c2b28d810e1e323406882f50a26335a329c07f0dd61ba4370918b049515962dd819500ea1b7c2a38b95037206d41bec565016a49843ea42978dce1bac008839f00ce0acc3a0829711120df403d80e30932032a1bec01100ce1b9c375839f0e821ba437082830306226439d82970dce1bac008839f0b761b7c1be848f0af2) (ReplayFast.packedGroup 6 0x62c814807502da39a409e850b1e89184e3b3823a8a1703ec06e8da10262069c837861304a2094c7f681430a1641b2309c21f03860a3402d823b239e1dac3b485b71016206c38e872b0e0a41ac85e850920d2184c836450b809e1404285870ba1ba07d22b0c5091dc510e614785611be90bd621c80b105ea394c284814320711b5e03a80f502e2053a17ac43901620bd472681430a1240aa33fc7010df118e63c1856590061dc217ac4390162159417a8e23028614247db4613806a0fcc03145659c7a14240a19012887302c421c8fad2002407403a819506720a640e1823f0ede1f5c3a2816d1d9e15940b981c701ea184c798456580ea03c407d814f02ea3cc221cc0b1051e10e42b28fab00ea03741c3816d1d8e05cc31c864f805a01147e6821904ba46b231cc60f01f6184e92b81308c1f3ca42f1d1e7027e40aa2dec63504fd16ee29b90d68acb0a3c03b81c302da0bd475a825504761da440d8777089a08641108fa31f720114209806a8ac3034c12a8173000515260b981711d2d0bd614782f4800701dc19c823f0ede1f5c39381c70006022a226c28f01ba0e1c16041c780ee065419c81c7029d10e61478ffd1f4e01dc0ca833901ba05b4761825502e608f43b787d70e4e1d1421c43a1a3461da2058c0b10742404481a8fb520520a3403a81c301ba05b476e825502e608ec3b787d70e4e022c016803b087741a4215c40700d50e861d08fad200240747bf829780ea065419c80f700b60a640e182f9052d0e86147816d074210ac7d58f7b032a03dc17c843b1f9a0114225c13923ce40aa21dc05b037e086495c442b851e01dc0e1842b1eca3aa40ca833901a6095411f876f0fae1c9c3a281730873022c001814e8857070c03b828f03320be42158eb504aa0e1c11d876910361e5c1b3442b85f206640e18077051e0ce411f876910361e5c1c392b087430a3c7fe8fa71eee3b0c03b8195067203dc12a823d0ede1f5c3a28173029d02c60588e69073304dc7c741f780ea07da058c0b11c7a0cde09b8f7681630a6405882f91eca3dfc7bd82f580ea065419c81c3047e1da440d87971b6102c60588e23046f04dc7b240b18532016c03a8195046e0ce40e1823f0ed61da4405881b0eb61e5c8a692b101620e141944297847e1c343b542379ef604dc72641f782aa071e0a3823e82a715e426b855a828f49543a140b38532065419c914d06d21d6c4058798816340bc10f8e5c814f0e843788398810b00443488687010a32d438540858dd602c40a38183010a0a5c3c640858022054c89f82a30dc20e0c06380b122d2192c05f8317003601e40c481a50352497c0a38251010a0bd411b86df0166029a042c05f010a312a059c01105461b840a983830352492c0fb40b182a60cdc05881c70022492c15186e10706069436f8b2b05fa01040d4913f00d2282405982f5182207f492e92a90846350217ac68d0d0e1ce42ed41c7866e1e3400882a30dc2054c17a40b1866e1e3400882a30dc2054c1c181a924961bac36f8183038e02c448e895a816300443708383035202c20e3c05f2182071a059c01105461b840598382866f054c008924b05461b841c180c71aa6185c325915085eb0e0c0d4924b0161054e17a80e9066e054a0fbc0b119f5054e17a816d02a607da14bc6df1832432c0a4897283ef1bac0c180e9233e490a0a9c6870d220a5c19085130dd6060c17a80e90dce1ba40fb8d070c7232040a984771a06164c2c084530e8225220fbc01105ea0a8c21586eb030603a436f81f70a8e1d0441f41f78186192c0fb442d8f3e1eda215c01105ea1a1c348829706420694215829705ea03a437581830dbe1ba43708d53233e212449682351202019c142442b854603a4065847d00f2151c2188d451ac2326402d829301a24724016806485eb0bf414bc0110dc20a8c1c7921d06fd071e02f878d0dd61b7c0c18c4502e6256a042c05f189a43046288c4501ee00e40b980d10116054439088190e7900460088085038e0bf211cc07301a6097401c808a810b004402f8297010a08e493786e70dd60e7c00881c7196a017c62d8c4b070e484402f8c5718b61bac374921b188a0a0c12a8a60852f071c6304239802232d43488687064a1b9c3758085073e0ca20e3c29704721bac03291790172071a14bc0fd24ae4492042c011010a0bd205ac28501ca0b32042c0850022051405a815724d6006c012912501720194042926f00be31a462b92b30c2e31e205ac0b501d2004411c806483ef0a5c6b04169804e0f6a05ac085054249bc008805f18d2315c9598c7902d203b41668487052a017c65a8c4b00b2063c03c842b016a04cc0688c49243631120b4c05f24de315c30b8487052a32d46258059031e01e41508c6d03ee02d4395881b0ed21ecc215816904a208ec00981c1087231442298969188910ae39787fb0f360a540c782f3070a0d9a18bc6e10ea10bf602f8c5e810b004404282f580be0bd46304085802232d43488687064a021417ad1030473010c03e86eb0dbe1b8492941c7830e460a059c0c724f102160a28157196a01f402f86df18aa31a4625805b053201e40c782f9016631e4243861718ae487c92f814704a2314462280d1007202142188b2e816701e402d805f0dc20a940a98c6d03ee11fc05a872d10161d6c0598207037a070c1278c568167)) (q (ReplayFast.packedGroup 6 0x1d163dd874504f609e4879870b8e161be2413c0b907052096179806310471d5c3a9475b8eb61daa40fc81f0df1127615880cb08fa127491e81971ce920861798328903f09ec40dc46f01490a060d2917284fb0a0437b827c903318a43b4481385620dfa405d0e10b650bd66708cdf05ea3e52404c2b101950cde0588337200e0374145816d1d8609540b986d71f820114035880b1e4649fc7bb81391011202e09f88098822404a19bce3d200e04f4791927f066d20161d483d88f77012408f802503e91c2e1c8837a800b09541458077100a001430946d780720704327c08b23a208ea307c4a100c50eb69158062860f0ebc1d68698847b1e243be40b1802202c4179823d060e40d47d6901d09e30a5419c8195038608fc3b692a306d110e612881ee86cf05d41914307860e08f400880b106ce40a421c902288971dbc3dd858488733b1c1c38fab02e6112c7e680d31ab20a3421c8e4d043e00bc09b813d100a3dec794814304a20c4407d804f20560494278870a88733b1c1c38fab02e6112c7e680d300ea3564146864f08723dec18886d70c1d112e146821908951b5e07d811f024a133c0c190dd06ba442a225c0d300720974402443982e60a3403a80d3070e193c2254367847a0a34183801101620bcc0e186d70eda4a8c21c83671f6910e611e801101620bcc0e1828d060e1b5c3b591f10402088410f821925121c9c3b692a3101210e473448099016034c12a88091fda41c40b98045011601ac01d841f20d1202e4048edc8daf08ec36b82551d691ece3d9876e8f2f1d74876812a8eb747c43a946d7847e08ec19c82551db90c1e11e801101620bcc0b68307206a3eb480e8d751ca60a5419c81c3047e1dac3b691f1234a4a8c100875b0436088c81783851faa40ec02586d71e6204dc7bf80fb023e0ccc0be86c70df209ec0f7430782da08f400880b10f2e3eac8148e4d032a04f479482f3026e3dec0249029043e3564146807b0022050c8159023101608040df83071f99202e1c392a10eb91e5e11e828d02da004405882f303861e5c734821f026e04f43a98f8f1e8a1d648e6823b04a63fb40248da100f600440a1906d208e0c1e07d8311060e0494278869921ba0ed4015479783860a34179880b043e388c1c383390eb608fc8e6879690170a3417987530eba4a8c1b3c387031e0d9a1b1c6b906390c8e07a81c686370c6c3458322847b004405882f31f4e40447fe900106720a541b18ec304aa08f43b692a310130e1c3ad43639f4e40440ca8ffd052a0ce4800801101620bcc03d816d1c7a04dc7bb838706c604f43cb8f23239a012407d823f047a06f40e08251005644bc7e0400980f20022309c28b0c25000e14a8002900b01cc8d6480380b6455a265c05b1a510f1626583c48ff7436c28a47f7876243aa0e3c295038d02ce02d80b28fe301dc93647ef81b6475a21ec079087915a624485688fdb1a8c86b47eb8d4643c23f2c04f21f11f8e37091068fbb01cc90a47db8526473a3ebc05f2181018e02b80628c3b1b6430e461b8db2186a30cc6d90c31153e36d854e8a971b6c2a545b18d3a16c22d9c69d0b65053e03a814e8403016c100408f80e6023a11dc0770475054603a815082ab01d40aa408b80e6022a103c05b040d080e02d8202840b016c102412b80b204aa21bc079086d0236039808c812301cc04847d5894e424a177c6a105dd0bb635082ec85e31a8417844eb8d3e13aa277c69f09dd13b634f84ec89d31a7c27442eb8d420baa11fc077047d1afe34d86be86771b7419d45518db615422a6c6db0a990cfe36e833e867b1b7419e46c38d361b0a273c69f09cd08f603b823c8b6b1a742da45ad8d3a16b22d7c69d0b5d16ee35185ba8fa7204c3f647c990261f8a3b4c8210ed11e9e40c92928f4b1e9c3d247958f4e1e523c3c7a70f0d1dce3d387728ecb1e9c3b247bb8fba1f6a3dcc7dd0fa51ede3ee87c88f671f743dd47b18fba1ec23a4c7dd0e911ebe40187f68f3f200c3f7479b90061ee23ccc8030f5d1e3640187e48e0f20ac383477790561fc23bac82b0fd51dc63fd87d4802b206c00a475590361d52372c8290dc91dbe41386e48ed3207c3724767904a1b923afc8230dc919ee404867a8e0f201433d40158e0e00523adc339032a0a541b1475380b61d4a36bc18b0dad1d4635092248e9f1ac488c44c580fe1312123c07f048d1b5635186d48e9b1a8c8684745809e43fa223c081088d029603d80a488930204224424f80fe093a124c07f0491092e03f824a86971b841a546cd8d461b3227cc6a509f1155e36f85568ab31b7c2ac455b8dbe156a2aac6df0aa9028e03d80a2814301ec05044fd8d4a13f227bc6a509ed13ee35284fa8d9f1a8c36746d38d461b4a368c6a30da10d463708350869b1b841a643498dc20d223a1c07d213d059e03e816682cb01f40b2416b80fa05aa2aec6df0ab902162148084862f01fc18b474180be211239fc0eb219d1cf602f8c788e77017c638473780be31ba398c05f18d91cbe02f8c688e5b017c632472b80be316a394c05f18ad1c7602f8c548e23017c628470f80be312a386c05f18911c1602f8c448a17017c626443b80be31d217ac46f0df102c605882f5202240d47da9029051a01d40e180dd0a163b7412a817304761dbc3eb8727011600b4017803b087639a2285d0351f6a) (q (ReplayFast.packedGroup 6 0x19c0748077086601942a48017005a03d40e382a3071e193c163818b04a208ec8e6928924e61c9c424808b02663aa21b3ced702fa3f8a0e3cedd02fa3fb207ac1c706ce03d40be8e96924b249471e8143026e404c2848f7692630ed41d9c3b30d31249600292331249093603b829506720932492c00500ce3f040e080e91f4e3c8c07a813302e2401c7bb81c70c9e4042490c7570405247e151891d871e2252482c48d07d10346711843301a23ad2480c4cf09ed206e13b881a91fb034406f8ee09157034476b48a9915203d40e380d11db922a60688e96864739a41918e08913305c4704489581da0b32441c40507d12116944823b04a20b22414c4810f4d207e0d280ca9013009408f47bb872a1be21b3cebd06ce3c4a3b5c27303dd1d4e0d381308daf386c72e927f06f2382419a80f5028d193e8ad801900c90de60d282a3071e0c2c1bc4641a56e08ea19bc37f07020d5c19b46138196069c73a84890c9639e22f1c40d00d110e62a1815488570e0419bc2df21e50c661c782a305990c561b780ca838b0a8c0d481c4816306a405840918a5e133c88d4005800a40bc00280912045038618c83150d3102c615890d2812300147d7833703860a340488255000a05cc3dd8037005a00ec72e842b20a102460028ed7000a05b472e8143026e416c2848f84800b02c4070800520023eb480e8ecf0526070c0b980d102fa3f5421c80911ca510e6767900105263eb40b980d102fa3f5402285e324fe3dfc03581390871178e767900105263eb40b980d102fa3f540228f31027e01ac21cc411207105f612b86d6812310e401bc02f019e193a002c0e101620cdc14680051f563ad40e180371e0249fc7b28091026e388a048c28d1f563ad40e180371e02095411d876b23e201dc06e804301221d4c3094091844201ac2098fb8806f03740bb80370c810016002809102f9158616a833a81230a340e18091005e1eea048c13d1d2e49fc09b8ea8800b001472680911ef649fc8ad8f290032178a048c13302723ca48f4902a800b15840168091103e20240b9803700760014110806b105249fc7cd841f1f2120a67a9841f1e9120264148ea9027e49fc74b40918ac200b40e1818b00ea0374146805b026604e44228df51c1239cc12a8173007608ec73591cd251213d49398727024a024400f8027089e0f5420a80ef101239c2422c139005a0374146882904aa05cc36b803b000a088403588451106440420f90749107420c20e9076908b3fcc2138ff0800b037412a81c3051a08ec3b591f1000a1d4e3a98821870a20822b0c1c3051a1eec6fa88451d5249fc74b813f0ac1211614681c30f7604cc74b8043027220a68f38ee2904b107c035481f9bea386c01b927f1c111eee06e81730c830954327449d89ea0f6219bcfa7066e3ff2070c0b102da038424e8e528c1f0bac3bf87a10711127609e81371e6249fc7bf42f5891a12f211bc6cb0c1903860b680b101c239340bec13d1e5249fc09b8f7a81c305b439780b10c82038407382370432087c1108e2f18ce39dc025884524fe386c09c87e51ce605f436583330722207a13dc27b04f21be211bc16d016208dc07080e701ba127c32080b1093a1c2c024927f028604dc7cb87bb1f361084365860f04a20284052817d05ea1f6e1c883328c1f183c3ed47bba4fe0124073849f1052094405080a502fa11b417a8f910f7600d41fa88249053070c145823b0fb61dac2db85e9236a018c85e80351f21183e2db860a81c319040e1816d0162038405d80b90c1e086410f8e2f1c4620a470487e5012607ba41bc3910df120a60c5828b02e203d40a383350266484c70d475ba3be20723a2c02907ad038632081c300b60a2c03b816d00f602c4307821f1c4639c40c580e1101220da307c16d0162183c11bce23027a3c0493f82368c1f1904058849d031603740e1805b00ee1d14385927f028604dc7cb8f950d96183c7b78333070a10e4309460f851601dc129803304761dac8e691b50c1e49ca3a2c70b24fe1d1409b8f9a8e8b49fc09b865d1f291c2e09e8143026e3d3c2848ef28c830cdc7d3449d866e02c424e8641017602e407180e71ce249fc70d80f7009203740c581c300b60a2c03b8745247a458c10082f30e151d1693f8e1b090239d409c85031ce51c2e1c18381066a0d4c879814705ce05bc08f464181620cdc24e927f1ada386c633872f009203740c581c300b60a2c03b81391ce6220c7388641247a458c9448201047608fc1798251066a0284052817d0e1519064418e7124fe386c07b8c670e5e012414588951c5e1d140be864104a2029423786f910521eea320c47d0c811d1602481c301421d1412882f30eb608ea44ac47d04a619063ed85b70c8239e4444c2b10c99220e03d81c300b60a2c03b8809247a4a2411d825104a607bc717470b88de1c2a404c47d0902120c73a88091cf121ae2898e1a909311f47a6848109063d447aa88098352202224ec49d01c621167048133027e386c2848e72893b070c145849d047608fc1288253066a05b47048e2f0266012c70d80a1061606041ad837a893b01ec06e818b00b60a2c03b91cd251249cc0b68e09026604fc70d8e73034a141424e8e75091239e241bd23d25120ae411d482b866a0dfa414c2f30f2e1d4a3ddc3910d920cb20a7c4f507b9051e0a78147047d) (ReplayFast.packedGroup 6 0x4dc0d88e0d0a6a22f2180c01f002e047c0608021041e02dc0328c87017e01fc03e8879106a20c416c82ed0efa1e143c487b7060237fc6fc82f90706381a180c2d9026e050c66d83010cd613a243cc01f002e047c64388c710f20b4c17687850f6e337c040807b00fa3374055889b0992338e09c84e899bf06c444e48c7803e005c08f80b700ca321c03d807d191a231c66e8cdf029204dc6fd4ce18292337e0d888c299bb3b9c0b98e84918f0304010820f016e005c0328535190e030405f807f00fa0e0c4638cdb1de1231e03e8cdf05f233744634cdf9c0e04ec7a34cdd82923bea66dceeb06723b9a66bc4310c3933562748cd385da33463c387ca999f01ec03e8182999b13442ad4cc1859a09f22e1c5c30d3132f63b387170cbd1d6e36e807f00fa0cfc679875a996f07cc142480190021d9a658c767195b1e342d64cab80f601fc03e8eb102ee3bf2653c017004207ca331c7670e2e198a651c6dd0ed13286040886d015621ba64fc6210c5a21c264cc6290c422332638c78718e1325e03d807d1d6605dc77f48918c622242649c4c308ed324616a90de991b020403e84d70ab508f635582d905da08f41804c898dee060a643c01f017e04c2642c6b10da132060bb81711d6d21ae435875e98ff26f42734c798db61da263ac7e10ed219bc2d74c71902e1afa637c2a703a20842636c2a1226931a64fc89e7077e276a0ebc1d703b21a62633c69903b243ca441c3a91105319638592fa8acf15f42b34c61853e0b2a62fc6291619316e1e090e298af13242a64c558bda16d4628d0a50d7d0ed626c8511076a1a62626c59b0b65312e60a80cb00fa43ca624d2672139311615d90b498831c5c40a4c3b8df61ac429a83290da130e6027812481171c940454c1580fe0aa40654c11855a083a605c2a307012f7e02981f29723168435b869887430a2c16083a1240108ee14581c104a608ea57ec49315f92e3e1a2824696d309dc167c0e501490b2616780bb05912d9e1b582df06912d8604f818696b72d6c4d185f115d92d6e2fd85ed13392d3e151838296570e8c0e2c1c50b292c362cc85ae96171bf437c412981fa0592091c1290032048a583c4d122352c161548380960315b42244aff89a213da57ec3b107d1296e30386cc87bb0bbc33b85b287a70f4c00e83dc94ab1d9c38b866494a7039c05249cb85a61e1c17549bd8f6e1dba4b4c6fb12b715ac2c8495589a213e249fc6770b5924e63e187e10b5a19d42734925899e14b427c491d89a213ea47ec6b9063d22ae3b387af0c3922a626784f88f231e443d49234913305842ab48878f9e21ae3e284e890930aa41bf4845902213a433586c09057047427d47f589a21552393c1610e17135c2ab46d786aa1be2327c52d0b2119063d787668c271b9433386c08bab499c35e45d185aa0cfa2c3c8110fe9152693386c08867166c30e4367899215421b2c2a9068a488218cd11506b6032c03d8182858f1bdc2394297809a028a0e3cd5725f60eac23d41ab806a036411583f500c505f62ba84d70aa9052e0cf810302c9042e31a847881af0a8c16540d5833e04c2055c4d70ad6155201dc0d500761164047400582ca460408585548007001400180ab1c9a050c09b902b0a123dea068c2cb019212fa055c0e924663ca4036813f082240aa001c00301ae000c00280d10006249400281ab02fa02ac72e8003019a467a055c0ab0526070c91981b5038e386c93f814b1cd1071e9198297123e39a20bec293038605f416383190846071a18cc0cd00d2010445542c7819a10cc2a48319115106ae001800511fa10cc06f8e70811b108c0364003800602340a181371f6e14247b240f581720b2a046c003124a001438580f5011a17441518137123a3e12046c005124a000c07a870b058e02340d5814306ce0d921ccc0ed05950d9e07a870b011a03140c5833903860a4c11f876d254603b444343238066018a046c367031603b414981c300b60e6419c824d047e11f49448727028604dc7cb8f9909123e741528545081201ec25f8ea9089e00bc0b9808c858f0014492800301ea0c8c0d382c68647144c02f8143026e3e5c2c3848f02a503d6191870b0baa03d42e8d27f0a12174207ac2a30526070c02d8077031604dc7c280f5247a0e3c42245d586461c2c163927f0a0a17460a1905a86471c2c14981c300b601dc0c58323018a02e42e881a70baa41ac8378481247a4a2432045d58386016c12681430a1241f424090808ba31c2c19182c7035513c62e885d50d310c8e191836781f604c417984f102860d96284906c8647062c0e1805b07320934163813701e90b1e0a181370a063e5a0a5c339047e1db49518364828f169434c40f59f2a12047cc4003924a0a4c0e1800501ea388c0be8e5d1c46051c0768003063239a2001c14701da0a4c0c581c300b60ce41268297047e386c3b680fb2546052c1638df502e64adc00142c7852603ec0a5847d01da01ec309414b818a052c09841479cba39c41638e6905460a4c0c581c3071e49fc70d80f7063202e40728df502e620ac0a342c78316070c02d824d090239d414b886a82fb062c704889902661b5c19140f5800a05f407a41c79e7a04fc82d417d81d247e207ac005124a48cc14980f500ce3c047d184331d6a05dc0be40f580ce0a4c0e1805b01ea05b42a4836681eb)))) (q (q (ReplayFast.packedGroup 6 0x33666689234993f3f0c1118e30992f087c10d8fd296cf086c73e493f884e01b2490c0650036083a467c28d1005231e349869703b5230e08480ff030123061aa834a917b13dc09248bb808e454a45cd0e707d122de24d83e8916b0d5c37c48b18a8e0552457c19d053a0da2456c4d9076e1a62452c01b023d22860bd812882fb11040be489f8a6642842c6489d86ba060c0c380fd2245225e3b387af0c31224e3d787d09123051419e488f86a62d9a446c88d0226045c4a9488d922a0454569488b901e1f842d648858dc20d4c37c487d8d521af243cc4cf0d721a62423c62f108d21a637f90ee8f97010c03544eb8d66296a1eec3c107ba13ac33a86790b66232c17643dd8f8e1f2c3c6878707b9219e33b82ee90c70f0442ec59b0b59213e335866d19a9211e1df85f30b59210e2f688430f1a16bc33486770d7e1e8c17748438f062054177866d0d7d20fe377839e907b18a40f182ef0f061e143c687b70b5e19d427444e38cea138c2d9483b8ffa199222ec7670f3611723eac7a90f9224fc17647b38f661f52419c63b0b3e1862417c35d0c6a027c1414169803205a2416c6a119ed152e3e487fe897b1bf42dd445390ba17c4467444b8d5e10d637e86ce87ab1d7c16dc7a905d501c63b4867109d1000e0018071114a0c0444286ab190e0b6c1af8d050d561a6c43188c700fe01f4407880d0f121da436d86730db2354466c8cf905fe0a4c0e1819301ee07da16dc003060222144318c87018202dc01082db109d0b76490806285b70ae410782cb1efa3ffc17c902c80e3000c44283010dfa0b7403886b10d9e0b6c450889f10c6030405b80170042213c16581f1057207840fe8fbc85b7227443180c3018202dc00b80210c02213c44b82cb0986227c0f882b903c212a47eb40718dfa0c0404340038602000c37f808700e22372001c0710006237212cc25d1d89000e18080c3016e01ec01180170dfa000c22586b1190a323420c86cf0a2e0b6c25e83d504b222f445888c3117213241de84e71daa1f043e6854b08a6414a12cc3010dfa106400184350896008c00b8c850d621b3c16d83d5018602dc25e8517191a0d6c35186dd19e620cc417825910ce22ec41688b6905f22bc417882d899220b2419c8ad116a20bc25185850fb236443b4483183c216d2417c61f0df120b634f807b00fa1dbc3db817f021e13a2225c6fd0e9d10d618086fd0e9e000c37e86dd060210d44208c850832145c41e869f105e21a422584a9107510d6180801f002e32340908ce1192d000e6468301190e10d44168003118606c441f40038dfa0b74040807d00fe000c00f80170a8e1d3c0908c9719fa20ba416c6fd0e9e348411a801f002e04846558846886b0d6c21a475b8b321a7485444358dfa0c0406080bf016e0e0c165839a883314dc64242dd8182008410742db810201ec16d8421083611d216dc0c3016e020403d8023002e0f64261847484b70ba434c425989460ef48294089937a336a043c535190901c61808c870102106412c8ceb04b620cc447883110f2222c448869b0dba0524264881d0f9a1ddc1b3854d090a0524448882d00f601c403f807d112608d421a8eb11ec21d6c0438089033619dc16e82db0c36005431f9272906321ec446814900fe01f47d482351125096e6438301083233ac460883104b618b443d887d0d361b74372878719fe48d212dc69b018201ec03f802100fa052416c86dd1f523acc7b1825b0dca1e5419e82f9041e3e92418c83110d21a6c36e86e50f0e347442148c191821b74355869b193e1da440785230d813496259859490ef1edc273467b824a061212fc7b70cf5096620c81b110ee097c12c4d1d83ca1d42434c6311085097e2bd869b0dba21a406180b7010201ec30f8633117611e468e847684b333ac18088770d561a6c36e807b00fe20f428d88310d82203c3bf87690ea2097c12c8ec490ef20cc1ad887690d31da440790b28833218420c886890db3bfc0b98e9088330c04643887b10da020403d807d19d620bc0a48eb31f5e3d8c2678d210a5a13dc7d9852b02762194710911b0832219c2298fb09a4320bc0d8886e9943203c3bf923490d3217c16c869b10d2148c08b82ed0f0a1e1c3db881709d242cc2648ca09a3b0f342614d1985da34463c388170d8132de03d801700fe008465b4d0d80f601fc653827c9a1714e427b4d078b5e232e3c68782916717b42f385f911960f8c4594d0599da213a681c2d302260bb2680c2d305d9231e318889e90ef1b7434d889110ee231c6484cff906a21ec089887c99fb20c41288017004201f40fa884303ca3be40998f5e99f705cc7444cf78f021d42180c301065d33c634d8cf099eb166c2d74cab995605cc655807b00fe05c47464cf3818202fc0408383002133c69338cec99df14b42ca4ced8bf61afa422c76f0ebe1edc42248bb8c6222ea180c30119d70d6c6674ce78db61b92671c4310c31337e2f885ae99bb045c1768cd119b71474666c4c909d1231e03d807d021e0612180c301003e005c08f889b8a6222a243dc08100fa3332180c01f002e047c643807b00fa20d41808885106621dc44582d505da1e143db8cdd19c6020403e84c70992156c44648798156223241ac835022a044c43d48359062045c41e43018602007c00b811f190e20f405b801700ca01ec03e8cdd0272) (ReplayFast.packedGroup 6 0x3f8c626507783c2266a83ac3b9021e13ea683cd0705e141c616f906f86ea0d22836c053009e13ea835c6a1139541a635186e105be1acc34c505d86a6032c124836f06911c5638a86be98a3188c628885c8c1f0adc307505b83ca2932828c85d10ef21dc3f3497d83ca078c4be5047a1c22172273c5190782139a45ac6e1116940ee0f183dca073189c3b75035899231fa817c3c3127140ae0f090a6a053045c798502383ca3e52215c16708560d3280ec1df13f1404e119843299a7334c2774fad9f5a1f9a808c2df111e0dac3598327098a0c72803c1e3131d40061bb8c149ffb1acc193831c9fe70b4c35687069fdb078c4c04fe583c2265a7f1c8cb05e13f5e2fa8a009fab0b7c7e6c6b7064131fe34f8c7e8cf7025433d4fc38a6a16327e0cd2f0b653e9e3548fa69f7307947dbc2d305d53ed62728c4c9b0336043724be186a62c2a543c1e505e1272e4e586e494d70d4c16f836b069518ce31986310c5e29aa319ca870c662f827d9c1191e613ec646582ee9e63213c7984faf81ce028a7d6c7b709dd3eae36c8acd153a189462447a38f461af27d4c48b08913e9e2f086be9f4b1e143c387b70dca19c4276488b8c5e222a7d1ce5309d93e763508548937b26f42774f9b8dc20b7c5c84f998762124c224442b82ce10aa7cbc2df06ee0d227cac6d90b36188c7c8d0e10b5d225e36c859b0c46225a7c7c6b50d311b5e37086d69f0b122c2614f838102426c27b84f907563dfe08d802a9efb4bec245847a9ef706c449d482b87a220aa7bbc35916153dbe34d869d15d93d9614f824e9ec70aa40d0837e8ba305142e84f618a363c663148f189ebf009c00e812490fb21f45794f5b85a60bba25ac4b501953d5608b82ec9ea71a8c37d86f89ea3136401544338c4610ca7a4c15903053d1636e8c918d4232427a1c4ed10671edc3f345878d52161c4194f3d833e040c0b34f318d8239a6407877f0f8639a2794c67909d13c8e28b8cd49a97352c3614f198bda3912789c80f0d8535763b4875f101e1ea46ae86be9e0322b497d4eff8b32177c3148cb09dfb44242764ef3937a13b2778cf430cb23cfa777c7a905e13bae6aa880e9dcf00ac1738ee389b61a62770c4c906ce44242734edd9272203a086c12d09b6043276bcf2d1e3a08647864ed5803a07ca767c5ed214d3b1e16282869d8b357c1cf4b0b8d462c2a761c5d1221a1d4275ec63b17fd39d63108e749d73014c23d4eb78f520bb275ac69b0d3e2b62455c6d911553ac615f8a549d53203c35e4e798f0e48d273bc69d1c99218e2f788629ceb12a452a4e71a46a2d5a726c6d90c463932735cf570b023d6a734c4e91ca719e41764e4d8b3622aa615c6291855391693386c29a671aac54e4aa58dba1b645524c658bbe34ca126c195049922c624b8c649117178444548438c52210a2b3c4810acd1fe631487f8811f00e40474879832e22c2431c62310c51fc63528878852b0a543f84569890e10f2182c19d0ad1074e0e98304886f11fc21b4c4d8c463132419c6211065317e2ef8c5e81ab040c06a481b81ce206a39cc0e90e711f7606787dc9c7b01d436f8079236538c636f86e102d6009c8c080c725f606840084da18b8e3682043c6fb010d33ce3708cf29c5f355c22484d1075613ea711c1610ab1388629789009c131bbc7044e1b894e1612708c345073d09960f282649c1314e42c64cdf82c236a2320c6a10c811fe60f18cde84c71fe43b982629beb17940f08631161937ae15082149bc71f843b04ddf81f6006401388a907b10c1618282129bb307241094dd78c5216b22c3c5870d8137363328c410d85371e129844c9b8b125c15586489b8306a42bc4dbfa0ba419c30b90269b7b1884315862917c136b62f78dac97cf18a462f85af0b362f9a6ddc5ef0bd217e46134bc9979218ec5e64bc7978e179c2fd89e0978f278c2f58bc69b63387c0998e0e9b5f36b45e185fb13bd36b62fe85f9143927661e183c113b101060208425225536a626885569b4f068c0944da58d320c1c6d1c5a3005510de1d38451086d22de2e588b6898b074426243c7807e0fbc2d483c69207040c8ad46478c8e368c47d81e31205368e0ef81e11229191e46f88f103ca2382322c6450192191a6d0c6890d021a3434991170542084249fc0e9127d367e31785ac91171aa42cc888b0d7d367626484e6919f06fc4674d9b821e24922c5c58b0df1365e0bb81711d71364626784fa9b1f0a341498e48811f09740474d89902a1b0a3ddc3970f7508060df82009b0b0d5c0b34d818f0e0bc26bfc6bf0f460bb26bdc6ff0b2135de0e188029aeb18c40f282f11ae7232c2da4d6f8526472a467c219119d35b670881391c65359e96b8728810b02143974d6582c20b7c1a54d119a2248d26b0c21b1fc9357633682ec9ab7166c31185ae99fb33f47224d598b3216b26aac77f05e1354e09b8f829aa30d0c1744d4f8c6a027c23d4d4b901e35163bf82ea994332843614d439a8637a40b98dfa9a8705dc0b88dea9a83079431885b4906318c44184d3d8d660c9c21a4d3b8d621b3a69cc11709dd183e169860e9a6f086410d8e549a67317c697c8cb05d534a67b881371c65348637e8c849a3b398409c8e169a0b04cc70b4cff826e04f477747978f2e081a67ec2191cad2d861ae8b6099f30d4c1cf4cf79e163c64670c22b1bf9)) (q (ReplayFast.packedGroup 6 0x58487987e3218213141ab816121e60764014834b06de1c9c26b85750ab645e488a8448896b12d416d91f705a21a742c291e115f112d67da82db23ee12d434e858515f2022460d4fb995f23ee45a351f982c20d5c17391c8896b058425a51f78c62188c5474fb585b63012543c69d0c6207945438fb52329451e2f691f721212a5e318869d152e41de0f29194952f457c54b506b8ff226326c4c78d1b114046318869d0ed220747ca87fd0eee198412991fc95cb2b943614c139bea304a7aacc4d188b13941784b998c62188c5394ae5a14a33d2464ccd109d90f568dc877c85b70f5416d8c1e87ab0b6c34e8f55150218c457281e51732404459a82d31192311460483d4988b1b840b087270aea15dc7cc815291930b6c7aa8ae51732404459a8a8103ca18c44648c0905a61a741ea48c99732404416d8f5515ca2a040b0911506ae2cd416981e50c622324393817d0aee032c175836d0f060d342b2823304c20ae45094b99a3f20b6c7aa8b9915022b941ab8c0903ca18c434e876720d6159459a8c4521213d5616d9077146e166c31186d90d3a3d5283bc2db228e079483b51478d3a3e542f88a169eab1d9c3c687f91309336e1ab8025228d2ea604d818688d31f2462f42db85b630b416d8ba920221bf435186d9241e11a457786a10ebe1f146078b3f05a6336c86f8bfd021e226a234c6a317521bf490786d905b61ac41ab816109ae319c442855b05a23e642348185021e437c57749cb85a63d5216dd21122061a745d4901124260b6c86a8a9113962d1216dc6fd0c46481c311869d0ebe1ea43e29215242e0b4c16d921983ca401a90bccdb1651485653e8bf303ca46ba909c69d0dfa2bdc5208ae10c46481c56d89a50a3a078481a8f95078217742dd8ac2a4232ea437e86a306ae058426b88850ab63e642348182a41f187c45a50b783c642da41ec5f110791ec62fb80610f6220c2906c8cb0ff1482e30085baa00f401c52052078d621a7429890d10d9a0ee42ee904697532ea40dc8ba0a10714c486890831151480e28e81171e531d7c86f87c51e51311611982df06920d7c6224089822e02228f2c5370da5198e21482bb0d3a1b943b98267010642443b3878d189a185c1dc91e50cc52ea60dc869d14c22ea455b90230be2275a900c62121a947fe1dc85b2a3fb166c30d51f7a3ee33d28fdc63b15e547e6351835702c247e4358872709ae15d42ad8c6708920b9c00e83ab0302434409251f982c21a8c1ab86b1191a135c2ad844318ce450c04d818298cf1b8463390c0a08f1b6482351f78ee61fa28fac82b0796450a8f9c8cb19e929e636d86d914f147be16991ed83ca479e6978cf48a97152c3324c0d8db61b6460649db8bde17c44ed51e5893e11d28c2c59f0d5a18ec2dfc1fd0b7d12d61ab9185218112b625684b4a3c713b4419885ca3c307941ea4fc194f207947e0445b8862116a8ecc3c12069475e5dc8a7923ab045c0f283dca3a7045c8d3501392721eb41ff47b18fce1ec41ff4ee188620f0c6ce8ee10f8e05143d7901321e5474634e9022a39f20cc2da51cb8a2a12642bc51c98302060c8e2c0490249470e1698cdca0731b6481c51c18a422afa893c429224d46fe24a8d56a3770ae46e646638576198a8dcc7cd0a9946de00d91b5804a04925d6c4a9175946ce0268184a20344042744b05a1e62c141a55185803600948c251b1822e437a8d7c11705e140de1c090368b0b1b6461a40718b0a1f643e18070a35b125422451a98db21da23cfc8150f3e16fa66dc11719b5469e16990dea347072c89c51998a4640a28cbd0f9166d2a5e6248a96a1571b6487c4c57a156315a604c6db0db23022881c6d922054656309878705d619cc3368548a31f19cc175518b97ea14945db51878a522fd217fc2d30d560bfa8c2c12522b1442605f9108a3070aec52a4c9380f6020405b80c3192545f603e9150a11b42142c0908ca2f7450c1a4517983b60914065516f80fa0084860516da25a11da8b5c6ab0d522d0a43fc87f2295458e25384a91571457e36d86d915b94576253865e9f571a6c7d5515986ae06028abc349073e0a7c8ac51538d3639128a8c34b069a01fc8a1514d80fa01fc1a6514b86ae450c015914782ba43028a1c2e505ce00aa86fc6a121bd450636d86d9182d184e40b86129efb3df423c5139853e092289ac81d0f9a428a898d0ef1a3144ae1d58448a243043c75b51198c4218b453c50f78c4243da319c6210c65443628b84fca217077c17550d1899e4342884c0c5035240da883c1e31315440e36d8c18a203043c0c050ff83be3eda87cc6ab1f3940d636d9034a1ef18b454750f58dc200ac1728da4a1e30eac86250ef8d562d12876c4fb09ee043c28b8eb79d6e199c3398d189a8b429c40786771a8931560f285ed0c5a31546a090eb8cda34ba775ceeb0d85272e0f289caa1b7043c45450d783c60bc286aca910c6230b2859c6e1216542a60f290a8a1a707940f18984a1a314c427b50cf83ca41aa865c6b70b461a62861c1e503c62632860d0f306960aa41244eb78d363ada4e3c5f3138d42de0f289828bab1a6c2ea50b58a2e2402859c2df0fe142b616990a98ebe1ea43e482ef20ea16ca84fc1e11349427626884f712aa0eac84cc05107ad424e0878d009d6f3e743af866d1d6d420e1dc810f20f942060ef8a0ea0fb) (q (ReplayFast.packedGroup 6 0x13a45e5810f0a6612cc8ac84c9157b05142a6855f0b1d2a6651f87670f1a41aa131cc05150e13241314a878cf6306a532c58f0b2a15c437786ed1e0211da51accdb06ae45bc04486e11ea61bec29a8a35141616442ca81590ae212dc2378187024a006c82e836d14c73b141a44a3581121bec35885350d9a1774370835724023d4c33d910314ca28d4531849f096611bc0c3810f150e299c51e903b13152a1e34e9183150d298e04486fb0a6a165251ac08903de1b841ab82c90df61ac429a86cd0bba48047a98a99096611bc23585910306061c2af8145021e2af43e0ca3509921f0251aca3514c642dc1ee4abd94de2af41e08bbc957b3b7c7f74a6f899229ba54cc59501112a1e4e98b7f0f630f043d84a81987602223e0d05109d20f043e091b914c529be82884e907821f1c3e0878d0f9a33d42a681e515792996044853514922e2453982bb059207bc4fe81e11fb1292604486fb0d6214d436685dd14ee1a747ca90231fc9221e60d8ee117e1198e26488870a9915461ab81592211098e5498bab0b0a47dc34e82bb04c6306c81c87b70f7213a40879159028a154433181e515f1098e044835702c20d2c879823305521f8c2b78e23030610a404182630865224e357889294170d5c8e44a07878217bc82848938df614fc43fc6010d9921be37d853f1a491f8e1ab916f0112058426680cb088215b4711461387822eba2f0c5df0c764042263c4b7095e032a25ac69723e90b6e44990a28113022460f8089185a0b6c04484b50c4e2a2a25ac5290d362bbc545919503be287a16dc08905b630ba044c6131842184c04482e705ca0b4434b84b51492131c28b84f909ee043c08e83b90bc23024437802b0a560f2453245e1896a022434b84c70a2e13e408e84f71492184c172887f0a560f2455f44c7898e2a0452444c78112184c52482df15321aac54344b5898e1784309808905be1f8c2f084b50c2629ba3f1c6230db22b748678b1e898f12d4309808905be28dc54c86ab098d178625a861301120b7c2f086230db2465a2f0c5e10969184e04482e705ca1a5c16d8b2d1826184c28b84f909ee047429488d90056149c1e48bca8c2702245968c13189a282c3f182df05a2480434e86130f0e0bac0f28a79140d1f8e16f82d10d2e0d5c0b088990ab612543f1810f2261282e6268c13165a022434b82db23ee2a3c2c28a0a9827022416f8b2d189a304c54891030c62433c5a24c4d965a2bda604c1e51f623132540c08905be0b445408c0914a12a0631186d91501178604482df0bc1304e8fc8088965b2cb45244c098c4642aa596c5291659178631186d90d3a1782596c6d913312a0634e91e094fb0b4486f4a4994fa12d404482d10d2e0b6c5248a9294fb0b6c57c4a498b36188c36c869d21511f8e27d818508ce38ba044c089150a1f8c0448a4914fa133c0ec8c092402282a3f1ca7d149202243f18c1318122a043188b2c98971b6489a4c138112304c5424c498be614ac62890751a31304e53e84cf0c461b645058a48973343ac2d74b2d899e282a572c6b50d3216862d08da294fb022461084b51492022453e4add8c461b6434e81e50ebe1ea43e48f54950f188c36c869d0a9129f631186d90d3a2fd4542875f0f521f2454347e38d4a0d5c268816118ce1ae43f144c7898e266a33dc67b0fc529be2918a6e949b0f2c27d4a4981122b9a503d0f9149927763188a0a898f166c3118b988113131c29480890db6131c4ccc69d1e3117866248a9c8113131c294808903b230644cc808924020764263859b216e281c2f985f50bc20f8c4ee4a079b1216ba4ccc089240207642638a3515ba14a44cc81e10bea2b922f0c5e1140d02261ab8089099e292435c86a518ce05848818b2d2232282c53e4b2d86ae133c35c86a518ce0584570467b99b60d5c0b084d70e4e0d2c860855b0aee15d41ba801b0052112433d8c4a952f2e44865914a8fc70d5c0b087e30e4d29262638089152e2cb488c8c1314f2292435585291f39304e59684cf141643b433786730db20ee47e04b939a5e313254bc089098e2a5c596c35717252a5e51a8529152d131e16d84b5165a131a505c69d14152cb636d84cf23ee1a745968af894170794505875e965b1d7c8618a0b8f921ea417882eb021e19dc8ff84fa898f12d435282db23ee1a7437084c7099e076456f914114f6305c0f28e4d165a223c35c8a0b03ae304c454852f177617dc7ca4c1394f60794352835722de1b84087811d05e2452c3c18b910f1a304a726c59b099e1a74856460f89ee0ee483e44c7898e12d435282db06ae133c35c8c6702c2306a263c4b505b60d5c263860f1727337c0b087e38aee2c12307d0b715bd131e16d8357098e0d2c1af8a9317562d1c57c860f1455131e0b081b91725131629788a8811312d434d84c71c9a131488187e31832022457b47e38a363d843f1900715c93d8628d869b0bda408c84f8ae4898b13140ecc35722de0762726c62321a9131e26384b4973317d481544c5896a1a6c26291031ec2131a3f1c5f5131d131e34d8a7718062b6c7eb9022898b12d434d84c50a36131c54890d520ee2bda263c4b5098a146c1ab816121e608cc34d86d90c461d7c72687c50852156c2639100898b0d5c0b090f304662e3453b8c0317322b6c0f29146896b0b6c61782db18460b6c25a8a9283b3) (ReplayFast.packedGroup 6 0x98c37f859107ba165490085510abe12cc25784b7096a0d5c1d7843f0d0a301445a8c1b08de13240c18187179e051408783c11dfa153221fc08907ba0d5c2a48c05028a306c2648bcf0a9a1f3c3e48862875f022428b86ff0b220f742a88595096612bc25b84b519d60d5c3708f530d6211bc36681870bba043c263836d073e357c1a482d104ce1f148f6852114d1099e5708adb0992478c1e08ac284c7076428b826304ce1a9421f835705be45bc04486e1124a133c35c87f1023a0eba133d20103b2098c307826714e6145c21f91030d3a28f43af87a91316045c86b426783b2183c1338c0315ee079462a84e51085099e04481d90a2e098c21f910324021ae43078c030f620d5c16f916f0d3a1b8415d87b915ea07943b385652122099c11980831f2e29923dcd20103b2145c34e80890df61b342ee87e28f63145c34e8ab5174e079437d86cd0bba1d7c87187a91889183e90081d90c1e281c291859b0bda2b6c0f28ecf0cda479a307c59b04c648040ec8517087e440c34e80890c1e2a6435c85170df61b342ee869d200e3e52307c7b103b2098c90086b90a2e10fc88182df011221c45438bab087e440c34e86e50f4a1dbc3dc87670f1a132416f808906ae0aec43189a10c1d21c628b869d0df61b342ee9023156e1f8e3b38717212e127c2ca47b194923012266c1e51a0d10fe16f808906ae058421f84cd21e60d2c25790008c1f0e241af8abd069510fe1ab816121e6430443882450fc5071e23b81c7087e4362131c1d90a2e02243d8826310c2183c2958a688c1f076428b87b104c60224430860f0a562f32307c0890a2e218451a81e5124a133c087860e946b14ac56142638f6207641318a078a4629da131c7b103b2480413185231805098e29185ed04c51ec69008a811526161434e87b090fb118437c487181120d5c884858e90c32c1c580485f83ca316a2a4c34b182a43ca196c6b50bb5076604483570dc20764352832d0dfe1be42a486368f8335cc175454981120764196852d096b1b8404486a506ae1bfc37c859508d62402196c1d914f621f434b8a6f09ee13e42a486bb05be0cb4172811d03ea3f9c0f284b50c66448225ac2df05a21a5c1e684b510c2219443886ab189115260ec8a7b10fa1a5c53784f70d760b7c27c832d05ca04740fa8fe710be12d431983b90d4a1a741ab86e10c6e1be43e085ed0d86203c3f085ad0cd2152242fc07f00f6217c81282571db1211e2cd88468a93457c2a4487d94f6076434e9201164e21f451a91031c8921f65938a7b03b229bc43e9201140e13f41dc86c3101e1f8442e85b51a82441a503c1d9023a02245378a97163e0d5c8b786a50dc2133c35c87f1075f13dc5038c67075e16940ac817b03ae29968378a64964f17b453d4b1f94f617b40ec8a7b14de21f490086c3163e203c3bf90db15bd2c7e361880f0fc221741dc890090fb29bc9008a7b03b22c7c57b88a90b3617b466d835722de1a94370811d099e1ae427b83b91b4a16b4852887c963f2bdc53d8fab14de29ec35d81d901122a5c58085ed065a18348314b01879a12cc88d84d30b2a1bbc23990d90b1d2b7e17682f105a6416a505c23314152b760b0855a94cb131c5324a3581120d5c2688161218200a451a4a9781120d5c0b08cdf069643cc26685510ada305253dca7b14de076461a8089124a133c08784f715f20ee4861907c94f702241ab86e11ea618dc37d8a6f03b24344235859494df07642968088946b337c580855a941710a430e4381817602e41c04a0786ae45bc3708a9693b70ccc19049999f9e3fc430b8ff89133166c30c466385be336c04486ff06ae223c1b5839f053e09248ab8613803604940c341d98c26076488189988c270f7404443678786184a0ecc1d90cc647dc34283570dc20d9c31b86f90f82301460d903507862fc23e0c0890dfe0b7c34b835702c222642ad856f0ada02042248183206e007405d80a48cf714cc692436781120f748a091f705be1a1434e83570dc219ec60d84c9206a1dbc1dc83c10f6e1ee4274810f0302061c0a2854d06ce157c21487c10dde11cc4d0c4b3179d1f0637c846f0b251ec637287871f7119ee8a091f714ea2b648678b268cc702241ab86e11ea618dc04483570dc23d4c30f86fb05ce0f7429a867b0f62282c43785950b2205140f784b708de157c0368187021e1f0433191d68f832ecc53989fd03ca018471947b18a6a1bec56b8a3d10de16544d08ac1093e1ec233dc0890df61a2c29a86cd0bba0f741ab86e11ea6187c17382d1141621bc2ca8591028a11bc2af8187021e19ec3e291ed0f811f163e28a768cf72b6c57084c914de19ea443c1e51fd91f160f282eb13b647ca33dca071461098e56d91ef1651076634e808903b2098c1ee867b2282221c5f68c17078636743e286330ebd221e0ec82630cf602241ee8357110d19ee0ec826318090f762b5872684c702241ab86e10c6e3d4a0ecc089146a47dc13181d90cf6300460b8af507ba12cc8ec8bca87bb2a3c0f280890dfe47dc2ca85331796045c1ee467b84c607648fb8089180a19ec2598c1b0992281c5e7467b81121bfc0ec91f719b60d5c2c985950abe14cc8e481450cf629ec56f91d5177519ee264854d0f9e1f146ce83c1179d098e2c291f70d3a022433d8c0504c6305c264875f103a40d43e287cd0782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90c1a7474580361d127f2c1eb11513f5e0f18b989f931b6c3af4a3d947a00aa2a5c54b0b6933f67e48cfd1c6d3f267e4821f04363f6a7e4cfc9044a40123edc6eb0dd209fc55e46c98d921f6a578ca3b154608d457841bb8b0206ea5aac0290042006c1ab917a849b1b7c37c41b58672121c30b824d036a2d52676ca99075600422cec4cf115213dc0288be88777249429681eb80a213da009c6ab19d9001e12e8013000e1d643918755011e07ac314859d077632c2529c4630092294a511c17714453abe0bb81711d5d3f3e06780629f131a7c3b44f818df614ec3664efb8bda411a613cc271d153ace00e806898833a6c0b98f04984f05cc77d4a2382e23aca2f3c5e7184e28742ef8a2295db077c0f08aec9497310433245e78bf617b42f38a18945b28b454d81df149528b60f181e11459309e2f885eb184d34767c48d1c9c2b38540a181371f0138567e78e149c9b35b40a18e4c9f9f04e472a4f89828604dc7c4430f842a084418791169f97008c1eb4fc18db6437a7dcd0dd248d054607b81509f6b0d6c0c14fab8a86059a7cec551023d3e5e718850a9f2b02e406384be9ee3122c8954f6f8dfe33ba7b0c1651e33006478c433d85b20cf27aacd5f111e0cba75ac1a302c9312675a8c491c050e860e0825307413c6601383d68cc700a401386629e0344b42ca408d81d6023277ec04503e53bb60758425098623d425d848b08f13b8e37d8594854f0744153820e9d8b3b1410a8107018a04c2770c0430249178e07685e292cb25945cd81b1128525960dc81af12c93b7e15292eb218d3b461d591ac9a8b0abc10a4b999a8a19a45cc4d459a8a1afa0fac05303e9341637d8d049d9f1ac48f243b78d26155c2ad83b723593b2684d84f69b13166c3c687af1b1216ba763c6fb0a7e1b323c9c7930a9910be02b842e9d8b445c109484b80fe01ec13e884a878f11441e34ebf80fe0a9c065444781ce122c23180a3003a111a75ac13d026e3bb2726c1371ee1391606c80629c47078c63247b38c561eca448c2d91121387608c8d009b470b5419e4cdf8a52337a620cc410d7d367634a8689064136266c481dd046609fa682c6b11a09042e04f810a9133188c44c4d898c4647f26b9c6ff0b252176311885c811f034c0474d678d423dba55ac6e1156934be34d9240937b1a7c4de4c758d3a31d2692c2c50586032a682c5350d9933fe021806899eb09041a64cdf822634625f6c6210c562fb266dc287050a0b0c1274c9781263b1a633c07b010211e262dc12d223d315e0968320947b28d451e4c558d2e23f2626c35700fa01fc05f80c1066e45f2624c13d02663852622c6950d120c7a60bc35b030d305626484ec9827157c2c84c0983520dfa600c1a30195135626884d522452f2e862801094d329a40154bc1830e060c07e8c38977b0b8c8914a6f94de2eaa1d9c6b90765098611a8260977715ac385470599fe341470240af8e5602bc3824bb984a60e225d9c6dd0db22dda5d3c6db0dba2daa5c4c6b51dc52dfe03e807f21e52d1e378818684b3406c12c8fca90cb212c030886495bf020456f4b2d965a407c76882571fb12cb6596825304ba3b22596cebf04aa3f3a55ec72b00222af43884b2786660c72257c3611539057e0af84ae8f3b1be43ce81828ab3054c2ac4b1f856e08c2057d169015e09543944b078342448a580c2351d852bd60c1818700fa2ad407e914500a2004456fc3ab00552b5e56b8e0d026e3bd256bc133027a3872560c2a9049d2af68aa8d66956b00a401286df224645dc0638a99a5fa004254bce612062087c8054a958d423ad2543c2ad04212a0624c83e894df2de41b08b4689bf137c0af8a6f14f746b42ad4a6f8aaa155c224815f21cd056e0ad855694d3046c0ae915894cf1adc51a869891730ea445c4a65937227141b089d68ec71d8c7168c971f7d08b60ef822c94c7077c3a84a49817602e41bf4a3d8d723b8a51ac2e11469218e06383e88a03140434c476390c61d8a51ac2e30055281e19982fc934313442ad817b12a921c68058fe704363982431c225043238ea42fce652066087c80648438d72136c17186988fc7399409b8f8a8f73426c015811b09f11ec63dc87b123151f1604f84768f732f3c602851918451ec628f851b17811d8e7ff8c971ca1198e17483068c1f0144092455181fe040434c443f887e3ffc1118e5080e31a7c038454981fa060a25bc6cb20a512d60498182895f137c2ab443f844208ac71d43dd83fa2a521d7c51920f10c5615f880084cf0db418a426383b2145c13184b50cc602240ec851704c61bfc2ca9201096612d41d783dd2206099c21f851f180510fe5338b11219e2b02133c0890a2e1bfc2c885510b2a12bc25b84b519d60d5c13385f30a3e2b6c263836d14c60b448f68a7684cf022428b86ff0b220f742a88595096612bc25b84b519d60d5c21f8a6305a21a1445a846f030e043c2f6826723da29a221fc36d098d0ebe04481d90a2e098c37f8595240212cc25a83dd075e440c21f8c01151e2bd45e585ef10bd10fe04485170dfe16441ee85510abe165425984b519d61a741ab86e11ea61ac423786cd0306061c2ee8145021e131c1b6839f056a10fc2a4860f0a4229ca307c1e515be1e0c3c687631a820f041f9823113f915262908ad6887f440c5d98c5717710ebe04481d90a2e) (ReplayFast.packedGroup 6 0x62405c81391d36104417b884d1d12233c747400ba1aa3a6406f823700163a1428481ad1d35002e17d8e8b21aa3a6406f8299001502b686a8e9901be0bec7458075015a3a1c0cf81a11d0a002c74942378b6e435474c82fb1d1608dc6f485a90826101c2088e9f1d2a3a6c2dc85831d42371486a8e9905f63a2c02d818905260f1c32187a70ee21ef4255844f21fa150c2bb85631d390f1e1d882fb1d160a6474981a1035222c2149d0d51d320bec745805b0312031474b8cb3074e12ac3df87bd0f561e9c1e38293051a3a247468e8f039609a412445a9818e02e475983e8846f16dc17d8e8b0312031c2d490d307d22bf41d48e971d2a01e401a90c3085e088c74882371d3d16a617d85a91d15434e2db90c305f63a2c0c4840f08063a7c74a8223000200d4750842f1b8b01dc03c8e8d1b8a3a5a0d6c1ad21a63a8286ad0b91bd2103485c8de91e9b02e403645a9853216a4749400184460a6c000480383ae093a21cc24f25f60cd421c45a9834a248217dc2fb217237a4753880285f7431c74280b90b520bec7a64ea39d463a4a17dc0b905f5433e2e78210a18f42e46f44f4d9d3e3a147a68e8f02723a6c046800e924304dc74248038172031449045a9827201b42138e9a835b3a6c05c80c5218637a4032813900363a1474881ad1d160c3410741ad9d36430c6f481391d0a067c743807502fe02e403280451d12011c0c48299037e433c74f85a9043a431c40181ad11e1431e8618de901723a6c8678e9f00da031c2db840d1d3219748638e8ea1a702e48678e9f028637a4036840d0f2d433e0a18de9082601b2861c1431d3542e60a18e9b026e14247424f4d8542084474290b91d323a7c2eb8f4ca1730234858c1391d353efe2098e9e9f1f103475990b88f2f195474c42078cae3a3a0ccc40d1d31003e32e8e98801b24c41f4400b8332016417c800b237a1dec8f8800f040d002e005800d0f2d3dc62818e9a8eaf03a406542058eae08127b5c6591d31036e06d80629e9b19547504ea7861a3a42751c3091d2101be1d38e95080e01ba6bbc0771aed312e32b8e9e8e7f088410c821f1d3e3a246f486590e7e3a6216ec45f1ee100062dc8c4b0002003416e4e49831603547434e3994463a7c10e80671d11288e209884c8f23000c32a86571d323a3c15185448b931e446d145c38b92170a436ca2310d937be59f8ba106c22dc2641c50709fe1a6222ccd231a3e1164641434f86aa0d3a6cbcd9704ae094c7534d979d4609547b54d53946a23f267ec12f14671ae428a48ff946623fc08b88fa9467044c08a8a3299bb354c72d4cb399663d3422a8e98996711642288e96995700741f4412780a2049a625c29b04464c0a620c6a3066632ca4e6c13f1bb5264e19988fc88c7118c7cc49578d460cac6cc48e7809a255a42fc85f1fd6403410d8e6490bf217c111821d1c59217e7df82291c750d3e1a781a1069110fe21f885e91af045c08a891a916722cc0dc81b111cd22ce4e681af11dd02fe2bc80bf0195215e084816490ab33f442b8e4910aa33f442b8e491c5521ee0758cfe90cb2ca45b283611719216e4c9897d139d216635885310d99215e67e82270452087471c48558442389a426c0e900d9210600d802907b120e63128c4a906b133c7c747ed8232437a2accd971881000e459800288a714e427c40038006114a05fc6df018602fc040807d0ab1000e42d8003002e177403d807d02fe007c09087ed0a620492090c6f1199d000e35790b1017e000c43d8531099e16748e54003800602dc06082cd000642c400b801f024220d441c83e3004207cc00b80b700d201ec03f827d109a219486188d6907332ac41c81b91081213603f807b04fa01f46fd8def22ce37a2001c02307c642c406080b70102007c00b807f004201f42ee8d3d0dfa112c0018069041e1fb418090f322a213fc281853105a20e3c2ae8125199e343441a81ed109a39246fe82271c052136426885910aa337442b50c384ae095478550b18bba34142294fbd8d3a225a77cc6352161000e1ac8353000533ee67d8ef89c93088c11582291f7937c61ae8cce9bdf01ec03f8ded9bde39246f682531be1392612a82571c55235e03d807f1d1a3a241298e8e8b533a242d48e9490b7216c46b4e2980fe01f41a9834c9bdf37bc714825d1c91216e2ef85eb10b5430657e890508ed42de014802705d142b636c86250ed13ad601384dd0ab63ad42aa50ab86aa09ac15190f30342032a7ebc5f51fad1106220856d0aa938461aa8e11050542a631a82c31a4a131c2208476a1370f0c42e504787e2411a638c0db01b235e2571c96d03c623e251bc6ab18e23eda4cdc99b15c6078451b50818c520afc2a54a7fa1a6420453f50978cee0baa848c6a30c0941f6205860ca0ef1a8c306506f83c228ca835c16114d541760f1905b8c5216d43f48787231e4392828c46301ce122c25f4b998c622e62823cdb700a6255a81dc29b051a361a81cc1bf206f0a34101429788da0a5a81ac401081636da815c6290b3232c2811c623208d255e3528804913f15c444f491992ae045c48c501f823223ba80dc3e320231a8c2f350078d6e0c9219fc235067d40161f1860c8b7f1ab42df422da4c608b2800c7750ef9362615a8d889ff31a948584da78ab6369c2aa4b9983ca2e6225bc4b720f13fc649c8ea89fdb)) (q (ReplayFast.packedGroup 6 0x12b47fd85811fe912b625684ef0436160480c44ef8b023a0a256cb67202912ae1e18d9e89030f4427d447f8cde429a23ec66d0cd2303c570843d941a078c90682ea8873232c2d8440d8c523f5a1e3cd8506910e6e08a886a8703009c00e811e86fb0de44a88113159d0de608a8117122506660cc8ed31d82094c7654369896611ea19ac1a322450c1616f8bbc85f31bfc1ad839c85571a8c35986fd1a7a44447fe831f07363684280429981da4332149c11919b213ba135c7870c5a1b92124c1e3142d08fe07380a0844f0d5c37082078d4a1be20fbc6350f8907c634a86890639069e091870480df037403741a586b60e7a0ccc1992042095c7ed419984ba09547e8418f81be20a2083c0e504d63182000c001218d036e01a83f101b503360e48bde816712fc261863510d1003e31d8a288017445c1084001834e3a7c0008ea1034a3a3c00580eb001d002e0008ea1034a3a3c24d81a71d3e000c00580cb05120abc15582b11d163a347498221038602cc2db820323e21de46e38e890cba066417b40b380023a840d28e8f034e3a7c059800e8003069c74f80010b6e1e5c059c0eb1f1d01be14891bc800300042468e99034e041a000c1a71d3e00040378e8f0442089c7458e89015b072477e406f8002069c74f8003001603a49788e391d1500060d38e9f0006002c0008e8b00de3a3c07492f080df069c6254001834e3a7c10380011d3a064424481a71d3e000c056800b01d2357c7468d6f1aee1d7406f87711d32103461f84c28003069c74f800b0002063c3c88e928003069c74f8207034e3a7c00180ad001603a46af87571d1a0a8c6b78e930eba4a8c3b8800105f2033474240019ade1d74951875917ae03a4000800b01660da474383352246150c2a98e97090e01bc21e41a7834e3a8420988b7003a01aa0d3ca231d1e3dac0cbc425031105560238824820f195474f410381da22543dd863505950336000800b0262144c1798e9d115e0c1405983350a86448c743400180023a1400c81031bd20334035410380022482066c4112161000614980f1004e040c7438075019a065c0008ea1054a0ac415582af1d1e3a4c7468e8b01ba0ce402d85131d3a22c474b8879090a1ed2000c0cd020e041463e8c7b00023a3c14f82a11d1a3a2c0aa8759034e16dc6b78e391bd2088c2e68e9e834f03340008e8f05423a2c02d819702063a1c03a829302aa0f1c93980df1d320a8c749829f1d1a0ce408283510192009c1f4840b1d3e16e45ba415582063a1c06680011d1e0a8c749829f1d1a0ce41508e8b0386065c064829301e2009c8e69191047e055430b854325f63a5a000c107020a009463e8c7b00023a2c17d812d0425000639f80dd032e033406481031d0e01d401385131d3a12240008de9034e16dc2dc8fbf07d1069e06e80bb119e3a2432b8fbf05ed00060cb81031d0e01d414980cd0192041c082802718fa31ec00083eb21d23a7c28483fb1d350006981842f000216dc01a8e9f11063a520cbc10303163a1a066c3791d420f1c0818e870316069c0cb8e970492007c00581f70196033414c8e8b00b601d414980f1004e009432191a51aee10e474641a786f23a840fb82991d16040c7438075020a0a4c01385b70b720fa474f8509220a0fac441840b08263a6c74e8e951d32069c6f4419786f23a84243801f001607dc06580cd03e23a4c14c8e8b00b6040c7438075020a0a4c078812d220a0e0c74e8335032e1ed443c437983ee193463d8c7d020a041c2784249803e002c0fb80cb03e23a4c14c8e8b04923a8439f8e8f1d220c2c1c783808493007c14c8e8b03ee11fc74f8107020a31f463d85c30c9907de24082991d1609241be8e8d038611f405e81f11d26016c0818e8700ea0a4c07884990926126c74e8e971d42065c2a386170e6607dc21683350ad201bc6f4821f1d220de4747448184920df474681031d0e041c24c849309363a742ae8e971d42151c30b8a088493037c124437d83e23a4c1be8e91061639221bec49302063a1c03a829308fa0a64745805b0c86469407880251d2e093c19a887909323a720f8c1f1093607c4083810518fa31ec278837c88ff002c11082231d1e1d5c6f4437d8c9a07c214ac55725f507c600f800b03e2033406f80cb0493123474c41f19d42040c743819505323a2c02d8075052607c41e386430ee2040c7438195004e007c00585130a123a7474d83050ace150c2a38e991d2e241425690fc83e316dc75081031d0e06541af82991d16016c0828293003200941248e8d06a2070c19c837d052a09441e38d7703e23a240f08b70878f04140818489220a3a721bec075052603c43b691cd234a49cc0aa84870a8643ec74b4249849e230412442999d4e0a6217dc5d30bb21a6214cc025041d0a4e1498289004a083c14982991d420a74751429985260a2401285d704210a4e1448e8b05363a843258e8b0536126c75041a780ae15f424080df0f4e1ef43f781a7089e43f42a1837c846f15ac89141ad843e39120d3c0df093e3a5c659847f0955069624d800b054a1d5c00b80030e723a7a0c4c0eb00d902b6005828905221d5c747400ba17237a400583eb1e99002e86a8e990016120474e8f7121aa3a6400584811d3a069c09c8e848017435474c80df046e42e46f4800b1d26069474280ad21aa3a6406f82fb1d16) (q (ReplayFast.packedGroup 6 0x15c43fd8959099e13dc1dd8925021e047c17680ff0f0e205c35386990d8221644ba86c31a321aa44b783e3128e17cc4b646c18b8a220a353c6a70d621b044ba490d899e42fc27b47fb91ae250223ec5150702101408f849901fe43a21bcc90d035e0d7448d853506ba14b40a5835512b21fec4ae892d08fa0de468847fb92b61fec499495b928240a448c494199b23332486c52d0a6a0d741ac895b126e2504814890c92b714b455b8d131f662e32422c6f10b21052e55486f115560d740a588078bd204540898ada8bd317a448d414b900e2aa44ad851702961bc41aa8aab152a336c3788aab1d6e2a9c56d86dd1089201e1ae814b0de20d545548aab19b6201a48cc919022a044c56c495b8de2256c5544aab8a5a256a257c4af154d2aa61ae892f86b22592403c97515f22de460286dd1b8d11764ba8c2303662eaa163c6f50dd6341a0a5c35d06aa0b1c35884d7177615ac29a814a858f0d641aa835d19b60b1c22e8b59125e11763788c9f1896246c36e8dbb15562abc556869f0ece1e3422e8aa9241616ec5588ab30bba201a22ec69f077a128c28c89bd02ee1172625cc4b193f135c868889b10b214c464f4c4b8dba312c6484a9f8dba3622163c6b119b60d741aa83590de20b1c42c86cd1a0a145c5d98a9f1ba6362448d8de983622b9a6e9cadb1922044c4ac4a9f96ca374c4978a9e9ba71a7c3998f289b8b044c1cd867921bd362616a91b09897044c2f4c11712b1110e34a86d4858f0d641aa835d19b60b1c2214505a09240b432c904e858f14c409186cb0a0a0b1c6c4870488870b1c37884430bd2371455b45e98bba17a23b7c2d503c6312a2f4c6a11766374c3b78a1f183e30b45e282bf0bd11dbe3b78973126a2b8c16a8c4a8edf2ecc3b781b31842285c5fa81e32105374e4eb87ab17411dbe35081190ede437c3db867905aa13a45ae851916d9371e08c8c909b431a7c3508996858f1bc429b84430b7617749058da11b8a371c51482c71449371e5d98dc71ba61eac5b84dd385aa374c4b68ae31895374e0d987ab183d371e4b981b31841371648d8dbb83662b9a6d0cab701222ecc2dd85dd0d421b943c389d70f56223491a8b509b2f04f473249ed8c5227b26c4c6f711ea2bac6c2c08d08f535de30386ce9abf188c5f74d138a6a2eaa497c1b9035e24ba3fdc7331e61110e22180ab0ad6163425987fa8297052c28a4d0785f60c8266dc6210c5230b2659c3590665327e6d3840521391fee26b870b02961fea282c50502961c2a64bc62f205d20d635288348887110c75a42618c4e09823edc6e10fb5137e01284de98fb0d6c64b4af58dc22bd2430c53910c100e60768038815f46340574c7b80f64bfa634c1cf03e900be0178fce892f125c6894bc780462f1a43dc42310f50eee26783ba833f067c8a7449b89361b7c87d91610021318689280fd0dd638c403e80271532061c151930a852f039c14b4c4d86b2336a625c62323cd30fe3509194986b188c8f14c1b8d3e3e9226fc01909bd2bd63758af497bf1bc44ad4bd78c4e47b2132c63104c92af63708abc978f005c6264bbd85c2432a5b3c35322a12d2e027910e872701341d5846707ad0e361c683930df1225e08e811b0b411786212841f1a9d0b1e50f869d0c76188436c85dd1696178481188970ed232f43b3898f085211443fe849f13e6198431a82c71b112d2e34e83b920552cae1568214961b1b0c40787e110221a6c75b90750ad12b3e1e1851b1fe1288e76e86c293c314c43f749df811222d631a88b493b30ad40d248b7881e22da4a8c60108952486315915c92271bfc1ad8b2b05f124161ae809f119f2f04143439b8d3e0e6a458c6350dad22be316875e8eab079458642d783ca31920f4cc1b029225d2088cc330c7630d2039cf8d026e399a01cc4910985001e10c81bf00b6097401c80730eb2001c3918755002a08e404781e905ae18ac08890de82b715dc0ad424f8b46093a2ecc4f50bb1229603b8dd2893b014424e40838106365c75242dd8a5a15ac05582dd0b1d221685b893090f317ac8c2414f80a2053a435c7871ca5219e7f18b0c90533f8c62f482583c63f8c3fc46d5863e0c84156800a8c333dd409b8e3a8a7714ec36a42db88620b6c30c48078b3212aa3ffc69f10d51fbe26788a909ee1f4e02883a907ad1f1635587c18d3649a23dfc1e30c521a7c3b3875f21ca1e343d484e510ce1fe23d5c1e30f551ef636e82d9100d16fe3ff87d30b7d1eae35087670dca1e343c387aa8f6b18c40f287e10efe1eae84b85ae8f2f48d4465885c8f2302445a547718d42480a0f8c1f10bb51db60c3817f06ae13523aec5ef0bda2f3a39fc53902491ce609b81391bed1cce08981171255192e1c085a50e062292321c2d50f8117a636c8e748b8705940b581a30aa916e62dc85c313d917660288f5f07b1020e0418d971ed209747bc42558106095412c45d587862aea2e1cc690b720ef44ef45b993b231a22d4c6ff11090e8606e838706720e822bec183009206022b4c75f0cde16b22b3c3c323c504060808f508ac718bc3128c2c82cf03f40b3455d80923eba280c1e30bea341a278c4f10bbe17a44ef44f193c217bc50c44ef9b762f1a21cc1e308720bc2256c51b0ba908a6022806a843b12b410e82290b02327a114cfc7044638d210ec229043a390c2c08e3e895b) (ReplayFast.packedGroup 6 0x4542d34a3d9e36380c10d8f0a906720cc6eb49e39c2a050c09c8e4d0432384a041cded165a04ec04149d586ae35924e4d1930e3206b24e3c361177242524cdc7e10efe425c3fc433d85a60cf24afc2d31f81256e1ae809f0c6a0a1a4a1c6290bbe250a4a3c62f159d250e2cc8cac928313d4307479f8b321e7a49bc6210c76197a49ac2251c8124ce02891b2925f1a7477f492d822241ca495cfd30d963f6231ecc1b05da19cc33c8ef2894318f4250865e91af1a942a884f31695229e0c386f708f505de53f899a82e305dc67d400182e605c400048658caa1974821417782ee05c475647738ee60982158c2b11b5a36bc2f889e2908b160c84447fb84a63aea3f6c075050d1f36182835186a2448a3dfc35506911e8e4f885f117c50ece1d98a3c86d318d41b447a1931a0aec4ea47938df63f0a3c8c04b03e51e2e36e8b788f03018c017803100011d2635081191b010f1e3498f990aa90d461e383508e7302e406384c28e670d4c1a4457f8afe4232383d219134a1b560f081e314811a9e26b85148cf7421c32b903c8bff0dec8a18b048bf303b426145f385e217a693182308b4f0f0c7d684aa8a9f1a2c34a85da8a9b078c2f88642895f17c43d5447d8b322092223ce790fd10f566688ccc87430e848e08ad08743149c28e8aba87131a74811433d8d5635fa195c7a324690b1e2538664855f1a6c6ae428987522a0213ac1d704f909c62978122847b44b477641e9802e3f2a03ac35d00ea24ba0bcc51711521ec20a5c62122a501d60a5835d00ea05e41d083d504e207a40878925047a17a4087892504ea0d8416c82c702321e2c3d0880f1a5e280213ac3610a2e1bc448d8ae115b6304c13a423d821e249448c41e987aa05e4138836105b20e840a5835d047a2be4176877d23be07a419e423d87aa05e4138814b06aa01d45d3835d0d3608f4144836112362b840a4833d0f2a1e3c37287a107110a2635583610d7e203c3c7833d12360524570423d86c204e411e427187aa052c1aa8ba7074209c45bc86ab05122a9c1698d7f21be0abc2fc8b5c855f0244157428982f20f541aa835d07420d64144827116f2052c54a844702460caa22bc5710b21111e3558ba7095e21945b5893505a613246808d7f0fda1df438385a71bdd0cae1d0835504e20d64144837b06563ce2138c35506ba043c492827087ab05e4144835d07a90e2632d838887ab06bc49342c785b21dfc3c782ed067a043c0a48925058d0e86144835918750df62b98cfc86f304e46fc42c797e604645704297842231bc150827c85130a5c0bc807506ba0a2416381af12b2148c4ba42c7858e249408792350d421b740d789750a56251c048894f0c561e02144c0750a2e0d7437a86eb05120eec4928379003e047a144c35502960d7437880750a2e16442b99181052e05e414482c7835e246a144c1231a0a177436e8289035e23e43df896c85132fcc4ac814905110a5e0a583550dd61bd41ae80750a2e0a5c5d38d05058e0de42ee8aa7138a2d943df8b7086f3341435c84cf07762494480859d0a2a0e042028571146a43a2163c355114d0a5e1aa88a7052d0ac62f68dae855f18a43158b5e852f32cc35c835d0dea1bac14b84cf077624941c0811f146a03ec16386d4852f01d40bc835506ba06bc4958523126505e6375835906aa05e415782b106fa1bc437a835d029601d428b8297124a043c1bc8b5917560bb43be87cd12862e540a485910abe15343358d7e86fb0b4416982d507410de615882af02f20d541ac86eb06f20df416882d307431fc457d437d86b21bac37a835506ba052c03a851702f20a5c128837916ae249408782af174e437c5a885f30c5e1e445a4437986b20d7403a851702f21bac37a8297175605e4492810f06b20d540a582af05aa2e9c86f837901220df42fa862f13910df63158b8486f30de42fa85ff16f90de64e389ce856305e403a85171202165c15786eb0dea0d641aa835d02960a5c1dc892504a22e9c08782b116a22e7c16a862121bd0ac6350810f0c521d9c372878d0f0e16b42f68e70855f0d6455b4297920224941dd84cf0d6211f468242798c521eaa0bcc0750a2e211403a814b06ba0d541ac855f0ae646045ca8123174e1bc413c8b4d155a24dc0a482d502260a245c5852b05da437c5bd877d0f0a19ec3e687491702153c22b81788513044c28b86f11a0a050c2ca81971bf509e64a184c911ae2d6455b814907aa48d213ac14909921e4c19e41b5818228d40da42718e662a9a0dac6b92336354a03ac35d0de20de403a83bb124a240408f80fb01fa06d47b38595225a04dc71241b580ea0d741bc86a7124a0eec08f80fb12021bc42ca912d052e05cc39c8eaa80eb1fec289835502960d743fd85732302048c353837906b21bc40da837b06fe0a8c1798289056216542ac844700ea24b44a0814906f901d67828ef51e6a3d747a78075031603dc06e84870ef506d63fd85730ae21a9c1bc86f10b2a0d540a5835d2302048c1ac855900f6111c138827904ea039c06583a1055e256c7828f471dea3d7478b8f4f1e5601640e081b487430e844adc171128304cc7b343a19e0a3d1c78b8f2b1e6a3c9c10c83a0925b044c08a8aa08d4f0d74353891a88fb167423e46a786f2052c1ae83550dea1bac37886a68ff71bc41bc85908d4f257c49a82d50b22)))) (q (q (ReplayFast.packedGroup 6 0x1ada59ac6df0dd200446768b349aaf18346ab4cb5986e17e22a0c5410f62418a256c6ab09592f265e4851496bf18345af418b831606342858cb50e1d355e158843a9a9716542c88d3781da123c25f474b8a063e643fa417182e2350a0ddc74b0375309e09e81371ded13665c484d900552fe656087da97b337f410c8dfe9793031c8b94bc3804e0f625dfc4a9094a27aa5d7ce6f026e3e4a5cfcbc900e52df65d784a7177d05c60b8821b184d2d7e1fc875c969f07f46134b419cfe04dc7d04935926a34dc719821f1fb124d680189351f892cee02883d8966b11ec6ab4b3396221ce489d84c2964b09a48d14b1b891a17e258bce4f1d02185c73940d181da0342567cd2504f90fe65678b1707f20fbc72d4b179cca0fc482c467b8cf6423c8208659210925d661181b112e92c4606491dc961f2a1c1904acfa0c2397c1fa905294f71d8411840f587460e745a782a301e916fe2df892094cf3414504c40521a1169e2ef85990b4d16c626885b10756156a4e9cb910b42299a4e5c95b169a0a7c40149c79b360aba408c6bf101e20443f08568850b01fc03d828485bb0b745dc488b85a62df22d8c4d114f636a20a5c14b0b62271c29585230a522c445928b3501222ee41f18b1b07722d044458b3a938f052c29185b11806052c2d886ab0a2e17ec26784f9159e2bda49dc623127516c62d8814b0a462ca40a585290a5616c42fd89c716262ee41dc869b01220f8c8b586bf18a2203c8568b16938f1b645988b0f0c461f0435483e3166524ee36c87c0901b1b6431187c48b6317ec36c86210f890bfe5dd8c508297052c17f8af70b62466459245b182960bfc2fd89b50d86203c3f08b3b03c6352c7758677021e16c41dc8d9085ff0bfc0a585fb0d561af4407877f1bf22bda17fca0913a617ec35586bd102e1e944068789101e1e3c3bf814b15ee272c17f8b5f17b243fc4fe42ff9f6e17ec4e382ff21fe24ea4e3c98b138e27025afc5fb0d561af4407877f02962bdc5048bc3011128260a58a0915ed286e3148a1a961b0dec6c54a098bf61aac35e880f0efe052c5048e15185928262fd86ab0d7a203c3bf8b5f0296272c5cf8dbd10221a6c50d8fc9141213445864b9f97f238544fe49d38296274c2fd86ab0d7a203c3bf8b9f15ee38560f18fb68e2b1a6c31091a885ff1aac7db871504320bfa709c2851eca0a1a0a5c5fb0db2052a701c8f50f96061a517cd4f15be07da4bec97d10b607845174df99a0625ca5ecc9cb14e52e5e2548bd8892b12540d78f7b172d1b8e34e86e283e30a840f8466b8d761d7228dc51b0cd537be1ac84b492d314d44b4490d8a5a243223fc66708fd36be1f58dae8377037c0dd4ded8dfe165226fc02709bd29362698a4c862f1bac3748287062e0a12651c6a119450aae19382aa8ad31a742b44dd38dc23b9a2b3c62f0acd371e03d90aa8dc7188c77d42db8c4a0b6a23fc6e308fd095615a8254831f06440c74daf87f2411a666c6a11fe506ee0c881ba905b1b744164a0b969a282c085493b86c2295a24ac93b03722582224c01d013a01447be4129999a11240638129092933660638cd895cb1b7c6468ae4812b02540c348658bf61b0c40787e110221a6c8a9856916dd19ee432867a9b4f305c07e8fb4976b14e45da4d9f8dde1bc413f42cf84e60b3a6c4c2d31a2535961e6847a9abb1aac3548b388807100c28a4c279d5e309a6adc6dd0db227026a9c52317f934be59b851b16512dce36e86d916e534661ae815d0301344e08c8cd2996724941c086b6840f18d410349958ae6193a42bc6a5132915de26785550ab632cc2bb885695cb135c5724305860a0c9241bcc6f106d3446025804f030d341e37f90ae838b0e740e2859099f71b64514483784220a8413f44c181760324260438b871620da62dcc5b023d02be057801099c704b41924c5b8d72316a409c1a110250c3e150830e90871c0c4214cdb87921ee262ac1d704fd2dbe36e8b6e8017315400544959b521254666415b89ae056a4fbd01f13ed336648e8f611b5133467cc8010999b13446d34cb38d4a1b7c2688698815f02140574cad9fca00aa1bbc37506ee032a64fc16d189701d41424c3b8d26225c27c4c1b9f0e04dc72f479184fe1e441414c138a120c6a35bc3bb0d6d24061dd852d0d6f0f5c48045fb8bda17ea152d0a10b2907c635b82a3054a07c2222c62b1f9111062b68555088235cc2228fa897e71b646164b6f8db22dba5e6c373019517ee2fd8a1e89b313645724bc3a12624925ddc3b9177314b44804bb5865e244a5d5c35d013e060a556c52315591d763ae8bce972b2f1456186291fae27925c5c6ff03492df608c8d7e8ebb2bec5e28b130eba18a43e2491399d6244c6bd475d8eba2f125bdc69d19612de61dc810f221926562678ae488e311c4868497f92fe26525b5d1231f692d9633183d692ff07944bf4b4d86ba2d3205ac0b504fd2d7e680810f16c12d76458826296b317c413c4b579f2a164a4a3c6351eed19ae1e189470cd219ac43b8d9e96a3325c7544b498a462d223b9c7731ab52d3631a809f05091dce3b987e89693325c7894b058c521f02497c3c3125d2bee36c8bcc86cf2ed41b38bc295a30f2c27b4acf85a6043c6bf4abb8bda2e62557c6ff06b60e8a556c1171a212aae3128ce2955308646294aa19cc6160472f4a958a46) (ReplayFast.packedGroup 6 0x3d2371c6ff06b603d2349c0291da915fe2bf8ae68bc709ec5e04545a4fe240c0c0452583462d5a104c6e31539055e59b8d2f0a4a02445894149829617b40ab81490c461b6410486230bc5055e0ab81490a8a249c2cd86ab0c462b8c8534545901a1a4a0abc1491a6624ea0a4c2af0ebe18d42a286a515ee25cc8778b4505a605242d4815682931a945a282d321de2ddc0a4815799be30820a4c35910d22d440ab81491831151657b86290a891d7e3af8af70c521e523e0cb9915211d7e3af8a410c62427c23f475f9732294453b888b12111a4e3498b288dc72e64528468f901e134634e8818855f0abc2688be4855f13443fa862b0bf60abc089896c89db0f0c27645e38db21d7a268c4d10c521a3c56645ab82320bc42d58fa289a317ec11386e309a217ec31782af0bc6043c1dc891d220620423cac5e307720abc087891d173229e43af44d18c5e246c55b85e307720efc56184d10f821aa41f18af289a31b6c57084d11a1636ea371c5fb0dc617ec3178fd70f29204688691528f2b178c1e18a008ebf178c8a98b79055d1b8e31788268bc71a6c40886690cce32c22bfcb991509159e2968cb2855f0abc33386731afd134e06a870a8707134c56841c58dbe43ec00884991b821b9c0d485030b2a1bac37082a318120e3c0e280030d22144c34383830642005c2f1843b0816021c2e7860a8ac71ba472444a18c4212822a6c6290a9914062af857e88a703946e3440d90ba3564618430f861e0c921b7c18701fa2c1a17fc2d305aa269a113c5fb044e0bfc20689f319f60dbc50b440d881a3f5c2b18d5e881b2f945f98c1f06df158c229422785fe14ac42785010ace089c5d9840d13e6271431786bb0d361d7c37287a90f2a0dba2b3c84f081a27cc5008a2907861b8a280c84f05fe159c280440d85fe103442745678c523f5c67d89c68a03213c17f850113e623e45008a290232426c2b3886b0fd11406423894f17aa2fbc08c859b0c461402427c2ff17ca2fcc2b189c7109e0bfa423c62f1fad1a3e7eb89f28a8b3f5c4dc88f911162802229c52922a50dbe37f8359246a043c60b818102da05146d1835f171609dc7fc868f08a6355a113cceb0dfe1aec1138a23176a18345ca8847065e0b0c13b8d37109a0be460b84f506de1512423cb8b155e0dac19746938a4639a22facdbd0f81146e1b28c8885ff2bbc4d28acd0bea0bfc573851b15b614a4361880f0fc22bdc423885d15860ee471042ff8fea2bbc4d285f5159a220429586ff15ee0bfc5a48adb0a5a26543f78e710d260dc45c54a238dfe089c136c36b04da223a17fc9a50bea34cc17f8c5107862b6a413cadb0786148c51147f5923637a4566891b15de26942fa8af7152a2b6c5dd838885ff26942fa8d3305fd1b5605d8827073d14e61c7827c8a5714ac29c86330bf62e647eb898e88ff11fc3fa87c08a7314ac2fd89a50daa11fc319869b21c211fc2d7866919e114ae3198aef143e2a2c0ef8c3f0c662a2c5778a1f1aa617ec29585391bda127c15c8a4b0cca19b474087fc8a572f9454586330bf614ac5e24d5395de17ec427cbfd1aa6213a61fcc1f0a5230fa740c77f221514ae2958e80976f0f0c1df8bb694432bdc0f18a209d1f0d6c1264ca18d7204b426d91ca906f2bdc6508b76816b02d441b4e8d81924472349c6ff19d614e41524305833e0c12221c6930d1a110a69bcded1a6e35ea745c11d030d1f361ad838f1f6a061c08d87cc9d1300441c782fc825304a448e484f822e213a62dc4cf11523f941c08c5a9d0f0dac5604e8580aa00aa5b5cda716d5105e20d84169a331ee401584f51a3103d619780f49cd30464427c84f1cd21af2445c6ab1115252e310862b1295232608c88c91c390b1e31582c69d0703a41434abf894a458c55f4e81894a46ea712cfe71cc208948184129870204a2104cd330f8102d663782090169381e2998dec96a31bfc1264349a2720e3c1a44a95952a148c3348b5094bf3c7c703821b1e1d1e8652f87a09437188450d4e15a40a38526c2c8bb1b0933060218e24816f01fc03d80b70182330273fce250f95008e01080230b4939e626385949b0b1bdc0b68d849ceb05b403382828983130444a426d84da2e2a52fc2bf14bd2fee86e8146867f0b6419f42cf93fe17c45fd404b80960b3a52fc2b914bd27b631589ec9ce718b431489869ce30b0c1524e6f9ee604dc71b4e539ee604ec71b4e259c4a0192724d16d08f139161e090129c87131c23b4c2b8c4230aa720c8ad08f111a6234875e926f02b449b806897a702dc0344b97894a2e5a1b3cbd306cd202e34e880a929312a425289489c7f04c4613455d8aba1652547ca8f07122a2271cc745060e1692080c02b020203ec28a493794920c723fac6691bf1161e49b91270b0d0ed657e87f5076a2a0271ac3c31e8612aa717c349034243ca6d8c3bf175d309e6138db09c4b12e42ca4417882e165270ac6f708f611e439c80eb233933667c28478980743c47688cd91c5d2e6e83181391f15138e3b389bd18fe1e34271436196da2e6c1b08b3697c702ec05e864c97bb3af4601492d8c0613bc4964bd397a62f745fd47c58f8a2cfa5eec3bd07822f8a5e9c3bf07822f4a5becbdd16f937e634e8f9099db18ec614468b8d161a5c9614803900609f22a0c60d056215022a2c54507f11ade2968bb90752)) (q (ReplayFast.packedGroup 6 0x1b9c351851107c60ea48da802b0e0615424a2c5030a26230620383788ee7150c97d4619891a102c87444ad891a4912208cca7095903a630c8e3b0ee63c7409f900b082203a403647738c3238ec074919e8c33017430c47258e4a00ea074c8c11ffe03a43b948c19182402432c865d201e40342e58be2918303ac3b9ce3b0c33050c30c850920150da66648cc70df10cae04f8635128a0cac1b445d1857207842f88772830b061411985d08d3f23ac089899686c728d41b146538ca60a0a206c38306aa230420691508c7b1a7c31e4a318c0a179c833484fa49234442f1884f03e5178e2f181ee93c71a942dd86b1099e0f7c26286e7222e183c7bf483f8d3a20fa3cfc6a90f3e3e9a404c01b1011271e0f7849b1a5507b668881ec914b0f8c158472f9232048c394cca509371c1c24d458da5b60e7a16cc2d505b2264224dca1d15da2a220e1c49b138e00742c686df038643ec04241c3803a16344e3871d0e7a0a6c02d86e100521cac8ed80110e5e2b0424387290fb603740e18617225e062c12888a4938f1b7c0148c1110fb43ec008458d8dc223d403480bd01d644f459a40ab8dbe02ac2b58bdf10fa163249dc53512751f0e6a58b8a8b571f0c3bf85ab1f1108b62f582b903fa08b487f46398572077c130863914c5227e44f89cf0572297200bc01717a5270619486b306650c3e3448695061e3112100c28d043208024dbc6ef08f5269e45989958be21252003c1bf000e086481b498b9362470c50244918922061a4bec1770372216e4be885b1562077c52e497f995601aa40cc6fd03491f4632381b102ed1f3e538901d15a51f26029804d1c251e6e40c897e88d301ec040847688b718a423442db8b36188485182db0f9e1f443e4879b1bae195422d497383c226da4a7c37b002125263508d80928b12cc6b2487990f24004680493b8ad635ea1bccad7027e050c1bc493393c624d2493c0c925d5246e5e28bb71761240e0cb8ee2919f00645e1464d82da3a0c03645499de23cb2248c5491dc10c76248864c80cb0194056913306392126424925b050522b620c8d76913f0afc15d898691330d74467489186ba18d404f879c800300046408f02876728d401583b31c620432445c9491289084609687bd036a084243bc6df128d1ef635c87bc90d7227c065410d85c60432430c1b915611db63b684fa909f2ad48e448478d42267241fc69f0d422b4a41bc5f111ed20ce08c89fe904f355c103481983c60784518481183c641ba406cc7f0cea2dea155c6e10555138e34e84e28f832bdc0f187c08feb336425d47c195ee07944c5400b8d661a8c005831a8f7b0b8c62b47b59f62317a155c2df06d60d4c155479587022932371c8ad21891af637786f7074519ae297860f067d18fe08e893309f5183e08e83cf09f517b64158a688b670e0c3dc83d1023a13f22c3c3c1075d138e271866f0ce221dc2d944e78cde19c457d84e70bde20ca1d7c4a9075d16065f883c3180915fe03f807b05051506075847a89430264745447387820efc5c0440d8d2e3f9219fccdb1d910cf61ec8b3b17510cee004814a8137026c75c432b813e0d745b08541030508260ae90f282af148c8c340098bda002207ad171073900260a4835b0d76089c07a86a50012027c31a815710d21d7c4308af50411055e113814901ea00240ab880f0fc20d6c6758b610ebe043c08d832b07720f2c42e802b0efe2bdc6aa81e3246a07745a6824313810cae0a480f5044e00240ab880f1a9e042c245842916c2043c04f8fb519d61fcc19581591a4a20bc4ad823303ba10cc6aa8af68657353c085848b012217e4261882f12b602ec8c442bd88d611b457a8d068413341c0068d5680131aec00486ff01ea0524352822716ba1b8a07cc3e5228500362c080688013089c00481570772203c3f0885d0f822bda004c14901ea00341138d910236043c26784f7012242d4044866b06b61d7c352844f02de1a749008157101e20543c787f30e2e1034104857f106e0cac355833d0b36150c5728a41154e0b4423984a9094208d43de833f0c7e3734219833b01f2065415e8008881b1e3c0a4808906be140c104832b067a36a44488aa686570824355860e801b089c00683b9081a42940ab400d81ea133c0a4822709ee0244044835b0ebe1a9435d860306562c4489e800d00d210ec64190b707d10cae35d916b0292089c07a90b50d7a205438b80891b22043c407832b06b60824926833d0dde161c579400d8d121a543468b1100191d7e08e8ba8881b4804206460f974e2c12195caf70f6a0cac52b454181fa183a0abc6c30d7e1aac0ab442182c21082256c693169510867af860f1ef903d60a48227095a1aec07a8b61013e3ed407e860f01aa3b8419785411a9e1f8c2108d1c8cbf0d9441744ad81ea05240448bb30cbe188c256465f8292022457b90ef173229cc5568a56895b08242bf84ad0ebd11ce40787e110ba0ee440a87170fe6226432f86610852127c15a883f08e5160607591128a3f16040bb40f5829233ac37f82270d7603d404f86351f6a147c0d18795113a071c70882c3098d1e5604f8fb5034618d467590a90aa620bc5c582a91c85147e5b086ff1ae635ec259887b0c1a355c0ec8ef881eb089c07a85171bda12cc5ca851f0ebf2b6c5cc8a7683b30cbc6cc40f582921bfc1ad86bb03b2) (q (ReplayFast.packedGroup 6 0x40e37e86b10d9a1a8c0818a4f045e2ba41308b5d15ee2a8c2e88a3b1df221dc2f0809f21f602ba130c10322221bf435886cd045e282456a8ae915920f0c130851d15ce35ec2df8417198215cc8b9896084c30f0c37e86b10d9a28240818a4f0bba325c3fe826114ba0c045288ae686032764163426182aa10946f684b7094e2b9a081c6fd24160d6c1308bc500c20c047018303020637b473d84a915cd0c0e88885210a4e2b4c3128ae6820734841ad8e03178a018437e86a314ae3be458581ef147211bc71982b91bee395412b8103053e393a180c6b10d9a482c5e289e1158e0f4c56984a50a420ef47368197096d098637e920b06b64444351826113c20c041818d7b1bda15c44278573097e03b407388190f3a146c31b4303a41627841e984bb07422afc18185d520f10c0637e86b10d9a482c13089e107a62ae425e80610a420f0473687cb032e16fc1d78ae684c31bf490586b10d9a0d6c88886a316ba380c1308d7b1bda02ac2df857322e62dac672846f1615098637e920b06b6380c57b86a315ce0c041d08a571df207bc5618061095238cc13088108603348457b91110dfa1a8c5ae83010d621b3490590d1099e22a461d85cb08ca149c56144658706444469086fd0d462d7418085b306b6380c52b8ef91616235c0eb846513322c5c030879a897b27845624303a416113c1df89e109760f4c83c422d845a16dc178c6fd045f1ac452d422d8b3e12f41819111141208b42ee86fd0d4608bc54542ef8d5a1dd42e0422f8b32078c3fc822f0fd2291c3c381170ea20bbc5218b5d148908b688881df045a18b43b2910b05e219dc33985dd2222045c6fc8b208ecb1e0c3c68df5045a2cfa28dc2870a3609f2181c4bd141217742cf8303045e2ff408b8879185913a68a6830086571bf43518ef910ee21f2181d111167e16dc88885990ff21f7c3bb83031af615ac1958b45165e2c7441182648607444459b85990ff21f9c3db8b29022e14742748679107908be0fe82d30d5a16640f187f90fbe1fa43c487650f0e0c0c11781351eb51c0e01280190e06374a52ecd21071e24d49248c3922b60de252bce030e6d294637e86b10d9a37b420586068b3f167c57b45bf86b644446f68181032e03541bc459f8c7616dc3228a4f2222167c52890168b3f1bf431d85b70c8a293c35886cd2222167c6f681970b7e29460fe8a9c8b7f050c723459f95ce149c28e863b0b3e2b0c54e8adb0b7e02445664a4fa2222cac6f588189497492461c4a3d9e223c5c1f68f14945b11ac25d4945928a20a2511c9470975278e0748fe90436398a4e4c3c3239e13b24b7c96f02322ffa4e0c9c11f01211e34e8846938748d45b649a1947a2f64112821f1e0d265e6b08e5e932307f458a4961828604e470c494b983a25845a78b30926f05543e584fc925b045c31e48af8786416a177c2ef0cf238d243fc6af10fd1fde2fd86be8fab0c9c17e47c395f62d645e2469f8a4e14845fa41158d3e045408b88e08f5f1f547e446898486252c1668d9e87ab0f54680423b844a08ea084c1091aa112861ae84a088871a2422144b586ba12d21dac6a507691e4e3708be082a3064c0a844938762124c97e87f68d83011449b466b872e39c2313c64512590a9637f82a4872b010c73f4349872a0d222dfc5eb0b7d110e3408442876b1b7c1da4399878618f2122c36b111e288c5c59139048a0e647b745618d663e043f88bb90ac21b02312c6ff0d4a14b45dc8cef12260af41978a670d6d0eb616a8da10dba437c40e882d021e1a7c8ef83ac8c3b2d745e2461b8dfa14d43e1425f8992097c60a4565909a06922b0c571091a1e4a243c6df03862f2a22ac4290f65080601989c904011146316882c853b1a8445781df1ddd09962cf8aaa84c3188c2fb8e44846b189466b41959f7a32f42288b7a82eb133c335403d83ca166c31382d5046a1d447618b930f061df401e85650f5e477c13282610c3618742b080d302ea115414e8487032a471a2a0c8f500da2bac2a045e98bd21d424c6c6290be2078c7d885b48f0320943378b588cc347ec33040cf86662c3a045c0cf01161e024bcc1491119243e4878a4e92e723d47da46638cc642624b8c2ff21bd25ae08c863c92bb25c44ae8431129900be17990611cca418c76d902701d20fdc017494b848a41c24a2ca2d132225e40f289b08e0f1c1c50f8a8b03be2bba494c49b1fd5243e4b98b3c90930e0c656484586ca0a0a393c5750e4d20de47a849086db0d4c120836d069903f602480fd02f6047a1d6c1dd030b0d7404f8185169908ee06c823b00660eb2411cb430c762d12326c2290c9912be31481e3095e19cc63246f783c60afc3148c7514f5107e41b841f10461bdc314847e906f1c1c20fc8450c1a20dc44f86f703de0b241998fd30a46050c3e78e51083e3882422c89f10460b241999032906f227c41182c9066640cc818840f0c19208e2fd86f68f4320dc4b546f7859207bc3d0849b06663f4a288c98d144e270c24d8b01134514367b681371c5900be411802e81af1bdc37786bd01ae0e72280c501108a423219fc94b121e20b44944083928a10142dd86fd0242140c3f586f10dce1bbc35185110a1a144c20383a909323ee44cb911b067e278c0eb8329146a0c947cc81a91b822b744d0884924b62154041898e932f251420285bb0242) (ReplayFast.packedGroup 6 0x444437e86af0d9a18040818bc500c205c410b8e0c82e3149c2908ae7124a2b4a081cbc5109a2bac03687cb00d608a449b81890176006c4468ad3147a083c290810304323cd2082c0550dfa1abc3668601015644440fe8bc5042e04144268aeb00da1f2c0358229031202ec00d8a3d041e040c10c8f351e5e0fb479941058dfa1abc366860107ca1a8c08285c502e2133c28a83790fca07ac07fc80907ce133c08f801f01fe15446e98493038a2fe454c4171820a048c1bc4105842e1bf435786cd0c022f1488886a301aa1674091870d020a08c44a381ef0b2a16443a98019060208fc2e3817100c2191c6fe4231a2221bf435786cd042e167430086a302461c3409180d5178a171428983010e1604c439c82310d3e39aa118cbf51662301c34f83d4820b18045e2810509762e5c0308e0a820b1c341f286010a261a8c2c78f950262136c0828618842f043c454888c83fb015435786fd0d9a180405586a303fa085c40380ab0d46444402a86af0dfa1b3430081fd042e048c0f1823100da01ac11480b900323c5c098824c846302ac02a86a30d5e1bf4366860103fa085c0918c4716b1085e0f185dd126e22a408787e51aaa173c3b08e270462133c45487e51fca17148f58f9c83fb1abc37e86cd0c0217740308afb04f1074e0f185e510cd015617886fd0b76282402a4147880a13f2077cdfd02863c5a02ac2f10dfa16ec209911103a602ac09182890d621a8c3868ec500aa07bc4d092db0262009401384db020a051a02ac6a31a42444435881d3051202ac091870d1d8a035402a86fd05e216ec2ee807501de0ad41c7829f020e245c52f830303fa0cac10b83391e0a050c6fd41fd866a0b540fe8bff185220f40f181430bd107f616a81fd1c462cfa14fd11102461a8c358870d1d8a0a7c181832b066b2dd40fe847d16050cae1ee8aa2853f444409186a30d621c3476280d5107e0a7c1818af3065607f454d432b8dba2bcc0fe890b1a86086c22d4303860637fa14fc12322221bf435186b10e1a3b142dd829f0dba2d62077c39f01de456a14fc0d502460a7c6ff8d4312ce07f4491429f81aa048c205829e8607050c793429f8a26163c4a581431cd5074e055812303a60de210bce0104363c220e9c6fd05e2104c2dd40ef804a492410989a080ab444469081d306a602ac09182890dfa0bc42dd86b10d4601540778e29042e104c20283df07c226843818d25053e0d343df80d503461a2a14fc243020e3a1210bc3530dfa16ec358911107c20e7c71483531a4a2c941a7834d0d2e03540d192c281df02ac17886fd0b760a24690812300aa44440e986e10d460e3c68683030826102c1f0826704f603ba02ad1111a42074c37e85bb03de01541c7830280ab348437e81ef2222074c1a985bb0d621a8c714821700aa0d2c06a858d053e0c0e20989a0853f30dc14f875706f1015634a82e5082610141ef89a11ba6041c02a42178dfa44441a985bb069a0354209837883a7085c0e98b2b0e650a26055810f051213f4403428985e21bf420285ba845b08b445c40a3899e13f414485148143028405180750b79093609c8ee8845f0e0409183e91502133c5e4422d80320074431813082ff2024028810082073c9479383ed1e4102ae1168d212222040c117817f01560e3c126865f17550936690835b0d621bf4366920b1c060e3c2a281ef0b9e24ca055c6fd0d621b340bf832b240234840f7911106b613a41f2920b1c061a8c0d282b525b630dc126813115322c2c181801b066a02ac8688125030e041c63d88c706a102ae35883e52416380c36685dd0d460cf4267885721ea145416880aa866b47242388c8881570cd4055835107722014454810f131a2f1417687830e2e19942548c1e86a322f41bc4303986e1ac41f28a9925b61a8c366824d0262482c70185b32272472418185cd09ae0d42181c1ef05d2187403087071ad9093601384db11862a642e6417f8dfa1ac4366920b06b644443518ccf02fe093401280190b8a0c0c24388c309b10c0e00c8027004a34841ad8ccf0d621a8c37e86cd0b8a374c26f90fb241601ac924838f15821f6c2a88378849b1bf490589e106b61a8c1268303075e022431b8e8f160e47221d7c6fd241609340bf8d2106b627848888e03075e47141bc43af871e0d6c60b8c390a350c0e690838f0dfa27841ad91110d4635ec6f685711276213c8e48335097e0d943c980e704fa18da126c17f06b6333c37e920b0d621b3435181a50c360ad41d7830302b6093435385751a4a18da1d7c4110dfa482c4f08565034a0ad437e86b10d9a482c2ee83ae88231bf490589e102fe159461c8378860736f40f18c0d08c905fe37e835b1a4215140d28d212222035418186fd0d621b346de920b13c2177435182b5071e2134243861b060204c40ad91030a1e11941d784110ed605fa232c6a10bba078c5e28b9714a90ebe1d7813f028617ca1d7c3d31c663fbc030891a86071bf435885c50d990c060828b88845f08b41788103045e30a488886fd0d621b3450485dd0c52078c1808b231632045c1e189c90cf22632180c6fd0d621b345048bff0dfa1ac436685dd022e0b4c0f1898d1eb60f0c3c1878d17cd08be081822f05e109860b68490845f1bf435886cd0bba44443518a0910de08bc4ef8b39184a2fdc5b9862123a508be5ae8b7304f1))))) (q (q (q (ReplayFast.packedGroup 6 0x5b492b84d5030501560a18e1e807b0154055803d00e2444437e86b10d9a028c454811501fe03bc47588f1020a040c4f241058a420f047a54103a22203bc47182d311e201c437e86b10d9a028c45488eb022a18a4437810511dd03be03891110dfa1ac436680a3115204542ee810301de04244fd89ab13f234043c1877d0f1a044c4c086310ea9044e454911113560b4c4fc89fb0b32214c428844f0dfa1ac436685dd10ee27d436d8ccd05de07fc30383eb078a079c3da410981de040c03891110dfa1ac436680a3115204540848877022626c450283d523861484507886f13c9044e038887722221bf435886cd014622a408a83c113ca18a4437811305a6041450b4113935a1b6c26489af0a3a0e6a084d111143e04244a289b282130b4c51282d7131d041628e8cc521bd03be081807122221bf435886cd014622a408a920b13ca03bc29083c1198a26c41ea8a0510ee39cc8e940ef8dfa482c4f280ff00e2444435886cd014622a408a86a1135627e468086290f0e03bc43b8ce713e903be4fc81ef1302079451e819701dd040e07f807122221bf435886cd014622a408a85dd1e9632ec081920b13ca14844fc8d75128e2602081d1110dfa1ac43668071014622a408a80ff19763d2c2ee81030a3a0414739863c820b01d443b863502123d4c26488c9135d040e454813081ff01c488886fd0d621b3405188a9022a17741dc81550e1a03fc0818113020a04c64fd89ab13f234044a18782820b0414084411382fa220a084ca05135a35d416989831a2601d431a851d1ea6280a082c4c9119226c461a89b482071a8447188eb11e223cc16986ad0b3235d446f887711da1b6c12f40ff80e2444469086fd0d621b3405188a924160f941ec804d0036233c4f2811502aa1c3435183e70b8a0de406a85130a1e04c48ad80c50172086416581fd14461a7c735855911dd028e35886a30702048c40484cf012213dc1e88937248e08bc5f485c501fe1452038c6fd0d621b3488880710146149c4f289ed0206043c091840515fe06c4471895f11d9040e35886fd0d9a01c4051851d1402149c0a389e4814701c42bd86fd0d621b3435180a32416279425d84a9020624dc73d8105027a3d5a082c4bb0206133c6e48dcb13da043c53e85cc814701c437e86b10d9a44440518105021e048c117840515fe27b425389a912be27a2082c9ed094e23a44d48113198a469a051c0710dfa1ac43669111020a04240b880a3022a0f4c2dc8f4a82e3444435886fd0d9a01c420581048213102c11741058d62040c6e480a313da051c08781b1234e238a051c22f09fa028c78c87450459040e09181151ead01c603886fd0d621b342ee911102062fd44778b3713d6283c0898d010c5e1e0c3d4878d020a27941df8568820b1ac437e86cd11de044c68087830f1a1ea431786a10bba482c5088d5907722bfc08241038206299c5004103a222278409181151356279c4fc83d30b7218bc65c91a680e327cc37e86b10d9a177488889ed022e01c41cc89b080e323e470e87830f0a1e343db8a1f095619d4276403d80aa00f403891110dfa040c1ad86b10d9a1a8c50b8ceb1af637b42df84570ae6065c8b98ce51a0e178c31b8d251716146c07384ac820b111450141038d621b3450489e080e300f405586fd0d621b342ee805522221a8c038810321a222a41dc810f0c4a283c4ef8a130f2e2db2081c6fd0d621b342ee91110d462fd44d589f913fa35ec1698bd70ae622444c0407186b61bf435886cd22221a8c27080711af621bc2df884f106e15cc4f29173112214843838d2880e3286c35189af13be356c8e9403d81561bf435886cd0bba015488886a30af600f4504807113be286c17f8d5b236227e44fe89bb23a20eb44c040718dfa1ac43668a0900e21474500407180e2129c4f940718dfa27b4888920b0206045c03889b3143227bc16983c319a501c608b86b1222201c42af810509a61a9a082c117020a169c4c54105820a26a2081c6fd0d621b345048a00807b0154081803d13ca149c2bd86fd0d621b344f083d30b72279c25184bb096d00f6081835b00aa27942938a570af602ac37e91110d46277c77c92011ab625c4087889b10a227f44fc8853137600f44c0410386b601544f2852714ae15ec05586fd22221a8c08b810313be3be49008d5b12e1040e081811709c22794293911113520b4c2dc8cd2820b470c4f4410393ca149c37e86b10d9a177425183bd1a721f1c3cc83fc8157269402ac6fd22221a8c05580550d5e1b3430083e5020a040c0b8884d15d623d403687cb00d608a449b8189017602e405e801b003217140f58ae70742085c10c913f0212200c34c834104f9086654c8cf904b5042689f869905d20d040848b2d0ab223ea10bc4d70e862b0c2ac8587122107ae37e89030d9905c60b881eb124a201c10b806102e207ac4928e0d0a422b6a10bc6fd0d5e1b343008ac283fb1bf435786cd0c024444351830102621d4c05c80c70166163a0f5c1710d5e1bf4366860115ce2b0c03085271c1a22a440341718d5e0f9437e86cd0c021a8c3f283e70b9e05c45618ae700c2149c49a85f9095239ea0b8c5c503fa048a081d1110d5e0f9437e86cd0c021a8c5e28915020605c409187e50b8a07ac2938ae703fb193c1dd80fe83d7048c35187370aa2047c1dd8de882e3) (ReplayFast.packedGroup 6 0x36941eb895b003d02de50386f88073133c08084f900ea1a9401c88f5072602dc37c82fd010a0c2400840b78142000437387f10ba602da01cc10100ea047c050892501061a9401c867e816f1ae428480b71b3900e6625868d0dbe0c5c937832d0e8a43ec01c84768143020c304810100021ae403a84cf0d4a058c31a84f9149a04343f888430b4a075c0ea827f169a1fc435c84cf0d4a0ed41f485090192031c19280a10856496a086c101010613bc08641638202020c2778163021b01d426786e9087613ec023810c82c7040400086b9099e1a943f88e3909f5040635284cf0d72000408086e90fe205f404186350d6e24c484c84f70a1205c40b5807b11ea2da40b185cd112e215415788f7036228520b1c8f50c6a180c277885502c628aa0bec931031105ae26786b90002020c08086e90c6a1fc435b86a51262426427b85090e9605c403a8d9d064a05ac2d181d710120fa413e80c9017a031c3e682cc82d705ac067811b055e11720b8c6a51262006c08e80490b4a0abc17d8d9d064a11740b5ce870a71040604180010d7201d426786a502d6040400d801d0092312c70983172166169417d8d9d064a3a1c199410180021ae426786a502e21fc40be81010313445c17d85a4820300040b887f102d6040435c8d9d064a2ee404180750d4a1be41c5870082fb00040b886b90d4a24c20b8c075021a020c6ab410180ea0a1400084cf09ea28cc1d4849915020f5c08086e70dbe071454c827f055237040d48e788203133c35287f113a6225c080416b80ea0a1400086b9099e1a94096816b00a204340b4830707ae00ac0eb8b4d013905a636f90fb02d105ae267850909ed05a617e915b002104c60eb8c4a823f020c30640b78d920c92041c89b0a62133c7f290d10d72027404186e70d9a02dc04f8af4816f10143f740838002133c35286b921a214c47f2889b013a0c1c01e8fb9016e1ee40eb8b4d2132020c37784050d99020e03a86a5023e133c35c889b1f7243442988fe500020274183803d016e1ee40eb8b4d1b7a42643f881d50236274c0878f530df209fc62586c701ca48cc26080fd0d1216c40418ba702622b9c6488b6c82632e9c6de8501043a211c50f86e50bbe1e1c4df9235133d047e00086b90d4a434418387f1113614c42678fe500ea027408d803d0e9e033c66786ef039e075c0ea836304fe312c6ce82a301fa04bc19b409d8202047a000c0010262388404e413180020b8c2678531026222f427e412982d239f204ec09d025201d466782e105c6133c00084fb023a00ac5dc8e0309ee14241f2860909de058c25d8b7d022219148454163844e0ccc3f1409d80020b8c17082df013904a616f82e3000204a40b58bb9099e0abc27d811f07020124862860d056212ec5be907f1f763b940b9895c813b18d4633809d1b2200ac08f83b10215000617182e102e2000403d816282d304dc7cf400182e20b8c16f84cf000214b41be892505ba227408f400182e20b84171800102c70ea4015400185be0b84171800102c605c403a81e9199e047c262416380ea133c31a8849194e384a000c2e105c605c456f82df0d2a1ae403a84cf0a5e14c427a81870aee170c0b48001149a329c51a400185c20b8c0b88adf05be1a5435c807509ea061c2bb852f0a62133c2e1816903ba0ee425d82df1ace0abc5be8001067e2e9c0b14169974e0ee47098635145a0abc6b3816882e30ee417182e105be1a5435c8075099e0eec04e8051079e01343e481310a6228b40c38d6718060abc2bb85c30f1605a65be8001129a058e4b1895d0f65027603a84cf0c6a0274240804f1c25051e30683f88263133c7f24113814e1c02086c8f51d0601a2084c227109a2df425d8e7d027a3d62067c02b199e047a050c38d061d007e00f80a11c41007e00f90d1003201ac35280cf0666044a00fc12d05c6009c00c801f004a01d426786a50202042408683b309f214c419980cf036a23f41a2824e8213009478c86350f2102860a3853312ca1ae426d812d080604c40a3841b082a10749248101077205a40b8810d02c6154c2ba85370a2e068c084812d05c6006401286b901760dc41928ebf041a0a840508477052e179c30f886503322a3a084c10d0aa615d429b85330a2e068c05f810d02c60514096817d1766062423b861f10ca246424d89bd021106260728c27189217ec48c8511093633820bec02500ea18d404b8e1282e304c409681470836107429b85170202440c61385fb16b60b3c6158dc50f41051e080812d118104c6080810d0d72136c09684030346249429789551941040626d812d05c6007c01286b9020204c41f18407080a051c1be8d0502e21bfc09183cd0aba4924152822706e20c9414b849b0bce394c7fb4171820210140a38d0507c6033e09682e3004a1ae40678992828f04040968131080a101c1f18147092a22cc2f88054828f04b401e85e700a904c61388101a492009c00c801f004a1ae40358b3b093a040424c81310dc21ba437581c515324bf45608791157904c609682e30d4a136c62d85cd003201ac02a82b10ac200f44ca89e50bde283c47881b3139d01565a0813900a9044e26d82e30f7a0bf417d410995b22d8c2288a74820b48241d14103807a0cba07fc645056501c63e580ab00e2446a077c2a71bd609fa055c2610245028e05d928480e3)) (q (ReplayFast.packedGroup 6 0x2400080708013020c032800900ea008403e84cf0c7e01a40268001010a0cc40a5837b14de412c0a18e58810b133c00484f70752133c03a807d0c7e046c0048ceb005613dc0108bab0e890196267800909ee046c03a807d0c7e01940428ceb000d021626783a909ed01965e383a9000d002603e8bab00ca046c02684cf00ea01f431f8009010a23740034085809a0084296800916fa12ec1f286450c160444277908a8013008429684bb00020084026807500fa133c31f806909ea052c00480b11789019627a8075004201f4267863f00d2021402680010d4a01941bd913d162202cc05b406589ea14b403a802100fa133c31f8069009a000405080650c6a12ec05bc75d01630cbc0a34065810a01f46f784f50a5a01d401084cf0c7e01a408d804d00021a9405784bb00ca02dc05887bb16bd02de65b85a080cb008429684f500fa37bc057804d0002089c03240b1800201d426786a50d6a20d417481cd18a902be04f87f51a9d028627a852d00ea008403e84cf0c7e01a4042804d00021a94198814b14de411472c8bcf07e2412425a82f5091a141c2818885052a042a034c06901c6060a042c04d00fa008400084cf0dc2021429684f501420cc40a58a6f161902860428def12e61cb428586df02de142428190fb0e821c3c3eb810b02a20bd43a38731085a10da042ccf30dbe1a1c37090fb002244fc140837b162233fc28a870f0a1607140588dc103261cac3848912809b008400084cf0d4a14c401e804d0dc21b9c348837b10b2124c008404da1a2226c00084cf0d620ea408d807500fa18fc01086a5009a048406780071696075c5a6866280fb133c352807d0106047408d817b010a1ac48688af5075201340158b4b0dde04c2042c0830236047403e80210002133c352808501421ad42d080b721920bf441a80f705d207344e5875d16ca02bc0a340b780ea0004041817b010a01f408e811b0142168405b814b018e03e43708a6f1b1503e603e8083023a046c2d086b502f6000426786a5106a03dc17481cd04e903de03e811d01f1031e8a2837b068620d205bc0a70d7a2112050c08300421f2c05080af010a000406a8021018e02da057cbb9010a020c0bd811b0042000403a8739097602bc892882f040e0d9408940c780420284305808507f102de3228b9e815f03b425d86350fe9028604184f5010a000401080d50c0613bc5cd408580020cba041c4cf09f60ea45b084cf09f6008425083d680e311740a48494809b01d4103802113c1008e197906080430f8c0108001004601340048065822219141978a30809b008461780011aba2fcc2fd80910be900be94082868047008c0108001066238840a581110c8a30cc20285df20cd008e0008021029630ba010ce210a5e000401e80178d62101419486d2800f00ac8a18fec8003133c0008083000e005c048852f1c420f2401086df218a00441f186df0d7244dc0118403064212640d490bd0af237b4199402380a61ae409681690616019200bc6a5099e1ae40008007002e020c017802280731b8436082fc805f13bc30482290875008e3498bfa802f005c010c6a50d72001c26790dd003f41b40f9401780be1b7c00382f3099e0f941f390fb1532005c5dc84fb09ee37048a285091c7a08a48d0870f0e820bf439d850b0612121407b80af0e3a02141378d8f0e5603743bd40179532133c003906d0dd201d41eb801f002e11a42bf891f05f9007e267800720da0f5c54c86df21f6017c179801f1b8200842ec850904521c3c3a0870d05fa1cec07980790612066c24280af0e3a0214137846d1b1e1cac8b2877a8043133c37086b900ea13e428a817f025a01c40b4401f899e001c83686e70a5a0df44928e79013a0a8c154882e800f000435c84cf0d4a007c003802100f6008c18b8698800f007c003804d1c420f24267860f098a046c01c80830d721a94015802f18de445c19986e9193e0bf2017c4cf000e01343078e210792131408d802b003e00e429780910106000435c80750d4a02dc2018cfd080a0f8420084071f3202840eb8333164e217c44480c724b6114c2f3802e818f09fc70485e70a0236fc50940b78072020c00086b90a26276a050c6e102d20044524919e809b001c023c4c50a5e133c27b8fe5013900e600384c5003e000401c87f10046001c04886b9099e1a94325817503ae223c023815b076e0f1c4508575159d011e26786a50d7200e400f80010fe2008c003864b02ea075c44781d51c42210c29780910dc6011c1928a33217a0dcc58383e11bda054a023c6a500721ae40038001099e007c3f880230c9605d40eb888f03aa04bc0cf8def07c23494065837101fd00e6003852f01221ae403a84cf0dd21b9c36f828509f213dc7f290f1013a004408d8c7d06e60dc443591cb233e05a200fc3e3000f133c08084fb0142020c00084cf0d4a2bac0038d5705f5001e050811f003e2bac2db808300ea00040808d67124a1ae426786a507ca001c31a8481050a00e417e87bd1b4900e603a8635050a1ae46ab838b19c63692003c22707ae013425d82b116fa04246e890151fea40fc0038ee4803f047c05080830002040426786a5003e1ba431a8b9109f613e41eb804706660ac47a08e65026a14247c5401f8202364403a82850142000404186b9099e1a9401c828711ea013405b86e71722) (q (ReplayFast.packedGroup 6 0x15603f881f00a9015e060840b1b063e64231844f011e326a015c13707d604d42008035033a102c69580c11b06089406c80630e3e1c4c38d8723206a16dc02b81530d021a1437a86ed0de602041ef813f06d206d4073804901a606ac6e18d47074e0a3410081bf002a0bcc078895700560e1413381db058209448aa41b59a5603046c186f50d461bcc1438c9b083e126c295844f011d034e0608d8301b208940d58d47051a08041798957070a0b04069825114a6326a0d5c683150e009445e419d8d4631cc30283e3026f1a8c09b860d18e606746ed41378d4606ac306813683571a8c3068c7282a7054c20490771b32030437a86ed0d4649f20a9c15303561a8c83e41ab98e6376c1f1819d8dea1bb43798195038a0754028813f06d1054e0a9909118e6067425981950356376c85e81c4835731cc09bc509026e33a20cec6ed212236ac0608d830dea06741cf83870d4a2e3485e84091b6e06541de8473170906760d586ed0b22054e09a80c10dea1bcc0da828701ce054c24684c282a706ac32281350d460fac30280c118e6360c6958dab1bc2379406c822500660a3c0ce848902a506d609a86a30c0a1c1c69541ab818242446c18c73026a34ac11280d91b5642f401a86f50dda1a8c1cf81ab0e3e1c4c2268251083d06ae03181430a0606d201ac03518c600fc6274135839a04d209dc0c10446088462c41358276406c09a413b826a1bd437686a50de6102c2048c731bb606ac1b48c3901f604ec67441ab826a102c20489cc828f1e440f74135835641dc0ca80c10dea1bcc24681d918e6360c02b81c501b206d40f7869304a20fa42db85030a123784674819b026a175c6a3821f028e12146e19051092e0a0a0a3c28d028e208409841358d0219f437a86ed0de6176c8ba813506d1076635182b0835706ac0e68d8c83ab1a942008804839b014c06086f50d4a1bcc0f7869303e60f6c236802e8357077435181ef18ba06ac83e8d98838f087c1468205035906ae61e80c11ad2094435186a5045606ac5ad871b0cb61c8c2fd8a1d13fe0f0c3a489f10fba23dc04f8c8e838b0fec1f98db6836b36d41fa8dda806b00d40198d1e833f0f0c27141858d461e8a060c18501821a8c8024185830a030437686a30d4a0f8c28485130b221ec40cb8dda830b06d40cf8185018219f43428321071e401a0dac0c10b9e067c0da830d038a33a437a86ed0de604dc0998c7324660da20e2c6a3114a03020dac0c10d4622946cc419f81820f8c351860d056207620cbc6a31149061606086a307c6183415883331b31030635186050181030e35189c681831a8c2f380c10d4619140888de4818317ec3228de501822c9469580c302d618ec57b81e3001d05ae31d8c2c818717ec3228de5018605366768c24818717ec5928d2b04661a943228de517ba1bcc19d8077101e1f843f98a2110ba426c21983b917d610a40838478818317ec3228de518860ad46b180c1186233b430886a517ba17ec19d8077101e20543f0871721362fac0a680c30cc1053630885fb0c2a0cec03b880f0fc216bc0ee885d07721fcc5058263151a2aec57840c38b560532060c63b185a17ec621816a81031a1437a86a30d4a01fc04080c10186000c6468b7f1886358c6e186491932379430b88d511b222fc57b88a3118a233435482d5030906564f287c31585064e4e0853a831f166c0ca41898bb22d820b5c16b06750616264875a817f05841b68def017d034e069825d058105fe1648fd282d718a40b5417d8d3636f43b4417b977e2792080c25902021fec766417583de24a20b5c69b02d505c61ad836f1f6905ae933807682d30c1c72041679be2349205bc0b700ed04763fc88cb0239021686f86790ffd01de0b3807717720ee4492810f000217ec3fb866d0cd202145458dd70fd21e1c00082ed148102160b3807717720ee4492810f0fee19b433386690bf60214577862d16f5021631690de80ef059c000808500ed059e2fd86c30a462b6c5fe87f70cce2d6450041639402020e5ac8ada80ef307c0418a8480731a4401c8d1a80df01dc037415b80ee063a0a9c077085d005603b801482a301dc3d3414780ee132a098c077229104be9658a61057e263a096c3bb0139047e79b813d1cad04765ac81e3231d03be6ec80ee82271b2c481410d8e9e14c401e83288217078c4574109981e2b845068b590cde19cc21e410184b2095412b8fd281ff05b41ac884d04521af414340f99066268a07bc1b917e9038e2478c00819f027c60b40c7821e061205bc80f0d3631e2059c1230d4a3e72058c161175501e65fa811715cd01de03c807711a239dc46d40a18a6a00f204bc537007902162fd85290d85020e04182510e0d020e2fd863108fd01f665f8caf0cb2332a03dc371179901c64e18ae680d3013416e8635177214b401080690726117c0e3858e80d300040108009009a0b74492806900e215cc0b3852d00ea0eec1c1807b0bfe10343ae8097177211b40a58a6f066233fc8258e5907ee4122038c04d177211b4296858e80d30004038804d0c6a01d435284770b12052c03440718dc2253a034c04d0c6a11dc00482dd07762ee42968021000224342c88ddf1e7a1b9c643804d070618d40108001099e1a94424800706f629bc31386b521ba04c2026c04d00421f4c004800100cb2ee4038404d924a) (ReplayFast.packedGroup 6 0x33c5c5813b01aa04145578ceb0282123c25c80e28283381c06a413b81aa033c0828b8b155e33ac6b984b90962038e03d832e819f035406780e3027605042048d7282831b7c8df8e88827733ac4898d7b0ae619aa071c2c3058a33ac1ad814104ee060c09d8ded01c635ea09dc53301a9041629f803c81ab02841ad8e0301aa055c0498195019e33ac37f832f02ce2e2c082854500f6115c6ab813b056218341138855184e30bc4f885d91b61059e06a835b1c0609dc6ab81bc82af2abc17e82770281035600480a1019e0d6c37f822707a6060c2928e03056218341b38baf20b203541888545061a055c1828b8b09ae11040b341578dfe09b40ab41e78d422072058c0b1021107862fd86210db21f1204dc09f00ea18d401782870136492451741db87a234620ecc6350281075e4b4810883ab1a8418a41698c6a1502063c751246a077406340d99c362484163848905220362027c6d9009d00ae015816883a300ac24941cd805622420e5c02b0579071e01585cc838b00ac1c541bd8056341a0dbc02b16b9038601580e0836b00ac4ef41ad805622d20d5c02b0b51067601582fa832f00ac7dc419180563be20c2c02b1f3505ce0158bbc82af00ac36b41538056162a0a4c02b1b49051e01587ba828300ac434413d8056075a09dc02b04f504de01590dc826b00ac37c412d80561a62092c949234e243a083d1a7161103f60f8889481f3221c3e74049809203f45b3402d805a2cfa078cca316e1036e59f8707146d036670d81b7032204c2067c02b0dfe0d6431a8035019e3be404f8bab16a2112455a81f31c25034e35986ce81870d7470140c18c52023e2f88033057e20ea045c6290ee10206365843a80ff17c437b407d8a4e0652031c36b01120be45c5835705be223c5358349020e0574122861280af0d5c7a44055894a0652029c3c10329013e3108084808b04b48684035805622c2019c1e3133500c60f08b1e805b17ec01682f30d56052435f880f0efe340c4b6402d85e60524577402b80561bcc37a802d03de01140f981cb1ce900b6018802d0056030437a86a30de600cc211841d084e05b4143847b0186126c22c8184806700cc09f802d0056030437a86a30de6349c24d816d050d00ce01586f50d4a02ac37980c10dea00cc143802d0d461ca2018c02d0056030437a86a30d4a1bcc11488f5106e0a1c397402d8d4a00b401a8806805b00b401586f50d4a1bcc41b8541055d00b6352802b0dea1bb43798031006a00b466185fb06d210942ca8156806300ac3528423084e00c401a81228063030437686f30dea00c201ac6a500561bd4130403382da00aa018ccaf197e19741b4402d8d4a048a015c0350056030435180550b6e013c029803318b2353469a8c711ade464c38c802d07d636b43068d82805b0304352832300c6345401680312492049465740338d46014c02780550b6e00d401580c10dea1bcc01981ef249209443c8801b037a015c638807d1a7e0a3481b91f123261de438c82c1070a01fc1f58dad0c1a373a03ec0c118e21bcc37a81ef0f2206f400d8251249216dc37686a50cba02040458385011e018c018812506d2172c03e408f8e321c7c8c98713206e0b041458d308117020435186f301821bd40f78791037a006c92485b700fe1c648c99037066603a2040c6a307d618346d7407f8d4a018c01881251881015e02a802b0101014e02a8035005601fc02980570d4a087c525813d1951014e060803500aa1a8c69a813b200a360a027c0350056030404781cb03e6014c027808b01a635e462c8d351ae232bc09d83f11b0606540a0840f1af9034e045808f039607cc0278055006a00ac35180d30456087c69f8ca91a8e18340a086590b96103c6ee40d38056022c02a803500af31ac629813b00ad022e04792750056072c0f98053009e00b40f7825100aa00d406980810de611ec2db86a30d4a036469f8c951b6632fc2dc83eb038e022c179816f12f203e206cc65d0cb203646db85cb1b71036606d871b0e4600ec64d85cb1939034e0608d7918b2322c6b8872501b5023e02a80c10066023c0cb8d82811f03040198d15006a34d40df8c59005631c4351807f00aa16dc30683eb06461c648c982030b9640ea019c055005600cc040cc6b0cba015e32c8c730b9631da019c055006a00ac0198d3f0cba19646a385cb1a9100ce02a86a3006a01fc02b80330b6e00ac81c875923261c8c38c81ad07d636b43068dcf036a036c4738db680af00ac691865d0cb2015c695407f80fe0204627821f1a1d02061128aa880ff030462c8d15043634d202bc5cb1a59015601586a30bce18146e780c11b0619643228de4806b00ac06086f50d461bcc0fc80350c0a179c6378c731b06373c02a80571a5609fc112849b1312261c32c879e80af030437a86f30392051a02ac25103de03046c18d2b04a6358a01ac055006a00ac2e785d71b9e19646f24055806a03042e78d82806b030401a802b1af219542eb8d86806b00ac32b865d0bae3752015c02b07c600d2015c1d9005500d6808802b826e102424681370056102c6ed402b8056067409b83eb02a604d4060840b0802360c6958035044a036403187190e36464c39190391a8e01546b1823b2566015c6f286171b8501561568d2b0182360c37a86f303a20154073828719362e3c11c81731a11)))) (q (q (ReplayFast.packedGroup 6 0x4c26781e100ee277405b4077821e03c408281711e89011e02b810f008e00040b8801301b60ac40734047800e011a02bc89b124a00040b880130d72133c26284fb040a05e41dc807701e205340b58153045e024c02b81050dba190c2a680990f5a1f643fe819501b2017c0af882b149a28d4096859716f502663f0885d01b5024e0d8815c80ef02dc26784fb0772004c262820503ca35043f4878705d619cc4ee40698bce1814015c32f02e9001e0038089005601a4003863680571b840154069800e035202bc007017d00ae0de841f000f036c00381310086015c03b816102b20514009802b181620bc03481808057001c02b83430262010c03b816102b21b845e383750d72024c0218635013e20bc0158e43124e1dca049c131008601a4009800702c205140c040578262010c03480570f7e08cc12080130262010c0038161018e024c06d8159028a2f1c34e88390b361a7445584290296131c0fb4057800e058402b8093899204ea02bc00702c2004c02b80db0d3a188c7e44057816e001c1a382d102c20514009869d0f52036c175883903ba2d340a540079756026400980db0b36031c02b8007040202dc11980930eee1b6c0f3409986ae15f2003c1310086031c02b8bc7000e02dc1f280db03f20444057814a812708d40a5405786ae060c0988043178e0d5c04c809300ae0884058821f019502c60988043178e026402b822101260d5c0d480b106ee040c2ff405780ae042410d8006816302c47cc41318262052c0a080130d3a06840d1817d0432002411181eb08a9068e098814101b6052c21880130db6052c34e87b3001207aa0d0c161028a04c400980db001206060a5813b03d60932098c357013e2eac0c38009013e18d409840af8db21904132402f812218d464980af06ba00bc3af81f2805f06b437e80910c6a324c057809f06ba0b94121802f039e2d5471789270bf2302c6a7906909e62d8208fc1810c0a179c08f81d9022219146f34181802607a40ab81f900c6074c05b411f80c6004c0fc81f1105202da081c21b0445039e2cd80bf01af133405b4081816e02fc0a581371ae9018e6cd806301010296087839f06b223fc15c811e810302840ed407b83b6045401e82fd044e0202031c10f00f6010c37f835b0302068460b859301ce35ec299853520a2035c0318103037a11bc0528019049d040e60b88f51aad035e1ad86ff065e0be48bf80d680f7043c281835b0dfe01ec1cf8c171bda0d6c0c081a30dfe115c63081bd103600640738913007a3d5411b407b982e37b407386ff08ae33ac03d81031225093e112824e81cb018471640d7874604d4072827701ad04ce0998f8684a717742f38ec70d66094c4d985f11671094e2f585df136100b635c802c849f0864071424d89920b6a0cac3ff032909161f8819480c301840ca423f8bee065211dc3ef032908e61fa8194846314840ca422f89520652116c3f7032908ae28c8194844f17f40ca42258a86448a084c5570211088e2ad8108844315b4084421f8ade042210ec56b021105860b0810884371374084421989ae042210bc6df021102be04880ae80731a1c01c42118dd6295a04ec051013908061ab8200834306842c6420d8d6222b2104c69d08b5081e314854a840b17bc0ca416793a22acc5ce8b530ede2e8a09bc3bf0329007e09b801e82bf057c0f281668407128c0ca420185ce0822009c013185d04960098124820f004c08341ff802625d20bac01302e907f6009845c83f3004c61941f18026126a0f5c0130b0107a60098bec83c3004c3c541db80262462088c0130221062e0098a6e82fb004c2c24171802643da0b5c01310e5059e0098a6c82bf004c565415d8026241a0abc0131455054e0098a82829b004c43a414b80262fc20a0c013184504ee0098c04820b004c52c40f1802628fa06dc01315ee036c2c28b59185d036e0098a2681ab004c1318c2e819733d406540c7802630aa05fc013152502de0098af880ef0d147b1405782be0422019c16b029900b637082df0259009e153821316562d52012c0250032009c1084013802601dc40780330e2a30b2009c013006600b2009c13b006630b402b8043183e004c0a08033016d015e0198aef185a04ec2fd80d501b6018c5b84013806630b43108aef0276004c03b906b01e2203a009c57b00662bbc09d85fb020a2cfc06d8013101e1dfc3c7814b013e031c5b8816100ae02fc385414b844e04ea05fc727017d050601981e082771aec20f813b029600cc0828141016f04246168621016d05060a58077102e1e94407878f0efe00cc5d08aef247e031c1af89d516e104ee0a58077101e00cc5f9817c81b306e406c41058066287a076c91d021102be4ad863506aa1b845a682430b6604146a7815301da02ba082c3cb03b500ce19d810500ee203c0198cfb09a104c60ae8420820b0cec03b8af70db21a3a071c555021103766d4810881ab2bbc5458639143d033e1de81948153033c374835b01aa0a1c0b680cf0dd20d6c06a827f24de1b9c12883850e560bf438e805b051a47ac0c5839f01ba1c24054813081ab033c1ad80d5013e05b417e838f19a1035637486e11c262ad40c140cf819e019c36f86e70dc20d6c1cf816d02e1033e17e86df10fa0e3c0c5872b25761c22021c6ff01aa033c0b68da7182e0e54021873e819f) (ReplayFast.packedGroup 6 0x10e2538bac801b001c1ad86fd07460034021804b00022f02021c0070102010c37e8049000234ec2ee803d06b60e8c048800d09760e74151816f070a140c28480951ebe01a445b90cf00b605ec032405b81d2016c25d89e3132e01cc14d815b03750246040804901fd020600386fd06b60e741d182a32252001c024800d06b61bf41d180d1000e00041e9804d007a14d428180810b7201840488aa114fd0256003803d01271424382400d800e025c00386fd000201f469d85dd036a00f41ad883700f60e741d182a306be013461b82cb25b632d418c800d028a043c2ec85c916da14242818aa119ba0914032409187a63f8471680610b7102060f78fe120a6147c82b407d8142001a03dc0070dfa02a40c84077847e20c200bc62900a6139c00b4047800e0004091894702d2011a026c007007a14d404b8ae7045e013203ac6e905fa364c47a912d01d61fd2026c9a5000e00f404b8061009a000428b8aef15b6014c3148071832a24e43d6404d800e025c0264069800246da032c00718361b2c094405780c2089c73e404d840a089c4ce4045800e004400086fd038a051c024804d008a089c0524045800e00440a3800102463ddc022804c80a301841138e0e809b001c000803d00221e4c7bb80491a7a145c08a804d05b2014447588e119a6014c47840518dba00046d081b1130a09ac038404d96da06c44724049812e001a022c1ef0fa233da008c007012e001c37586e11a7a0124008800102460112024c0070dfa213436a806c808f0004022c07b0e1900460038d3d0d0e10d400881c30dd602a470181ef008a1d0424684291532492c55e4011800e085c375803d15d6140c3a0873b0852151c3eb80111f2e2ad492580a903da2af2022c43b0e5a08ec3984035800e17747678226805703dc5c6402180aa3ac200bc22b00a60814406401386b604d2006c35b012900263c881c91b3d001e063817d01b6004c34e87670f1a166c05b87f902ad000e10c821d02c20422000c003002e0ac400680010012001c3f28d90801b000c01a8012800f001c00b80030002002403a800d124a14b437f8047072a209a006c003001a005c11781408003000c00b80010c1a00aa003c003000e015c00940078772003400b82450006127c010800700020cc426784f703160dec8268e590c0624fc1f288b70a090086000800300c900360108003001a07f40018013177200d61dc80568043013401080350c6a11ac0348d90806b000c026800d0f2a008400980170002133c03b8bb909ee3644087887b0e7245cc03480b7006a18a402840358006005c01a807d0fda01241c880450fc501f61cb860d0fc501a60878003002600040b880bf00d219bc06b4077804201342368003001a005c0008077124a06ac404832f189a024a03bc00d000607fa006c04d0042000c00b8001001201f400681cb08da44b439c835b030e45cc2ec81f11c99003600180810012133c415801700022ee46c8800d0e7245cc03b408188d611bc2308bb91b22046c00b87390dde000c0038001099e322411280e30532433489e81a480fb000c004841e809b008400b84bb00fa000c0268925021e005c040801280fb008400b8003097624041f2811e80d305c409280b680af0e2406d40519e8a07840834047802e159a010c021008b000c00b860c804704dc83d40218006000401140178042000c00083e300d1000e44d800321a21f4c29880010d62000c01e84cf07063f9400b8329021a01ac17e87eb0dde065c3038c930b8a071c2e780b3228600241bd82c90ec629948258fdf00fa05da00bc0010df60432001c531007a000400b8e2080030114469804500ae011c868809d00a214c401e8001099e02442ee80031a0a225c63482c9113e1914019897d1fb902460228001012228e40238531007a2ac405786fb133a0adc8688f010d723e0402b809d00a2133c164872b01620262057c045008e14c401e809110c22b9a048c045008e14c401e8001015e0244164889f12fa07bc7ed4091808e434400080af0a6200f404881ef02aa25f43884091899e000402b804721a2027402880af011201145b78531007a043c04c88970c0e0244319897d129102be02b804721a2027435c86fb1f0202bc058c897082e181a057c001008e14c437d81ef21a23c0402b8051099e0264383871081331ae40574045899e011c868853100ae014402285970006166c04c8af680071ae42ee80030d9a1b9c057c12d075228d204cc0450cee015c087804700020bb43c1878d0b3643441dc92010f8216d2022c0450002015c02390d10772027404c8089154a18a4383880a8133015c02390d1099e00041dc809d021e02c441286290132058406582050bbe0f8c6ad80ae819735d42d6844712f502c6267800100ae011c298803d21a2014402281ef0592043c35c809d104a026410b80dd04463e0c1d591ad02e604f4048846708be13c43228607033219ec03e898481331b6c86883b90002133c3148099040a177c1f180af93ba262204cc69d0f5d011602390d10a621ae437d8f81008a105c3f740458002011c29886fb03de015c022811b21a21ae47c081550bba01441dc803d021e133c04884eb059202644408c990872133442540998796024451a814903a22af2049c1f1056218347f5407783e207bc158860d1cdd011e0008057008e)) (q (ReplayFast.packedGroup 6 0xde004812301ea00140298f3b1176069a004c003008e0444004800101c6177401b8af317fe30a40f1878109ca416a01bc04f0002044c28e8adb095e2ff2004c0470012013420580e28013011c004811101ce41946ca80a104a2000c24f86550ca2418c00080dd009e1bbc02d80e90536020c31d81fb0226104c20284a710e239840ee826904e6409476c89b7006e2f543a48acc81072bcc5ac8c28808f0024027802116360432004c0030012031c06c80a501321bbc06880210002011c15f822f012e02cc0268053045608f40669054808f002406c80a5018e026406880010042000c8188d6b0456020a004c0ff0bba00245798095000630a415f86291ad61eaa004c0ff0c0e000c004841308162a5c026804f0b06044a004cc6f01b61bc43778009008d044e57384af183d011e0f78707008d044605280d8816327ac15f80b0821f05ec25d804c819b2a5c0668e2480b71bc4637800f00b631b400440cf819e080c5fa410d845e0132055c22f1115020e0418bfc80571bc40554005800a00aa017c00502cd001e017800681a7034c00340fd800a03f201cc005007104260028e8c820f001440941058226001a081c87f000d0406002812e81ff1fac00340fb800a4a7a07cc20d000d002e005800681ef00141b040f5800a1252078cd3b000d03be495800681db001442d40e7800a3b7a071cecf000d037620c800681b7321400340d98e9a001a06bc537000d0356363800681a31bec00340cb8d66001a063c6af000d02fe29e8006816f001449e40b5800a273a059c005171902c60028b82815f00145c340a9800a0dfa053c005156d0296300800681430014164409d8d96001a04cc6d1000d025e0028ba0812b00145d240918d8a001a045c2770269021e00288b2810300144d3407d800a0ca203dc00d12a501a6003853700c10196682800680c70034488405b800a02d4077405783220f4a028c3e900023d7a026c0511cbe050c0268c1a80a3014482f8139027e3e1c79f80fb00023b82028c0070a6e1f2c79f813f02660136284905e8093018401a8e64808f0014097817e8007011c67d8003142e26940458a1e808b00140f78707025e0b2468b400f800a07bc383812f05923f62001ca1f009227cc00786db1ab62694001804c801f001c02489f3143e01144498a25001e24bc500400f800a001c0228893144a287c02489f30c5e28a434e81930bba003a022ca1f009201144d24049943e01244d2404d809a23e2007c00f031d0136023862f078625aa024c00513ae01240d788f8809318a402480070df606dc4e28001153e2802024ca170002280467d8770808b27cc022804780022802022c1370c5e24b201ecbf500a62fd457380790462334a011c06100fd00860008bf515ce307c02982050492416a00bcaeb0f9603b2009c2270c560082008c00700c2014470286cb1c1900365fe800d17ea004436d81628023075c003400d800a06cc5c64005800e004c00680110002025c01180050f9e0d6403d86350246223400b4023800e003404b804d03c60016003800d044e0044000807d17ea08bc002803d0d9601840118ff5011a38da011c007001a089c008800100fa2fd41178005064e00f43658a4b249208a402b87391c7d004e003800d0022000403e8bf5000a00f4365804d00262f440f185f1012e08bc25d805704523fd2009c007012e001c00680130be20044000807d17ea129c01e80050d9612ec1e9802280270044025400d800e0044000807d13f2004c04b800c8027001c0008045022a00444fc862900fa013437e81b500f626ec009882c808b001c04b80070022000403e8bf513f218a40268f4513761bf400681b5008306c44754013809a000407c4011809a004408b80070ce619c40268f23007900460268117008201f402380070c3e00f400286cb00221bf40098633161636140224047800e001401e86cb0022187c7bb4041800e00f428b80850099005e0038005007a1b2c3268050801b001c002803d0d96000425d83d302f616e4102907a800b001c00286fd0419001600389510002012402d8005002e2802002c007001a0134024806312a20014020805b0896177400081231e7e0154034805300ca35d446f804711d101a6003895100c600140248041001a00040918f3f00aa016c4f38047001a0004091804d03de221c7864065800e013401e851700a60a4c4e24063800e016c0248951001a013401e851700020aac47c8a011372014c6c4405b800e012402d8087141d016e0068049036223c2025c00117f90126006804d0092078c02d804d0092078c025404f810e001a025c0070002013401e851717fa013c6164049800e012c4a8800d0002048c78682290091012e000800d009a2234025866f0239016e000888c80970004006804d16b22232020c063001a013400089f6800b001c04380070dfa1ce400280f516660d6465a80a6800b001c25d804108da1ce402587d5128e00142fc80a7001a0004467884102ca091c02d4005800e003425d804100961f544a3845f08da1ce4064848f0496001465a805b801a00044678841024e07d443681011211012e8968041800e1ce425d800d0dfa012c07584c30192016c1d180f5008234f202dc3591c29010600380eb0986122c25d80410ac6251c65a404b800e0034000803d0a12069a024c0611c09) (q (ReplayFast.packedGroup 6 0x67c5f540158286004e00980d70009004e00b800500060054004800b00fe30a2002c00900060014337811d17e50016002801f022e0022002c0230006001400480170d42004c14e8a8b06ba2f94008801d0c6a027c06280fb0ca5008e0048b590005007e00480170006008c0254015802a040a000c00112dd007600a81cc802300540c8400780022ffa002c0010036001c001801d111a048c07a8005002100760008007046201ea003c0150002007400d800d002e00240018595093e001c0f1801b0bba014c840401d8036177400480170006078c00e800117ea08bc060401d80a6416a00bc0030002005400d85dd012e005c059800b003a014c052801f036e00ba00fc0010036025c059801d00a602940058009016e04643c0401d8002025c314801b0bba00240f185b50fd21e1c8d780b2802f000404b801b0bba02cc00b80530012417400140178002006c2ee80b3001600240528003021602ba005c025012e009400e800b035e00240018017004a25b417985b717e6006c00f82530c8a00cc0138dbd03a9009e00a81910bc21cf200bc02515160404050801b000616dc00481df03de007c0778143002d005600a801a804b0024257800280130024001401f8c0e006a004caef0036007c00480a5008a1c1c1048af28013009c02980a7003e002400d800d0bba003c3838a41040e08b4012402780022b6a00fc01b004e02945798629003e177434e8af70db218ec40040278002009c0298ada804f00043148adb0036005400685dd00c208c401380c30422015c736402780022b6c0918807198a2032012c23f00ee378c0184021814a006a00fc2bf014d006e000801f0036045c0598065037201e200fc065003d006e00d80a7003606e40328ae6803f2b9c0dc80a68037006c03280030f0200760dc8c1e8037000c3c0809680330214338867319a9005e2098e2a800b0414002401581aa0012006c09d0009002e03e800480130aec15f8976800b013c0024007801a2562002c007002a002c0048005017e0294091808700b600d46cb4005800e00540048517002e17740008123010e03d400880610c5201e4117801d0009005e00380150092021a003c01b0102006400b80150016001c065831f05c60c6c00480730e0a250466e85cf0fc608e411d8657009a03f47284019802e00640038c13001100662eb800a802f002406b800b000e002400c84bb01461ce400b80a90242007c1058b1b09fe001c0c285ed012a022200fc0090016006405187390152001c2848fd48033001c00a82fd0016002400c80d30de2007c01085091f9a3f54171854f020e00048e440218626067200cc019002a024c00440198016005400c801f89fe002200cc0090b8a173c048804d000e0bf4065819701c200640c8817b006e1d8a00cc22f0131005e25d80a30e7206d405440158016005c00f8009002a23d445d806d0f9602e43b64015803e23d40048019127e22ec04687cb009a229c00a8f3b1e5a033c04180b080330064003401f800e002405f80a5003300ac06940178012035c07a8019093e005c02e80090a2e0814314801d0c5202cc5fa8063011e010200ec05300e100660268001045e2b9c5fa8079008e03d2005c0070012000406b800b00320bdc03380ad01d62f8c3de804d1dc208bc03c85488033008400380191c0a002406b82f30a12140c57e8e171cc6397402c80f3033604ac24291ab003a2c6c051831d1ca201bc733401d8042002406b8503003d0066003800b0002009461c401580f212ec00c804d022e010a005c0210012140c27f850901ae001c221802d004e007400590bb0029007637380f8802b001c179805107d200741d2806b1cb6385c7318e05007e01640cd80f302561cd400a81bf038203a46378e4a804f001c01c8e2d001625fa010c00300d2002200fcaa10041002e00380c90212002a003c0070037142400440198976458c02640078012035c027802915ce001c4d782d3007a283a003c04f005200640038009117605b4426806d045201ac3e580bb0172006c3b6820f00f23b5a003c007004e0064004801f014200dc0c48d4e806f02841ae825105fa01340048061006e01243828e17029e01640c680df1cb6173c2e580e900e6120c14d81510e4200ec0458df2803f001c026804f0052006400f809b00c2394402a80b0807b000401e401f83de05dc0724007809e00a401380c70032002424f84bb16361ce40468075013218d404f895b1756226400384d5003d02660f781770a19025631a8904810712ec0864029837200a2015c16d00562d1a014c029000202ca014c00901ae1384014403780121bc40488e03009100a600c804f001208bc0268075011a12ec014809100921f8c10280b480531c140c88a4b01da1432013c00901ae006402780290976013404180e9165637ac6a28027012900a60018019006e026410a8213019200a41f4409985fa002404c8191013e18d4048885f0d26430204cc0a10c0e10fa04ac04d045e03dc282408380aa043c117899117b500de0048037084e181a01bc16d003200dc5a380f0806f47a40044019800200da00bc009017e23d43e5806d117601ac0468017017202f400c801d009a3eac43680ab0ee611d201bc0370103035c004405b81023d0201bc04f006d011e02986290c7900de004803700f208bc026808d034d) (ReplayFast.packedGroup 1 0xa00840058009002a30a40038003000218a400c40038012005461480070026017c00d800d0c52000c00781e30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36264 : (runProg 6 (evenMask 217) (s36264,get4 s36264 0) p36264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h99 h107 h110 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s36264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,Z7582,(R u1 Z4 1)⟩,⟨Z938,(R (R (R Z5156 u63 63) u84 84) u127 127),Z938,Z938⟩,⟨(R u99 Z1845 99),(R Z5784 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2700,Z6736,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4312 u63 63) u90 90) u127 127),Z7837,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5294 u117 117),Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6880,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5423,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2219 107),Z6272,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7062,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5063 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1604 u127 127),Z5598,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u16 Z2463 16),Z6524,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3566,Z7244,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,Z7641,(R u65 Z29 65)⟩,⟨Z977,(R (R Z5183 u84 84) u117 117),Z977,Z977⟩,⟨Z1861,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1861,Z1861⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6769 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z294,Z4404,Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5330 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2036 56),Z6104,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6900,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4958,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,(R Z5467 u114 114),Z1391,Z1391⟩,⟨(R u12 Z2257 12),Z6380,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3372,Z7099,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u80 80),(R (R (R Z5642 u63 63) u114 114) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2547 121),Z6578,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7288,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4096,Z7728,(R u65 Z62 65)⟩,⟨Z1051,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1051,Z1051⟩,⟨Z1899,Z5942,Z1899,Z1899⟩,⟨(R u56 Z2831 56),Z6814,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4588 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1203,(R (R Z5359 u90 90) u117 117),Z1203,Z1203⟩,⟨(R Z2080 u120 120),Z6152,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6957,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4989,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1484,(R Z5499 u117 117),Z1484,Z1484⟩,⟨(R Z2294 u76 76),Z6432,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3445,(R Z7135 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5111 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R (R Z5692 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2637 u35 35),Z6664,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3707,Z7495,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4196,(R Z7761 u28 28),(R u12 Z161 12)⟩,⟨(R Z1098 u30 30),(R (R Z5246 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1953,Z5996,Z1953,Z1953⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6844 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4905 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7022,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z635,(R Z5036 u114 114),Z635,Z635⟩,⟨Z1554,(R Z5538 u117 117),Z1554,Z1554⟩,⟨Z2403,Z6484,Z2403,Z2403⟩,⟨Z3509,Z7176,Z3509,Z3509⟩⟩,⟨⟨Z877,(R Z5133 u84 84),Z877,Z877⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5739 u114 114) u117 117),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨Z2668,Z6702,Z2668,Z2668⟩,⟨Z3776,(R Z7523 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R Z7592 u28 28),(R u1 Z11 1)⟩,⟨Z954,(R (R Z5168 u84 84) u117 117),Z954,Z954⟩,⟨(R u99 Z1849 99),(R Z5819 u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6742,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z264,Z4328,Z7846,Z264⟩,⟨Z1129,(R Z5301 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6056,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4936 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6286,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3320,Z7083,Z3320,Z3320⟩⟩,⟨⟨Z705,(R Z5068 u84 84),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5613 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6532,Z2488,Z2488⟩,⟨Z3572,(R Z7253 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,Z7654,(R u65 Z33 65)⟩,⟨Z986,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z986,Z986⟩,⟨Z1871,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1871,Z1871⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6794,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z298,(R (R Z4465 u63 63) u127 127),Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z5340 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2047 56),Z6118,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3020 57),Z6911,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4968,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5472 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2261 12),Z6392,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3382,Z7112,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z5091 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2576,Z6592,Z2576,Z2576⟩,⟨Z3632,(R Z7333 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R Z7736 u28 28),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5214,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),Z5960,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6818,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4660 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),Z6164,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3116,Z6978,Z3116,Z3116⟩⟩,⟨⟨Z609,Z5005,Z609,Z609⟩,⟨Z1495,Z5509,Z1495,Z1495⟩,⟨Z2313,Z6446,Z2313,Z2313⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z840 65),(R Z5116 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,(R (R Z5701 u63 63) u127 127),Z1740,Z1740⟩,⟨Z2644,Z6675,Z2644,Z2644⟩,⟨Z3713,Z7499,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4216,Z7770,(R (R Z190 u67 67) u84 84)⟩,⟨Z1103,(R (R Z5257 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1960,Z6008,Z1960,Z1960⟩,⟨(R u57 Z2939 57),Z6850,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4910 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1282 u90 90),(R (R Z5403 u90 90) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2159 u46 46),Z6226,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3197 126),Z7039,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z649,(R (R Z5043 u114 114) u117 117),Z649,Z649⟩,⟨(R Z1579 u63 63),(R Z5562 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6494 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3519,Z7203,Z3519,Z3519⟩⟩,⟨⟨Z885,(R Z5140 u84 84),Z885,Z885⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5745,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 Z2672 56),Z6713,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3783,(R Z7528 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z7599,(R u1 Z16 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5173 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1853 99),(R Z5828 u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2723,Z6750,Z2723,Z2723⟩⟩,⟨⟨Z271,(R Z4348 u114 114),Z271,Z271⟩,⟨(R u7 Z1139 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6068,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),(R Z6891 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z446,(R Z4942 u90 90),Z446,Z446⟩,⟨Z1377,(R Z5450 u117 117),Z1377,Z1377⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6352,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3324,Z7087,Z3324,Z3324⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5073 u84 84) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1639,(R Z5628 u117 117),Z1639,Z1639⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6549 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3593,Z7266,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4060 u90 90),(R Z7693 u28 28),(R u1 Z37 1)⟩,⟨(R Z996 u28 28),(R Z5196 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1879,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1879,Z1879⟩,⟨(R u62 Z2790 62),Z6801,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4488,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R (R Z5346 u90 90) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z6128,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6920,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4975 u117 117),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5488 u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2271 107),Z6402,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3388,Z7122,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5096 u84 84) u114 114),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5662 u63 63) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2584,Z6608,Z2584,Z2584⟩,⟨Z3658,(R Z7357 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4149 u84 84),(R Z7742 u28 28),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5221 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1925,Z5976,Z1925,Z1925⟩,⟨(R u56 Z2881 56),(R Z6829 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1235,(R Z5375 u90 90),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6180,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3120,Z6988,Z3120,Z3120⟩⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨Z1499,(R Z5515 u114 114),Z1499,Z1499⟩,⟨(R Z2320 u46 46),(R Z6455 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3473,Z7160,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z849 65),(R Z5122 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,(R Z5711 u114 114),Z1756,Z1756⟩,⟨(R u99 Z2651 99),Z6683,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3738,Z7510,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,(R Z4240 u117 117),Z7785,Z194⟩,⟨Z1110,(R Z5271 u114 114),Z1110,Z1110⟩,⟨Z1969,Z6020,Z1969,Z1969⟩,⟨(R u57 Z2943 57),Z6869,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,(R (R Z4915 u84 84) u114 114),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5408 u90 90) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2166,Z6244,Z2166,Z2166⟩,⟨(R u126 Z3203 126),Z7044,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u16 Z653 16),(R Z5052 u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1584,(R (R (R Z5576 u63 63) u114 114) u127 127),Z1584,Z1584⟩,⟨(R u107 Z2432 107),Z6502,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,Z7211,Z3531,Z3531⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5146 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1831,(R (R Z5752 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u56 Z2679 56),Z6720,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3801,Z7553,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7630,(R u65 Z21 65)⟩,⟨Z971,(R (R Z5178 u84 84) u114 114),Z971,Z971⟩,⟨Z1857,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1857,Z1857⟩,⟨Z2740,Z6756,Z2740,Z2740⟩⟩,⟨⟨Z290,Z4380,Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5320 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6092,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2964 121),Z6896,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z459,(R Z4950 u90 90),Z459,Z459⟩,⟨Z1386,Z5459,Z1386,Z1386⟩,⟨Z2253,Z6360,Z2253,Z2253⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5080 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1653 u80 80),(R Z5634 u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2509 57),(R Z6562 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,Z7280,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,Z7719,(R u1 Z41 1)⟩,⟨Z1044,(R (R Z5202 u90 90) u114 114),Z1044,Z1044⟩,⟨Z1894,Z5902,Z1894,Z1894⟩,⟨Z2825,Z6807,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),Z4528,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1195 56),(R Z5352 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2074,Z6139,Z2074,Z2074⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6928,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4983,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1461,(R Z5494 u114 114),Z1461,Z1461⟩,⟨Z2279,(R Z6412 u28 28),Z2279,Z2279⟩,⟨Z3427,(R Z7128 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1712,(R Z5683 u117 117),Z1712,Z1712⟩,⟨Z2620,Z6626,Z2620,Z2620⟩,⟨Z3675,Z7386,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4164 u84 84),(R Z7746 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,Z5233,Z1083,Z1083⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R u56 Z2888 56),(R Z6839 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4716 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5380 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6195 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6997 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z628,(R (R Z5020 u63 63) u127 127),Z628,Z628⟩,⟨(R u126 Z1541 126),(R (R Z5520 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u110 110),Z6470,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3500,Z7165,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z856 65),(R Z5127 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u114 114),(R Z5732 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u99 Z2659 99),Z6692,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3759,Z7518,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4260 u90 90),Z7808,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5288 u117 117),Z1119,Z1119⟩,⟨(R Z1975 u110 110),Z6028,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2947 57),Z6873,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1358,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1358,Z1358⟩,⟨(R Z2185 u110 110),(R Z6255 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7054,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5058 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,(R (R Z5586 u63 63) u127 127),Z1600,Z1600⟩,⟨(R Z2451 u127 127),Z6514,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,Z7227,Z3547,Z3547⟩⟩,⟨⟨Z917,(R (R Z5151 u84 84) u114 114),Z917,Z917⟩,⟨Z1837,(R (R Z5775 u114 114) u117 117),Z1837,Z1837⟩,⟨(R u56 Z2683 56),Z6731,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3809,Z7563,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,Z7584,(R u1 Z5 1)⟩,⟨Z940,(R Z5165 u84 84),Z940,Z940⟩,⟨(R u99 Z1846 99),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6737,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z247,Z4313,Z7838,Z247⟩,⟨Z1126,Z5296,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6046,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6881,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4931 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5425 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6276,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3317,Z7063,Z3317,Z3317⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5065 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1605 u127 127),Z5601,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u16 Z2472 16),Z6526,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3568,(R Z7249 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R Z7646 u28 28),(R u65 Z30 65)⟩,⟨Z980,(R Z5185 u84 84),Z980,Z980⟩,⟨Z1862,(R (R Z5852 u63 63) u127 127),Z1862,Z1862⟩,⟨(R u62 Z2777 62),Z6773,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z295,(R Z4408 u117 117),Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z5335 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z6108,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6903,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4960 u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1392,Z5468,Z1392,Z1392⟩,⟨(R u12 Z2258 12),Z6382,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3373,Z7101,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5086 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u80 80),(R Z5643 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2548 121),Z6580,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7314,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u114 114),Z7729,(R u65 Z63 65)⟩,⟨Z1054,Z5208,Z1054,Z1054⟩,⟨Z1902,Z5947,Z1902,Z1902⟩,⟨Z2837,Z6815,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z326 71),Z4624,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1210,Z1210⟩,⟨(R Z2081 u120 120),Z6154,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6965,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),(R (R Z4990 u63 63) u127 127),(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨Z1485,(R (R Z5502 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2295,Z6436,Z2295,Z2295⟩,⟨Z3446,(R Z7136 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R Z5113 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5696 u114 114),Z1729,Z1729⟩,⟨Z2640,Z6666,Z2640,Z2640⟩,⟨Z3708,Z7496,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,Z4200,(R Z7764 u28 28),Z164⟩,⟨(R Z1100 u30 30),Z5250,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6845 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4906 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R (R Z5397 u90 90) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,Z6216,Z2145,Z2145⟩,⟨(R u62 Z3181 62),Z7023,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z644,Z5040,Z644,Z644⟩,⟨Z1574,Z5549,Z1574,Z1574⟩,⟨(R Z2423 u43 43),Z6486,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,(R Z7178 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z879,(R Z5136 u84 84),Z879,Z879⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5741 u114 114),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2669,Z6708,Z2669,Z2669⟩,⟨Z3778,(R Z7525 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R Z7593 u28 28),(R u1 Z12 1)⟩,⟨Z958,(R Z5170 u84 84),Z958,Z958⟩,⟨(R u99 Z1850 99),(R (R Z5822 u63 63) u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6743,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z268,Z4332,Z7848,Z268⟩,⟨(R u7 Z1132 7),(R (R (R Z5302 u63 63) u114 114) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z6058,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4937 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R (R Z5430 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u107 Z2225 107),Z6288,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5069 u84 84) u117 117),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1633,Z5615,Z1633,Z1633⟩,⟨Z2497,(R Z6536 u28 28),Z2497,Z2497⟩,⟨Z3574,(R Z7255 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3881,Z7674,(R (R u65 Z34 65) u67 67)⟩,⟨Z989,(R (R (R Z5192 u63 63) u84 84) u127 127),Z989,Z989⟩,⟨Z1873,(R (R Z5858 u114 114) u117 117),Z1873,Z1873⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6795,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4467 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5341 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z6120,Z2052,Z2052⟩,⟨(R u57 Z3022 57),Z6913,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4969,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5484 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2262 12),Z6394,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3384,Z7114,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u80 80),(R Z5092 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5652 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2579,Z6594,Z2579,Z2579⟩,⟨Z3635,Z7337,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u84 84),(R Z7737 u28 28),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R Z5216 u114 114),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),Z5964,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6819 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4676 u114 114),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5371 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6166,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3117,Z6980,Z3117,Z3117⟩⟩,⟨⟨Z615,(R Z5008 u117 117),Z615,Z615⟩,⟨Z1496,Z5510,Z1496,Z1496⟩,⟨(R Z2316 u46 46),Z6448,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3469,Z7148,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),(R Z5119 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5703 u117 117),Z1743,Z1743⟩,⟨(R u99 Z2645 99),Z6676,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3715,(R Z7502 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4221,Z7782,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1105,(R Z5264 u117 117),Z1105,Z1105⟩,⟨Z1962,Z6010,Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z6857,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4911 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5404 u90 90) u114 114) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2160,Z6228,Z2160,Z2160⟩,⟨(R u126 Z3199 126),Z7041,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z650,(R Z5045 u114 114),Z650,Z650⟩,⟨Z1580,(R (R Z5565 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u107 Z2428 107),(R Z6495 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,Z7204,Z3521,Z3521⟩⟩,⟨⟨Z887,(R Z5141 u84 84),Z887,Z887⟩,⟨Z1818,(R (R Z5746 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u56 Z2673 56),Z6715,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3784,(R Z7529 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,Z7619,(R u1 Z17 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5174 u84 84) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1854 99),Z5830,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2731,Z6751,Z2731,Z2731⟩⟩,⟨⟨Z287,(R Z4356 u117 117),Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6080,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4944 u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1378,(R (R Z5453 u63 63) u127 127),Z1378,Z1378⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6356,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5075 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,Z5630,Z1641,Z1641⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6552 u28 28),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3595,Z7270,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4064,(R Z7695 u28 28),(R u1 Z38 1)⟩,⟨Z1023,(R Z5198 u90 90),Z1023,Z1023⟩,⟨Z1885,(R (R Z5868 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u62 Z2792 62),Z6802,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4492 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R Z5347 u90 90),Z1177,Z1177⟩,⟨Z2067,(R Z6130 u28 28),Z2067,Z2067⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4977,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5489,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2273 107),Z6404,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z774 16),(R Z5097 u84 84),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5668 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2585,Z6610,Z2585,Z2585⟩,⟨Z3663,(R Z7358 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4151 u84 84),(R Z7743 u28 28),(R u65 Z71 65)⟩,⟨Z1077,Z5222,Z1077,Z1077⟩,⟨Z1928,Z5978,Z1928,Z1928⟩,⟨(R u56 Z2882 56),Z6833,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5376 u90 90) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3121,Z6990,Z3121,Z3121⟩⟩,⟨⟨Z623,(R Z5015 u114 114),Z623,Z623⟩,⟨(R u126 Z1530 126),Z5516,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,(R Z6456 u28 28),Z2336,Z2336⟩,⟨Z3488,Z7161,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5123 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1759 u114 114),Z5715,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u99 Z2655 99),Z6684,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3739,(R Z7512 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4245,Z7796,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5273 u117 117),Z1114,Z1114⟩,⟨(R Z1971 u110 110),Z6022,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2944 57),Z6870,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4916 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨Z2171,Z6245,Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z7047,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 Z654 16),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1585,(R Z5577 u117 117),Z1585,Z1585⟩,⟨(R u107 Z2434 107),Z6504,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,Z7213,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1833,(R (R Z5767 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2680,(R Z6721 u28 28),Z2680,Z2680⟩,⟨Z3803,Z7555,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7633 u28 28),(R u65 Z22 65)⟩,⟨Z973,(R (R (R Z5179 u84 84) u114 114) u117 117),Z973,Z973⟩,⟨Z1858,(R (R Z5837 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2741,Z6758,Z2741,Z2741⟩⟩,⟨⟨Z291,Z4392,Z291,Z291⟩,⟨(R u7 Z1148 7),(R (R Z5321 u90 90) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6094,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6897,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z473,(R (R (R Z4951 u63 63) u90 90) u127 127),Z473,Z473⟩,⟨Z1388,(R Z5460 u117 117),Z1388,Z1388⟩,⟨Z2254,(R Z6364 u28 28),Z2254,Z2254⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5081 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R (R Z5637 u63 63) u127 127),Z1654,Z1654⟩,⟨(R u57 Z2512 57),(R Z6564 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7281,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4076,Z7721,(R u1 Z42 1)⟩,⟨Z1046,(R Z5203 u90 90),Z1046,Z1046⟩,⟨Z1895,Z5910,Z1895,Z1895⟩,⟨(R u56 Z2826 56),(R Z6808 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4532 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1197 56),(R Z5353 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2077 u120 120),Z6140,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3071,(R Z6949 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z555 12),(R Z4985 u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1469 u30 30),(R (R Z5495 u114 114) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2280,Z6416,Z2280,Z2280⟩,⟨Z3428,(R Z7129 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u16 Z782 16),(R Z5105 u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1718,Z5685,Z1718,Z1718⟩,⟨Z2626,Z6628,Z2626,Z2626⟩,⟨Z3677,Z7390,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4168 u84 84) u114 114),(R Z7755 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1086,Z5239,Z1086,Z1086⟩,⟨(R Z1945 u46 46),Z5988,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2891 56),(R Z6840 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1253 57),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6196 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6999 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z629,(R Z5032 u117 117),Z629,Z629⟩,⟨(R u126 Z1542 126),Z5524,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u110 110),Z6472,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3501,Z7167,Z3501,Z3501⟩⟩,⟨⟨Z859,(R Z5128 u84 84),Z859,Z859⟩,⟨(R Z1763 u114 114),Z5733,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2661,Z6694,Z2661,Z2661⟩,⟨Z3762,Z7520,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4276 u90 90),Z7810,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5290,Z1121,Z1121⟩,⟨(R Z1976 u110 110),Z6030,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2948 57),Z6874,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4921 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,Z5418,Z1359,Z1359⟩,⟨(R Z2187 u110 110),(R Z6256 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3302 126),Z7055,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z683,(R Z5059 u84 84),Z683,Z683⟩,⟨(R Z1601 u127 127),Z5588,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,⟨Z3550,Z7232,Z3550,Z3550⟩⟩,⟨⟨Z921,(R Z5152 u84 84),Z921,Z921⟩,⟨Z1838,(R Z5777 u114 114),Z1838,Z1838⟩,⟨(R u56 Z2684 56),Z6732,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3823,Z7564,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,Z7586,(R u1 Z6 1)⟩,⟨Z942,(R (R Z5166 u84 84) u114 114),Z942,Z942⟩,⟨(R u99 Z1847 99),(R (R Z5788 u63 63) u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6738 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z259,Z4316,Z7844,Z259⟩,⟨Z1127,(R (R Z5297 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z6048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z6884,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨(R u107 Z2222 107),Z6280,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3318,Z7064,Z3318,Z3318⟩⟩,⟨⟨(R Z703 u110 110),(R Z5066 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R Z5602 u114 114),Z1606,Z1606⟩,⟨(R (R Z2475 u46 46) u64 64),Z6528,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3569,(R Z7251 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R Z7648 u28 28),(R u65 Z31 65)⟩,⟨Z982,(R (R (R Z5186 u63 63) u84 84) u127 127),Z982,Z982⟩,⟨Z1863,(R (R Z5853 u114 114) u117 117),Z1863,Z1863⟩,⟨(R u62 Z2780 62),Z6775,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z296,Z4416,Z296,Z296⟩,⟨(R u71 Z1165 71),(R (R Z5336 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2042 56),Z6114,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6905,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4962 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1393,(R Z5469 u117 117),Z1393,Z1393⟩,⟨Z2259,Z6384,Z2259,Z2259⟩,⟨Z3375,Z7102,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,(R (R Z5646 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R Z2556 u114 114) u117 117),Z6584,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3619,(R Z7322 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4105 u117 117),(R Z7733 u28 28),(R u65 Z64 65)⟩,⟨Z1060,Z5211,Z1060,Z1060⟩,⟨Z1908,Z5956,Z1908,Z1908⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6816,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5363 u90 90),Z1222,Z1222⟩,⟨(R Z2082 u120 120),Z6155,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3114,(R Z6972 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z599,Z4995,Z599,Z599⟩,⟨Z1487,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1487,Z1487⟩,⟨Z2308,Z6440,Z2308,Z2308⟩,⟨Z3447,Z7139,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1734,(R (R (R Z5697 u63 63) u114 114) u127 127),Z1734,Z1734⟩,⟨(R u99 Z2642 99),Z6668,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3710,Z7497,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4208,(R Z7765 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6846 u28 28),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4907 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z5399 u90 90) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7029,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z646,(R (R Z5041 u63 63) u127 127),Z646,Z646⟩,⟨(R Z1577 u63 63),(R (R Z5550 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2425 u63 63),Z6488,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3515,Z7182,Z3515,Z3515⟩⟩,⟨⟨Z882,(R (R (R Z5137 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2670,Z6710,Z2670,Z2670⟩,⟨Z3780,(R Z7526 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R Z7595 u28 28),(R u1 Z13 1)⟩,⟨Z961,(R (R (R Z5171 u63 63) u84 84) u127 127),Z961,Z961⟩,⟨(R u99 Z1851 99),(R (R Z5824 u114 114) u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6744,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z269,Z4340,Z7849,Z269⟩,⟨(R u7 Z1135 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6060,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2958 121),Z6889,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z436,(R Z4939 u90 90),Z436,Z436⟩,⟨Z1375,(R (R Z5442 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6292,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3322,(R Z7085 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5071 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1634,(R (R Z5616 u63 63) u127 127),Z1634,Z1634⟩,⟨(R Z2501 u110 110),(R Z6538 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3589,(R Z7256 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3914,(R Z7688 u28 28),Z35⟩,⟨(R Z992 u28 28),(R Z5193 u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1876,(R (R (R (R Z5859 u63 63) u114 114) u117 117) u127 127),Z1876,Z1876⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6796 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4476,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5342 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z6124,Z2057,Z2057⟩,⟨(R u57 Z3033 57),Z6918,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4971,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5486,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2269 107),Z6398,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3385,(R Z7118 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z5094 u84 84),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R u65 Z1694 65),Z5653,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6596,Z2581,Z2581⟩,⟨Z3653,Z7347,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4128 u84 84) u90 90),(R Z7739 u28 28),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5218 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1923 u117 117),Z5968,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6823,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4680 u114 114) u117 117),Z334,Z334⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6168,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3118,(R Z6982 u28 28),Z3118,Z3118⟩⟩,⟨⟨Z618,Z5010,Z618,Z618⟩,⟨Z1497,Z5511,Z1497,Z1497⟩,⟨(R Z2318 u46 46),Z6450,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3471,Z7158,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z845 65),(R Z5120 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1749,Z1749⟩,⟨(R u99 Z2647 99),Z6680,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3733,Z7506,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4224,Z7783,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1106,Z5266,Z1106,Z1106⟩,⟨Z1963,Z6012,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6859,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4913 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5406 u90 90) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),Z6232,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3200 126),Z7042,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z651,(R (R (R Z5046 u63 63) u114 114) u127 127),Z651,Z651⟩,⟨Z1581,(R (R Z5571 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2429,(R Z6496 u28 28),Z2429,Z2429⟩,⟨Z3522,(R Z7205 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5142 u84 84) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,(R Z5748 u117 117),Z1829,Z1829⟩,⟨(R u56 Z2677 56),Z6717,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3787,Z7533,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,Z7625,(R u1 Z18 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5176 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1855,(R (R Z5831 u63 63) u127 127),Z1855,Z1855⟩,⟨Z2732,Z6753,Z2732,Z2732⟩⟩,⟨⟨Z288,Z4369,Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5313 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6082,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4946 u90 90) u114 114),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1379,Z5457,Z1379,Z1379⟩,⟨(R u107 Z2238 107),Z6358,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3333,Z7090,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5076 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R (R Z5631 u63 63) u127 127),Z1643,Z1643⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6555 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3596,Z7278,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4068,Z7699,(R u1 Z39 1)⟩,⟨Z1032,(R Z5200 u90 90),Z1032,Z1032⟩,⟨Z1888,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2818 126),Z6803,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4516,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5348 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2069,(R Z6132 u28 28),Z2069,Z2069⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6926,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4978 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1447,(R Z5490 u117 117),Z1447,Z1447⟩,⟨(R u107 Z2274 107),Z6406,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3424,Z7124,Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R (R Z5098 u84 84) u117 117),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5670,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2586,Z6614,Z2586,Z2586⟩,⟨Z3666,Z7364,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z87,(R Z4152 u84 84),(R Z7744 u28 28),Z87⟩,⟨Z1079,Z5227,Z1079,Z1079⟩,⟨Z1931,Z5980,Z1931,Z1931⟩,⟨(R u56 Z2884 56),Z6835,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4696 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R Z5377 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3123,(R Z6993 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z625,(R Z5017 u117 117),Z625,Z625⟩,⟨(R u126 Z1535 126),(R Z5517 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u110 110),Z6460,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3489,Z7162,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z853 65),(R Z5125 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,(R (R Z5716 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u99 Z2656 99),Z6686,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3754,Z7516,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,Z7804,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5275,Z1116,Z1116⟩,⟨(R Z1972 u110 110),Z6024,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2945 57),Z6871,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4917 u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R (R Z5413 u90 90) u117 117),Z1352,Z1352⟩,⟨Z2177,Z6248,Z2177,Z2177⟩,⟨(R u126 Z3206 126),Z7049,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R (R Z5056 u63 63) u127 127),Z657,Z657⟩,⟨Z1590,(R (R Z5580 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u107 Z2438 107),Z6510,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,(R Z7217 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5149 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1834,(R (R Z5773 u63 63) u127 127),Z1834,Z1834⟩,⟨Z2681,Z6725,Z2681,Z2681⟩,⟨Z3805,Z7559,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,Z7637,(R u65 Z23 65)⟩,⟨Z974,(R (R Z5181 u84 84) u114 114),Z974,Z974⟩,⟨Z1859,(R Z5838 u114 114),Z1859,Z1859⟩,⟨Z2744,Z6760,Z2744,Z2744⟩⟩,⟨⟨Z292,Z4396,Z292,Z292⟩,⟨(R u7 Z1149 7),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6098,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6898,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z484,Z4952,Z484,Z484⟩,⟨Z1389,(R (R Z5463 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u12 Z2255 12),Z6368,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u80 80),(R Z5638 u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2515 57),(R Z6568 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,Z7282,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,Z7723,(R u1 Z44 1)⟩,⟨Z1047,(R (R Z5204 u90 90) u117 117),Z1047,Z1047⟩,⟨Z1897,(R Z5915 u28 28),Z1897,Z1897⟩,⟨(R u56 Z2828 56),Z6812,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4564,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1198 56),(R Z5355 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2078,Z6148,Z2078,Z2078⟩,⟨(R Z3092 u64 64),Z6953,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4986,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R Z1470 u30 30),(R Z5497 u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2282,Z6428,Z2282,Z2282⟩,⟨Z3441,(R Z7131 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z5107 u84 84),Z811,Z811⟩,⟨Z1723,(R (R Z5686 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2631,Z6656,Z2631,Z2631⟩,⟨Z3689,Z7490,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R Z4184 u84 84),(R Z7757 u28 28),Z141⟩,⟨Z1088,(R Z5241 u114 114),Z1088,Z1088⟩,⟨(R Z1950 u46 46),(R Z5990 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2897 56),(R Z6842 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4732 u63 63) u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u57 Z1254 57),(R (R Z5393 u90 90) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z6200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7003,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z631,Z5034,Z631,Z631⟩,⟨(R u126 Z1546 126),(R (R Z5531 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2347,Z6476,Z2347,Z2347⟩,⟨Z3503,Z7169,Z3503,Z3503⟩⟩,⟨⟨Z864,(R Z5130 u84 84),Z864,Z864⟩,⟨(R Z1764 u114 114),Z5736,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2666,Z6698,Z2666,Z2666⟩,⟨Z3763,Z7521,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4284 u90 90),Z7833,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5291 u63 63) u127 127),Z1123,Z1123⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6876,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4923,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1360,Z5419,Z1360,Z1360⟩,⟨(R Z2188 u110 110),Z6260,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3303 126),Z7056,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z695,(R Z5060 u84 84),Z695,Z695⟩,⟨(R Z1602 u127 127),(R Z5592 u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2459,Z6518,Z2459,Z2459⟩,⟨Z3563,(R Z7238 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z926,(R (R Z5153 u84 84) u117 117),Z926,Z926⟩,⟨(R Z1839 u35 35),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u56 Z2685 56),Z6734,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3827,Z7572,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R Z7591 u28 28),(R u1 Z7 1)⟩,⟨Z943,(R Z5167 u84 84),Z943,Z943⟩,⟨(R u99 Z1848 99),(R Z5817 u114 114),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6739,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z261,Z4319,Z7845,Z261⟩,⟨Z1128,(R (R Z5299 u114 114) u117 117),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6885,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z5427 u117 117),Z1370,Z1370⟩,⟨(R u107 (R u99 Z2223 99) 107),Z6284,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5067 u84 84) u114 114),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u16 Z1614 16),Z5603,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2485,Z6530,Z2485,Z2485⟩,⟨Z3570,(R Z7252 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R Z7650 u28 28),(R u65 Z32 65)⟩,⟨Z983,(R (R Z5188 u84 84) u117 117),Z983,Z983⟩,⟨Z1864,(R Z5855 u114 114),Z1864,Z1864⟩,⟨(R u62 Z2781 62),Z6793,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z297,(R (R Z4420 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1167 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),Z6116,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3018,Z6906,Z3018,Z3018⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4965 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,Z5471,Z1427,Z1427⟩,⟨(R u12 Z2260 12),Z6386,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3378,Z7103,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),(R Z5088 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5648 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2561,Z6588,Z2561,Z2561⟩,⟨Z3620,Z7326,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4120 u63 63) u127 127),(R Z7735 u28 28),(R u65 Z65 65)⟩,⟨Z1070,Z5212,Z1070,Z1070⟩,⟨Z1919,Z5959,Z1919,Z1919⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6817,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4648 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),(R (R Z5367 u90 90) u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨Z3115,Z6976,Z3115,Z3115⟩⟩,⟨⟨Z606,(R (R Z5001 u63 63) u127 127),Z606,Z606⟩,⟨Z1490,(R (R Z5508 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2310,Z6442,Z2310,Z2310⟩,⟨Z3449,Z7141,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z827 1),(R Z5115 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1735,Z5700,Z1735,Z1735⟩,⟨Z2643,Z6672,Z2643,Z2643⟩,⟨Z3712,Z7498,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4212,(R Z7768 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1102 u30 30),(R Z5254 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R u57 Z2938 57),(R Z6847 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4908 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2157 u46 46),Z6224,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3195 126),Z7037,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z647,(R Z5042 u114 114),Z647,Z647⟩,⟨(R Z1578 u63 63),Z5559,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6492,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3517,Z7184,Z3517,Z3517⟩⟩,⟨⟨Z884,(R Z5138 u84 84),Z884,Z884⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5743 u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u56 Z2671 56),Z6712,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3782,(R Z7527 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R Z7596 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5172 u84 84) u114 114),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1852 99),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2722,Z6746,Z2722,Z2722⟩⟩,⟨⟨Z270,Z4344,Z7851,Z270⟩,⟨(R u7 Z1137 7),(R Z5308 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z6062 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),Z6890,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z440,(R Z4941 u90 90),Z440,Z440⟩,⟨Z1376,Z5447,Z1376,Z1376⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6350,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1637,Z5625,Z1637,Z1637⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6548 u28 28),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3591,Z7259,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R Z7691 u28 28),(R u1 Z36 1)⟩,⟨(R Z994 u28 28),(R Z5195 u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1877,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1877,Z1877⟩,⟨(R u62 Z2789 62),Z6800,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z311 7),Z4484,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1174 71),(R Z5345 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6126,Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z6919,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4972,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5487 u63 63) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2270 107),Z6400,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3386,Z7120,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5095 u84 84),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z6600,Z2582,Z2582⟩,⟨Z3656,(R Z7356 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4136 u84 84),(R Z7740 u28 28),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),Z5220,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R (R Z2877 u117 117) u127 127),Z6825,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4688 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5374 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6172,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3119,Z6986,Z3119,Z3119⟩⟩,⟨⟨Z620,(R (R Z5011 u63 63) u127 127),Z620,Z620⟩,⟨Z1498,Z5513,Z1498,Z1498⟩,⟨(R Z2319 u46 46),Z6452,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3472,Z7159,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5121 u84 84) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1753,(R (R Z5707 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u99 Z2649 99),Z6682,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3737,Z7508,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4228,Z7784,(R (R Z193 u76 76) u84 84)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z1966,Z6016,Z1966,Z1966⟩,⟨(R u57 Z2942 57),Z6861,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4914 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5407 u63 63) u90 90) u114 114) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2162 u46 46),Z6240,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3201 126),(R Z7043 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z652,(R (R Z5050 u63 63) u127 127),Z652,Z652⟩,⟨Z1582,(R (R Z5573 u114 114) u117 117),Z1582,Z1582⟩,⟨Z2431,Z6500,Z2431,Z2431⟩,⟨Z3524,Z7209,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5143 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1830,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1830,Z1830⟩,⟨(R u56 Z2678 56),Z6719,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3789,Z7542,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,Z7629,(R u65 Z20 65)⟩,⟨(R Z969 u67 67),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1856,(R Z5833 u117 117),Z1856,Z1856⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z289,Z4376,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5319 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6084,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4948 u90 90) u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1384,(R Z5458 u114 114),Z1384,Z1384⟩,⟨Z2242,Z6359,Z2242,Z2242⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5078 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R Z5632 u114 114),Z1650,Z1650⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩,⟨Z3608,Z7279,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4069,Z7708,(R u1 Z40 1)⟩,⟨Z1038,(R Z5201 u90 90),Z1038,Z1038⟩,⟨Z1893,Z5886,Z1893,Z1893⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6804,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4524,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1193,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1193,Z1193⟩,⟨Z2071,Z6136,Z2071,Z2071⟩,⟨(R u121 Z3059 121),Z6927,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4981,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1459,(R (R Z5493 u63 63) u127 127),Z1459,Z1459⟩,⟨(R u107 Z2276 107),Z6408,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3425,Z7126,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u12 Z776 12) 16),(R Z5100 u84 84),(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R u65 Z1704 65),(R (R Z5671 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6622,Z2613,Z2613⟩,⟨Z3670,Z7384,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4160 u84 84),(R Z7745 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5231 u117 117),Z1082,Z1082⟩,⟨Z1934,Z5984,Z1934,Z1934⟩,⟨(R u56 Z2885 56),Z6837,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z4708 u63 63) u127 127),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1245 57),(R (R Z5378 u90 90) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6192,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3124,(R Z6995 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z626,Z5019,Z626,Z626⟩,⟨(R u126 Z1536 126),Z5519,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u110 110),Z6464,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3498,Z7163,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1761 u114 114),(R (R Z5731 u63 63) u127 127),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u99 Z2658 99),Z6688,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3756,Z7517,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4256 u90 90),Z7806,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5276 u63 63) u127 127),Z1118,Z1118⟩,⟨(R Z1974 u110 110),Z6026,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2946 57),Z6872,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4919 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1353,Z1353⟩,⟨(R Z2183 u110 110),Z6252,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3208 126),Z7051,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z5057 u84 84) u90 90),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1591,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1591,Z1591⟩,⟨(R u107 Z2440 107),Z6512,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3546,Z7221,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5150 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1836,(R Z5774 u114 114),Z1836,Z1836⟩,⟨Z2682,Z6727,Z2682,Z2682⟩,⟨Z3806,Z7562,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,Z7639,(R u65 Z28 65)⟩,⟨Z976,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z976,Z976⟩,⟨Z1860,(R (R (R Z5842 u63 63) u114 114) u127 127),Z1860,Z1860⟩,⟨Z2772,Z6762,Z2772,Z2772⟩⟩,⟨⟨Z293,(R Z4400 u114 114),Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5327 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6100,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6899,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4955,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨Z2256,Z6370,Z2256,Z2256⟩,⟨Z3357,Z7098,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5083 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1656 u80 80),(R (R Z5639 u114 114) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7285,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,Z7725,(R u1 Z45 1)⟩,⟨Z1049,(R Z5206 u90 90),Z1049,Z1049⟩,⟨Z1898,Z5930,Z1898,Z1898⟩,⟨(R u56 Z2829 56),Z6813,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4576 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1200 56),(R Z5356 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2079 u120 120),Z6150,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6955,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),(R Z4987 u117 117),(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R Z1472 u30 30),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2285,Z6430,Z2285,Z2285⟩,⟨Z3443,(R Z7132 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R Z5110 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,Z5691,Z1724,Z1724⟩,⟨Z2635,Z6660,Z2635,Z2635⟩,⟨Z3691,(R Z7491 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4192 u90 90),(R Z7759 u28 28),(R u12 Z158 12)⟩,⟨Z1095,Z5245,Z1095,Z1095⟩,⟨Z1951,(R Z5992 u28 28),Z1951,Z1951⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6843 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4904 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1274 121),(R Z5395 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z6210,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7012,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,(R (R Z5035 u63 63) u127 127),Z632,Z632⟩,⟨Z1553,(R Z5536 u114 114),Z1553,Z1553⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨Z3505,Z7174,Z3505,Z3505⟩⟩,⟨⟨Z875,(R (R Z5132 u84 84) u114 114),Z875,Z875⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5738 u114 114),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u56 Z2667 56),Z6700,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3775,(R Z7522 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4288 u90 90),Z7835,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5292 u114 114),Z1124,Z1124⟩,⟨(R u7 Z1981 7),Z6036,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2950 121),Z6879,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5420,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6264,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u126 Z3306 126),(R Z7058 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5061 u84 84),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R Z1603 u127 127),(R Z5594 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u16 Z2461 16),Z6520,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3564,Z7242,Z3564,Z3564⟩⟩,⟨⟨Z932,(R Z5155 u84 84),Z932,Z932⟩,⟨Z1844,(R (R Z5782 u63 63) u127 127),Z1844,Z1844⟩,⟨Z2686,Z6735,Z2686,Z2686⟩,⟨Z3828,(R Z7578 u28 28),Z3828,Z3828⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36264 ok36264)
