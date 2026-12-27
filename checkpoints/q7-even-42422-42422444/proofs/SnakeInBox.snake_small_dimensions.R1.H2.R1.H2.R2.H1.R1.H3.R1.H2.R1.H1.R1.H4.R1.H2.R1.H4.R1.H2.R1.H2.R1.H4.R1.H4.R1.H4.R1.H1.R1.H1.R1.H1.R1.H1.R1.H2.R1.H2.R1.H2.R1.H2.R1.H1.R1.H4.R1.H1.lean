import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s33057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726475) (lf 882802289357127728) (lf 90117)) (node (lf 8338730055520019054755) (lf 128649974677528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 9150566945342316298294) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1630363545428901930) (lf 7453160222693544607756) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552868493) (lf 100059182432267) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510409228) (lf 9150485866255372320796) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 1116998268757901376) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 738671708118220820) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 981894678989979720) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 918828887621337132) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 123151745466452) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326231) (lf 101165136740374) (lf 3326231) (lf 3326231))) (node (node (lf 1946329101) (lf 1116978477548142616) (lf 1946329101) (lf 1946329101)) (node (lf 1532087) (lf 1053954470104891444) (lf 1532087) (lf 1532087)) (node (lf 15504023779) (lf 1103472079396962336) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 8191102056431446442020) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597575) (lf 5637341195) (lf 909835988728627270) (lf 1597575)) (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 900822185827434554) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676941) (lf 7969732107153134878732) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105864873607178) (lf 128651921014836) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 8707709976289488486564) (lf 8486484144393913319452) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 8043699260418551283784) (lf 6510223433) (lf 6510223433)) (node (lf 1121531563521802424) (lf 891813891221798932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30238650343447) (lf 9060401236) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 8486484153190006341676) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 1117018059967332436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 127553415806998) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 102258474123288) (lf 2214846487) (lf 2214846487)) (node (lf 12953460897) (lf 1035947767908483124) (lf 12953460897) (lf 12953460897)) (node (lf 195719848296484) (lf 134701315129382) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162463) (lf 972878685588357156) (lf 3162463) (lf 3162463)))) (node (node (node (lf 2483200005) (lf 85765396856843) (lf 891820483728162884) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1026906483658752028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 1035930175722389562) (lf 120410416455883) (lf 120410416455883)) (node (lf 1076488969238724782) (lf 909828289194442764) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 1053942377691824182) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 981879282806980652) (lf 11745452199) (lf 11745452199)) (node (lf 5973385237) (lf 1035937872303800392) (lf 5973385237) (lf 5973385237)) (node (lf 3318163) (lf 127553281589268) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346069) (lf 126452897726550) (lf 48929945346069) (lf 48929945346069)) (node (lf 16644571321) (lf 981884780365135924) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 8486511200076538052698) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 127555698114586) (lf 3391797) (lf 3391797))) (node (node (lf 35736342732825) (lf 981884780365135896) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161600707) (lf 8412553067204515938358) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 16443572408) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1138699) (lf 1008892087498440732) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 8264979100320919928860) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 8781325800401094754324) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 105562176667712) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 7379562415175108132908) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1035940071327039564) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 6494001593950499291158) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 1117019159478976523) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 1026926274868150324) (lf 12953559227) (lf 12953559227)) (node (lf 53332689952801) (lf 1103473177566429196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473729) (lf 1044931881311010848) (lf 3473729) (lf 3473729))) (node (node (lf 8265006124671624773776) (lf 981894675969933336) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907571875973) (lf 8633995060882726027318) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076843046387410583718) (lf 6493920523659648335884) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506547) (lf 1044953871946547238) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286731) (lf 94567060045848) (lf 1044943977012838448) (lf 286731)) (node (lf 55528894275619) (lf 125351037157400) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 9150593966940080570422) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6346382602072256233604) (lf 109960223064116) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 8412634117704157593628) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 8265123235300205346880) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 7305658332095684329492) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 1035937874518523976) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856916) (lf 94563772039212) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354476007624) (lf 136347495612500) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195163) (lf 1071957876451164182) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 864785690750451736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1499295) (lf 123151745450036) (lf 1499295) (lf 1499295)) (node (lf 15772475619) (lf 134705744969760) (lf 15772475619) (lf 15772475619)) (node (lf 3260753) (lf 1044928583044513828) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1335443) (lf 119855827861528) (lf 127556637884486) (lf 1335443)) (node (lf 6912532515) (lf 8264916049926136627228) (lf 6912532515) (lf 6912532515)) (node (lf 118760746303684) (lf 8486403096093294919738) (lf 118760746303684) (lf 118760746303684)) (node (lf 1957999) (lf 1044926382410612748) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 136347495333899) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 8634085118581622439964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107603027) (lf 8633995070778330677320) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 999900282278887444) (lf 2007229) (lf 2007229))) (node (node (lf 47832446984211) (lf 125353386082388) (lf 47832446984211) (lf 47832446984211)) (node (lf 135802102669479) (lf 8486511174787770613804) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410617757850) (lf 1008926169741606998) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457321) (lf 828750302701420570) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 5637570584) (lf 6375596055) (lf 6375596055)) (node (lf 106115288670369) (lf 1035951066443415604) (lf 106115288670369) (lf 106115288670369)) (node (lf 130307766132901) (lf 134702523875376) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342687) (lf 7969885242734605287460) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 837755296490422283) (lf 972885277557784644) (lf 13221601413)) (node (lf 401445) (lf 7084369465202851627036) (lf 401445) (lf 401445)) (node (lf 129207314784459) (lf 1008908577555529786) (lf 129207314784459) (lf 129207314784459)) (node (lf 24696717360) (lf 891789697402585100) (lf 24696717360) (lf 24696717360))) (node (node (lf 5435957261) (lf 918836583665713163) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 1116987273641361452) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 8412697192288196706376) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 6125039690877872898070) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 1026940571136852058) (lf 48930482233365) (lf 48930482233365)) (node (lf 172627285327898) (lf 1116992771199516724) (lf 172627285327898) (lf 172627285327898)) (node (lf 105784551419033653416149022) (lf 8634112174264247173210) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359031) (lf 6493992592248802672672) (lf 3359031) (lf 3359031))) (node (node (lf 87046201075363972919820304) (lf 102260219002904) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 134703462613062) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162479) (lf 972878685722574886) (lf 3162479) (lf 3162479)))) (node (node (node (lf 614411) (lf 837764092583575563) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 864776895999770652) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 8633977051981774651456) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1026926277217255488) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 8265006130714777223212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882073) (lf 8265123241897275113548) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 1044926383081701398) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 85765396856856) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 918844280247222324) (lf 12953559197) (lf 12953559197)) (node (lf 53332287299617) (lf 1103464382010146836) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 127555698163744) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 1117002666804314136) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1026920777310175286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659657) (lf 7453151215494289850380) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408249) (lf 8191147095726255112234) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 9518817198302440800260) (lf 100064618266648) (lf 127555160637488) (lf 9518817198302440800260)) (node (lf 29140078338053) (lf 1026940568519524376) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899528773) (lf 9150639002936354357302) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690250) (lf 7305604284502109274124) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046286980775231620) (lf 5637570571) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915728511141) (lf 1008892084881096732) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 9150566950839874437184) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 6494019607249497178132) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 83418980840614172431630340) (lf 112159246417996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 1035922479140995116) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007624) (lf 1053962166686400596) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178785) (lf 1044942875756363798) (lf 3178785) (lf 3178785))) (node (node (lf 103914386137229) (lf 94563771711512) (lf 103914386137229) (lf 103914386137229)) (node (lf 21475368992) (lf 136347495596084) (lf 21475368992) (lf 21475368992)) (node (lf 15772442787) (lf 134701180911652) (lf 15772442787) (lf 15772442787)) (node (lf 3473749) (lf 7453277329477995986980) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 125351036649483) (lf 122058139484240) (lf 1089541)) (node (lf 10847144912193109418018) (lf 837755296490618908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 127557845983428) (lf 8043699252721969889338) (lf 127557845983428) (lf 127557845983428)) (node (lf 61030076833839) (lf 1044928581433901068) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 100064618512438) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 9150638988642703196188) (lf 7449485359) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 1008916274136907848) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023663) (lf 7453367392674450538516) (lf 2023663) (lf 2023663))) (node (node (lf 10256777044239291965458) (lf 128649974677515) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16577388695) (lf 9150611975841031946284) (lf 16577388695) (lf 16577388695)) (node (lf 745549) (lf 1117012562409111638) (lf 745549) (lf 745549)) (node (lf 3260715) (lf 7305658335394219212826) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 125351036878872) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 1117018059967332404) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 134701986218032) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3424613) (lf 1071984265669754916) (lf 3424613) (lf 3424613)))) (node (node (node (lf 882795696851353733) (lf 918820090991050763) (lf 1044946177512521798) (lf 882795696851353733)) (node (lf 90067113590792198824411146) (lf 8043600157037493141532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 8412724206189379584058) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 6124994653782087483412) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1008908580172857402) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 8043600165833586163756) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151126) (lf 8412724213885960978504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7969714098252183502870) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 12685107355) (lf 1008908577555300404) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195679) (lf 8634103170363527299168) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 828753601639006240) (lf 3391803) (lf 3391803))) (node (node (lf 123708011454623) (lf 105558888153112) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 900819986669961270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 1103512765085892696) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408241) (lf 7305793449980110340134) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1663115) (lf 94563637493771) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049668) (lf 8486421113790339317824) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023543) (lf 7231844334202947633172) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1053947874981527616) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 900814489111822380) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 9150566957436944203852) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 828759098526138390) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 918820090991050776) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953542831) (lf 1008916274136809524) (lf 12953542831) (lf 12953542831)) (node (lf 15101313184) (lf 134702523645972) (lf 15101313184) (lf 15101313184)) (node (lf 3211591) (lf 7969885240535582031904) (lf 3211591) (lf 3211591))) (node (node (lf 11476967587) (lf 1035940071326973976) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 981884780365398070) (lf 56630687899719) (lf 56630687899719)) (node (lf 136355080093924) (lf 1044916486805815308) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 882806693846089776) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 105557411430411) (lf 891820490707484740) (lf 1335429)) (node (lf 94569074278532) (lf 1117015860944044056) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 8043645209526441345082) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071985919098699946) (lf 7231844329804901122060) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 9328836660) (lf 385035) (lf 385035)) (node (lf 130304007577741) (lf 1116978477548601372) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 9150593972437638709312) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 792714903646765076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10000416900) (lf 1035940071326973963) (lf 10000416900) (lf 10000416900)) (node (lf 11437512780695877238806) (lf 1008900880974135340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1053965465221333076) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 909809593470238742) (lf 3326241) (lf 3326241))) (node (node (lf 846763051944411276) (lf 1035922479140667416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559217) (lf 126450683002932) (lf 12953559217) (lf 12953559217)) (node (lf 195719848542276) (lf 134702523793446) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408215) (lf 1044931881579446308) (lf 3408215) (lf 3408215)))) (node (node (node (lf 565253) (lf 136348502523928) (lf 1071975470918910040) (lf 565253)) (node (lf 819750800901554310) (lf 85767544537116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 102260353433658) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 7969786150348663422988) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 1008906381149601846) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 900814488306352172) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 1117002666804412488) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 7969885233938512265236) (lf 3162371) (lf 3162371))) (node (node (lf 100066162565254) (lf 119855827861590) (lf 100066162565254) (lf 100066162565254)) (node (lf 136352328261814) (lf 900819985864507444) (lf 136352328261814) (lf 136352328261814)) (node (lf 794653) (lf 1117015860944044118) (lf 794653) (lf 794653)) (node (lf 3440941) (lf 1044931880908357658) (lf 3440941) (lf 3440941))) (node (node (lf 1302679) (lf 864791188308672536) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 7379535399074901999670) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 134703329247300) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 7453277330577507614758) (lf 3408231) (lf 3408231)))) (node (node (node (lf 204805) (lf 85770967367708) (lf 1044957172897398858) (lf 204805)) (node (lf 129204361732267) (lf 7379535384781250838556) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 9150620990736868098106) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 7453160227091591118868) (lf 2007267) (lf 2007267))) (node (node (lf 11879456909) (lf 918839886160166976) (lf 11879456909) (lf 11879456909)) (node (lf 401453) (lf 7527109346167288709164) (lf 401453) (lf 401453)) (node (lf 48934106603593) (lf 112155958083660) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 6493992586751244533782) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 1053965467167572064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824091) (lf 918839882200645684) (lf 12550824091) (lf 12550824091)) (node (lf 14967070879) (lf 9150639026026098540640) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 1044926383752790048) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454609) (lf 1116998268757737496) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907571876035) (lf 8633977046484216512566) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 5903624713299868942348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539313) (lf 1044943976341749798) (lf 3539313) (lf 3539313)))) (node (node (node (lf 81000833945388945089052676) (lf 1008900883591462956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1351106279510458404) (lf 8265042150715703230492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129756131000460) (lf 1008911876090396736) (lf 129756131000460) (lf 129756131000460)) (node (lf 7986798679) (lf 6272631656766815633428) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 109956800512011) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8412616112101741101100) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 9150593979034708475980) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162391) (lf 1044931880639922198) (lf 3162391) (lf 3162391))) (node (node (lf 1946378261) (lf 1008892084880637976) (lf 1946378261) (lf 1946378261)) (node (lf 1581231) (lf 112155823800372) (lf 1581231) (lf 1581231)) (node (lf 7181475939) (lf 134702523662358) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 828753601907441700) (lf 3342663) (lf 3342663))) (node (node (lf 12013854883) (lf 119852807913496) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854519879) (lf 1116992771199778870) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1925227) (lf 6493929530858903093260) (lf 1925227) (lf 1925227)) (node (lf 3416479) (lf 972878686393663536) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 85770966892568) (lf 891809488611885104) (lf 155653)) (node (lf 1351717) (lf 136347495596056) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 8412724203990356328502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 675616915288408076) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479093893) (lf 102258474123275) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 918820091528314908) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 981890277923536960) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 1044925283435839508) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 981894679258415176) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550824083) (lf 8043699245025388494892) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 125351037157460) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3408153) (lf 972878684648833046) (lf 3408153) (lf 3408153))) (node (node (lf 88521223397525) (lf 94561490010136) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532079) (lf 1117004865827602484) (lf 1532079) (lf 1532079)) (node (lf 15772459235) (lf 1103473178908606496) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 1044926384021225508) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 9328820248) (lf 108863999836230) (lf 1204363)) (node (lf 125355869642884) (lf 7527046286976412385308) (lf 125355869642884) (lf 125355869642884)) (node (lf 128106595147973) (lf 8043681238323460374586) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 1044925282898968588) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 128649974415371) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 9150566931048665137180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 8265060189303468556360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9187586568371679461560) (lf 909828289731313684) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 47830836387863) (lf 9328836692) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639143) (lf 8634058105779951190060) (lf 12416639143) (lf 12416639143)) (node (lf 122060489244874) (lf 1053968763756265556) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309863) (lf 8781623039076013375510) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 105557411659800) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 1053962166686400564) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425541) (lf 134705745018918) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244383) (lf 127555698196516) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630683653) (lf 85771235524636) (lf 7969885260326791331908) (lf 4630683653)) (node (lf 3288653861) (lf 1035913683047710748) (lf 3288653861) (lf 3288653861)) (node (lf 129206509478091) (lf 1053944574500307002) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449747505) (lf 101164465651724) (lf 7449747505) (lf 7449747505))) (node (node (lf 139277) (lf 864793392096739386) (lf 139277) (lf 139277)) (node (lf 1433771) (lf 1008900880973856812) (lf 1433771) (lf 1433771)) (node (lf 48933972254741) (lf 1053952271081717832) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326211) (lf 8781623037976501747732) (lf 3326211) (lf 3326211))) (node (node (lf 2214797335) (lf 126450683002891) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 1008906378532012084) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 8634085152666482901082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 891797393983979546) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 1008906378532012056) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 8633913996089433210934) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 134706147819630) (lf 131407277777123) (lf 131407277777123)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 1026906483658555403) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 9150422815860589019164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436448837) (lf 8265042170506912530496) (lf 5436448837) (lf 5436448837)) (node (lf 2023603) (lf 6051225691885624573972) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 105558888153099) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 7527136367765052981292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348761) (lf 1053954470104957004) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 1117019160754192486) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107373) (lf 1035933474257109044) (lf 12685107373) (lf 12685107373)) (node (lf 6510288977) (lf 1103478675124649996) (lf 6510288977) (lf 6510288977)) (node (lf 3522881) (lf 891813892027105312) (lf 3522881) (lf 3522881))) (node (node (lf 1008911880453079184) (lf 1008916274136809496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311429) (lf 100061330178102) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266164902) (lf 828743704692031500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539315) (lf 1071984265803972646) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548875) (lf 94560952975371) (lf 8781541988576371720240) (lf 548875)) (node (lf 3557138469) (lf 126450683002904) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 8634103147273783115830) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 6493947545257412608012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7526974222789667537028) (lf 109960491499572) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 8412697187890150195264) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 747678907372978196) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 1035937874786959432) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 981879282807242796) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034163400) (lf 1008926169741606996) (lf 15034163400) (lf 15034163400)) (node (lf 3244315) (lf 7305793441184017317910) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 900814488306286616) (lf 103914386186381) (lf 103914386186381)) (node (lf 864793395251757214) (lf 125351037141044) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 15504007363) (lf 1103473179177041956) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597587) (lf 119856096296984) (lf 111063023091786) (lf 1597587)) (node (lf 3691372583) (lf 8486276978811053899804) (lf 3691372583) (lf 3691372583)) (node (lf 127556839325892) (lf 8633977048683239768122) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449960551) (lf 828755799320117260) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695889) (lf 864791193073483830) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 9150503904843137646664) (lf 5704933443) (lf 5704933443)) (node (lf 1941693) (lf 127555698065428) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856673923090) (lf 125351037141003) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12282388647) (lf 8634085127377715462188) (lf 12282388647) (lf 12282388647)) (node (lf 999919527894007962) (lf 1026940568519524438) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 7231844337501482516506) (lf 3162411) (lf 3162411))) (node (node (lf 10805829787) (lf 5771788312) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 1053965465221333044) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 128108474179749) (lf 1103489672657010736) (lf 128108474179749) (lf 128108474179749)) (node (lf 3514795) (lf 1044943976207532068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 837755301926486044) (lf 127556502814788) (lf 11074183301)) (node (lf 162730942447652) (lf 7379517370382741323804) (lf 162730942447652) (lf 162730942447652)) (node (lf 129207314800843) (lf 8265123232001670463546) (lf 129207314800843) (lf 129207314800843)) (node (lf 974947) (lf 1044943974596919308) (lf 974947) (lf 974947))) (node (node (lf 270353) (lf 102260219002891) (lf 270353) (lf 270353)) (node (lf 1958063) (lf 7084369473998944649260) (lf 1958063) (lf 1958063)) (node (lf 52232775720983) (lf 8486484168583169130568) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 6493974572352735019030) (lf 3514795) (lf 3514795))) (node (node (lf 5972893717) (lf 1035947767908483083) (lf 5972893717) (lf 5972893717)) (node (lf 1414162721943142426) (lf 900822184887795764) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913153249393756454942) (lf 9150621008329054142554) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408183) (lf 7305649331493499338784) (lf 3408183) (lf 3408183))) (node (node (lf 87046201075363972919787536) (lf 102260353220632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55530505183301) (lf 8265006136212335362102) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 134705745281094) (lf 131407277777063) (lf 131407277777063)) (node (lf 3285391) (lf 999900283486847014) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155211) (lf 900814492534374444) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8043645193033766928412) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 918839882737614912) (lf 112713566560397) (lf 112713566560397)) (node (lf 1108019663920054450) (lf 6051252713483388846100) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422773267) (lf 1026926274868150283) (lf 3422773267) (lf 3422773267)) (node (lf 105564995960976) (lf 8412580083304722071596) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287332425) (lf 8412697194487219961932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 837755296490422296) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 109956800512052) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179297) (lf 1103472078591655956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 7305793446681575456800) (lf 3227973) (lf 3227973))) (node (node (lf 2885984291) (lf 112155823800344) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 1035927976699134006) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 666609716033650700) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424633) (lf 1044931881982099498) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 102263641554968) (lf 8191327243009885143088) (lf 1106053)) (node (lf 55528894341157) (lf 1035947767908483096) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 7379562422871689527354) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690218) (lf 6051252709085342334988) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 253969) (lf 9328820276) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1026906483659014172) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 8412724209487914467392) (lf 14966972619) (lf 14966972619)) (node (lf 25233924184) (lf 828755799856988180) (lf 25233924184) (lf 25233924184))) (node (node (lf 85771907383428) (lf 112155823800331) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396146124410372118) (lf 1053936877918912556) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136354476007624) (lf 1117012562409111636) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211553) (lf 891795194960723990) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 981879282806915096) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926222913568) (lf 119852807929908) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 134705745002532) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490133) (lf 792723699739787300) (lf 3490133) (lf 3490133)))) (node (node (node (lf 106501) (lf 126452897726488) (lf 15570763856) (lf 106501)) (node (lf 100617059360931) (lf 864776894657495068) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 8265060181606887161914) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 828759097855049740) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 100064886947894) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 819749693805723692) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1026930672914825288) (lf 14698569923) (lf 14698569923)) (node (lf 2023647) (lf 882786896194338836) (lf 2023647) (lf 2023647))) (node (node (lf 819742003734659206) (lf 136348502523988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 9150620983040286703660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 745501) (lf 1026943867054456918) (lf 745501) (lf 745501)) (node (lf 3309867) (lf 6494019610548032061466) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 126450682724376) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 1053968763756265524) (lf 5570601027) (lf 5570601027)) (node (lf 9003056068993060733092) (lf 1103500667773452336) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457381) (lf 828755801064947750) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 85770967351324) (lf 972886377069412422) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8264961085922410414108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 8486511182484352008250) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 6272568606372032331796) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1026922976333217803) (lf 5436088337) (lf 5436088337)) (node (lf 401455) (lf 8264961094718503436332) (lf 401455) (lf 401455)) (node (lf 103367511405016791359471638) (lf 8634085142770878251080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 1044923084546768918) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1026943867054456843) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399648939) (lf 1053944574500094004) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321423) (lf 9150612004428334268512) (lf 15101321423) (lf 15101321423)) (node (lf 3440955) (lf 7305658338692754096160) (lf 3440955) (lf 3440955))) (node (node (lf 106113677893777) (lf 981890277923356696) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 900819986804178998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 134706148212846) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441009) (lf 882796791798988838) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1155085) (lf 94567328809004) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 900805693018800156) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713499443340) (lf 8633995066380284166208) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147495) (lf 7969714097152671875092) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1116998269764829248) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 900814489246040108) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 8412724216084984234060) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195157) (lf 7305703369191469744150) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 85767544340504) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542815) (lf 1026930672914726964) (lf 12953542815) (lf 12953542815)) (node (lf 15101264032) (lf 134705744871444) (lf 15101264032) (lf 15101264032)) (node (lf 3227975) (lf 1044943975939096608) (lf 3227975) (lf 3227975))) (node (node (lf 12013838499) (lf 1053954470104891416) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 1008906378532274230) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108541542600) (lf 8781316788803793485836) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539321) (lf 891813893100847152) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 109960223064088) (lf 909834889216999492) (lf 1597573)) (node (lf 125355869642914) (lf 1117019159478976536) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436416069) (lf 8265006138411358617658) (lf 5436416069) (lf 5436416069)) (node (lf 15906726117) (lf 7305631306099873546252) (lf 15906726117) (lf 15906726117))) (node (node (lf 385055) (lf 119852807651339) (lf 385055) (lf 385055)) (node (lf 103915460010125) (lf 981870486714236956) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 9150620994035402981440) (lf 16040845519) (lf 16040845519)) (node (lf 136904835801273) (lf 7969786154746709934100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 1053954470104891403) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396180759362191382) (lf 1116987273641639980) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610245066955) (lf 1117015860944044116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 7969903249436533407766) (lf 3162407) (lf 3162407))) (node (node (lf 846764701413179532) (lf 1053936877918584856) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559201) (lf 128649974693940) (lf 12953559201) (lf 12953559201)) (node (lf 195719848542244) (lf 1103489671985922086) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490135) (lf 882806693040783396) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 774704906874748956) (lf 127558248497246) (lf 1409392645)) (node (lf 1035923583015338118) (lf 85767678754844) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385855918090) (lf 981886979388637242) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943791) (lf 1044931879968833548) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 1035927978913873974) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 918828887084269612) (lf 11879702695) (lf 11879702695)) (node (lf 5704933445) (lf 981894675970048072) (lf 5704933445) (lf 5704933445)) (node (lf 3195139) (lf 1044943975133790228) (lf 3195139) (lf 3195139))) (node (node (lf 819742003734659206) (lf 119856096297046) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 918834384642424884) (lf 136352328261814) (lf 136352328261814)) (node (lf 696397) (lf 1117018059967332438) (lf 696397) (lf 696397)) (node (lf 3457325) (lf 891813891624452122) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 918834384642424856) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 837769591886659638) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365639) (lf 134703463465030) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424615) (lf 7969786164642314584102) (lf 3424615) (lf 3424615)))) (node (node (node (lf 598033) (lf 85771235803164) (lf 127557845057616) (lf 598033)) (node (lf 129204227498147) (lf 7527109337371195686940) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 7527172407557188288576) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 675621313334919188) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 918839882200645643) (lf 11879587985) (lf 11879587985)) (node (lf 4362477613) (lf 837764094328520748) (lf 4362477613) (lf 4362477613)) (node (lf 66526426882133) (lf 981896874993287244) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 828752501456273430) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 1117015861950873696) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550758555) (lf 105558753935412) (lf 12550758555) (lf 12550758555)) (node (lf 1008928926708908190) (lf 9150621013826612281444) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375425) (lf 828759099197227040) (lf 3375425) (lf 3375425))) (node (node (lf 864779649745649808) (lf 918844280247222296) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 918834385179476022) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359091) (lf 972868784883367974) (lf 3359091) (lf 3359091)))) (node (node (node (lf 81000834017446539126980612) (lf 1026915279751708683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 8412616103305648078876) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695823) (lf 1026926274868314176) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 109960491597896) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 8486403088396713525292) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 9150621000632472748108) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 882806692101259286) (lf 3211543) (lf 3211543))) (node (node (lf 18143888187405) (lf 1026906483658555416) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581215) (lf 981896874993221684) (lf 1581215) (lf 1581215)) (node (lf 6778806339) (lf 1103490770423824406) (lf 6778806339) (lf 6778806339)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443))) (node (node (lf 15235080355) (lf 123151745450008) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504854511682) (lf 8265123229802647207990) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 61030076604459) (lf 828744804203675660) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 999900284157935664) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 85763786211339) (lf 7969885249331675054128) (lf 548869)) (node (lf 6778298403) (lf 119852807929880) (lf 6778298403) (lf 6778298403)) (node (lf 1035937878814244998) (lf 8486511180285328752694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407546245323) (lf 1044917586317459468) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552835717) (lf 105562176487476) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511147) (lf 8043699236229295472668) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214727) (lf 1008911876090413120) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 6494001592850987663380) (lf 2023655) (lf 2023655))) (node (node (lf 29139004497941) (lf 1008916276754251848) (lf 29139004497941) (lf 29139004497941)) (node (lf 837769598262853778) (lf 8265060173910305767468) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103972048137830297449857048) (lf 126450683002964) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3490073) (lf 999900282413105174) (lf 3490073) (lf 3490073))) (node (node (lf 88521223397517) (lf 819749693805658136) (lf 88521223397517) (lf 88521223397517)) (node (lf 1532063) (lf 5772050484) (lf 1532063) (lf 1532063)) (node (lf 15369789635) (lf 1103478676466827296) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 6494019616045590200356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 9060401176) (lf 972886383511928902) (lf 1335435)) (node (lf 1368103) (lf 774704903452196892) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 8265042167208377647162) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 128652189450292) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 8412724189696705167388) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 8412634141893413404744) (lf 1728595) (lf 1728595)) (node (lf 1121530463204868280) (lf 101165002522644) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 47832447000599) (lf 119852807913483) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639127) (lf 9150566939844758159404) (lf 12416639127) (lf 12416639127)) (node (lf 122060489244826) (lf 1117019159478976596) (lf 122060489244826) (lf 122060489244826)) (node (lf 3408169) (lf 6051252716781923729434) (lf 3408169) (lf 3408169))) (node (node (lf 2080595991) (lf 109955995041816) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1117012562409111604) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909316706469) (lf 1103512761730449446) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277151) (lf 1044942876695887908) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 819740903148535836) (lf 1044943978355015748) (lf 10000375941)) (node (lf 319525) (lf 1053928081825628188) (lf 319525) (lf 319525)) (node (lf 120410282221763) (lf 1116994970223018042) (lf 120410282221763) (lf 120410282221763)) (node (lf 24696963152) (lf 127555697999884) (lf 24696963152) (lf 24696963152))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1026915279751774252) (lf 16040452267) (lf 16040452267)) (node (lf 5704818709) (lf 1117002666804428872) (lf 5704818709) (lf 5704818709)) (node (lf 3350935) (lf 1044957169273520148) (lf 3350935) (lf 3350935))) (node (node (lf 5972893719) (lf 136348502523990) (lf 5972893719) (lf 5972893719)) (node (lf 172627285393450) (lf 1026920777309929524) (lf 172627285393450) (lf 172627285393450)) (node (lf 53332690001951) (lf 9150593986731289870426) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473717) (lf 7969885237237047148570) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 1053942375476805656) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 7379562420672666271798) (lf 14161633475) (lf 14161633475)) (node (lf 128108608643271) (lf 134703328395332) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387)))) (node (node (node (lf 221195) (lf 94561490010123) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 7379562406379015110684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 8412616123096857378880) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 6125012668180596998164) (lf 1859795) (lf 1859795))) (node (node (lf 3422724115) (lf 981890280943468608) (lf 3422724115) (lf 3422724115)) (node (lf 105564995961004) (lf 864785692092792876) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882121) (lf 1117004865827668044) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 747680006884605974) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 1117021359777448042) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 1053947873035026484) (lf 12685107357) (lf 12685107357)) (node (lf 6510288929) (lf 134702523580428) (lf 6510288929) (lf 6510288929)) (node (lf 3547567) (lf 972878685319921696) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453062800) (lf 1026930672914726936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026932878649893058) (lf 981884780365381686) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870067985174806694) (lf 7231790286609372577804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 7305703380186586021930) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 9060122648) (lf 1044946176036126768) (lf 548883)) (node (lf 6778363941) (lf 128649974693912) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 8634112154473037873206) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 828747003226963980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7527046280383705464964) (lf 112155286732811) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 85767679016988) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 8486484164185122619456) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 7969741118750436147220) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46732801122309) (lf 1053952273028038728) (lf 46732801122309) (lf 46732801122309)) (node (lf 169328347742228) (lf 1008900880974118956) (lf 169328347742228) (lf 169328347742228)) (node (lf 16644833497) (lf 1026940568519524436) (lf 16644833497) (lf 16644833497)) (node (lf 3277083) (lf 7453367393773962166294) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 918828887084204056) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 126450682986548) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1103478676735262756) (lf 15504007331) (lf 15504007331)) (node (lf 3277139) (lf 7231916400593078714404) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597603) (lf 123154362794008) (lf 127556906319946) (lf 1597603)) (node (lf 6912598055) (lf 9150359765465805717532) (lf 6912598055) (lf 6912598055)) (node (lf 1044953874296258756) (lf 9150485882748046737466) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449927759) (lf 7453250294686092181516) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 864791188308672523) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 9150611967044938924060) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 109956934828104) (lf 6107619411) (lf 6107619411)) (node (lf 16376496316) (lf 1071957876316946452) (lf 16376496316) (lf 16376496316))) (node (node (lf 10256777031044749778962) (lf 126452897726548) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12282388631) (lf 9150593961442522431532) (lf 12282388631) (lf 12282388631)) (node (lf 794715) (lf 1035947767908483158) (lf 794715) (lf 794715)) (node (lf 3195179) (lf 7305631313796454940698) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 119852807651352) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 1117015860944044084) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 1103490772168654896) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 972867685371740196) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 1044953873959813188) (lf 13221666949)) (node (lf 1400875) (lf 7527091322972686172188) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 8412697184591615311930) (lf 129207314768067) (lf 129207314768067)) (node (lf 974899) (lf 1044957168736649228) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 102263910203450) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 8634058121173113978952) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 828750302432985110) (lf 3547567) (lf 3547567))) (node (node (lf 5972959257) (lf 1117012562409111563) (lf 5972959257) (lf 5972959257)) (node (lf 1414162721943142426) (lf 102260219002932) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 9150639022727563657306) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522871) (lf 7969732118148251156512) (lf 3522871) (lf 3522871))) (node (node (lf 106113677910173) (lf 981886979388424216) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 8412580088802280210486) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 1103512763877933126) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309935) (lf 127555698212902) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1269899) (lf 900814492802809900) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 8265006121918684200988) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 8043699256020504772672) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 6125039689778361270292) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 1035933476472012864) (lf 10134659219) (lf 10134659219)) (node (lf 105564995944592) (lf 9150449846254446313516) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526963769429) (lf 8486484170782192386124) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 7305676347593705472022) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539877081226) (lf 864776894657298456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787617948) (lf 109956934729780) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101313240) (lf 1103473178103300116) (lf 15101313240) (lf 15101313240)) (node (lf 3342661) (lf 1044942876427452448) (lf 3342661) (lf 3342661))) (node (node (lf 2886000675) (lf 981896874993221656) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 1053942375477051446) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899593) (lf 7969660049559096819724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3449251) (lf 127555698245674) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 102258473893899) (lf 1044957171152568368) (lf 1138821)) (node (lf 125905692565667) (lf 1117012562409111576) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 7527136375461634375738) (lf 5436416071) (lf 5436416071)) (node (lf 1071986469458493610) (lf 6125039685380314759180) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385041) (lf 9060401204) (lf 385041) (lf 385041)) (node (lf 130304007577765) (lf 1035913683047972892) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 8486511185782886891584) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 7969759133148945661972) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771907383428) (lf 981896874993221643) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396180759362289702) (lf 1116987273641623596) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1794139) (lf 1026943867054456916) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 7969885235038023893014) (lf 3244321) (lf 3244321))) (node (node (lf 846764701413228692) (lf 1008900880973791256) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926222913568) (lf 123151745466420) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 1103512761596231716) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 7969786163542802956324) (lf 3539285) (lf 3539285)))) (node (node (node (lf 172037) (lf 128651921014808) (lf 999917876880851032) (lf 172037)) (node (lf 127005875298467) (lf 900805692213329948) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 8412634134196832010298) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943847) (lf 7305703363693911605260) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 100064618528822) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 837764092583641132) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1035937872303784008) (lf 14698569875) (lf 14698569875)) (node (lf 1958111) (lf 1044942875622146068) (lf 1958111) (lf 1958111))) (node (node (lf 86871553228934) (lf 136347495596043) (lf 86871553228934) (lf 86871553228934)) (node (lf 136902151184567) (lf 9150638997438796218412) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 1035951066443415638) (lf 794709) (lf 794709)) (node (lf 3375405) (lf 7453250302382673575962) (lf 3375405) (lf 3375405))) (node (node (lf 1302683) (lf 128649974415384) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 1117019159478976564) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 134705745100848) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 828759099599880230) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 85767544340491) (lf 127556637032518) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 8486322014807327686684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058123378647646346) (lf 8634085135074296856634) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1666396739890462770) (lf 6493929535256949604372) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 1035930175722176523) (lf 5436219409) (lf 5436219409)) (node (lf 4362477615) (lf 8633895976193365557292) (lf 4362477615) (lf 4362477615)) (node (lf 1777753) (lf 9150593976835685220424) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 6125057705276382412822) (lf 3227913) (lf 3227913))) (node (node (lf 85231410240267290920763402) (lf 1035951068658057312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 1116994970222805044) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321375) (lf 8634112177562782056544) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 747685504442744864) (lf 3473723) (lf 3473723))) (node (node (lf 123705863938193) (lf 1026926274868150296) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115943860034904068) (lf 8043681236124437119030) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941383) (lf 5534689831825006821388) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457393) (lf 891803991053746214) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42334217805837) (lf 94567328825388) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 900805693153017884) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049612) (lf 105558888316992) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121147479) (lf 1044923084412551188) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 918844280247222283) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 8043681230626878980140) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 8486511192379956658252) (lf 66526426865689) (lf 66526426865689)) (node (lf 3277077) (lf 7969786155846221561878) (lf 3277077) (lf 3277077))) (node (node (lf 2214830107) (lf 85767678558232) (lf 2214830107) (lf 2214830107)) (node (lf 1581243) (lf 1035937872303685684) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 1103472078725873686) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 972865486348484640) (lf 3260743) (lf 3260743))) (node (node (lf 15235063971) (lf 1117004865827602456) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512367419458) (lf 1026920777310191670) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136355080093896) (lf 6051207673089068548108) (lf 136355080093896) (lf 136355080093896)) (node (lf 3187075) (lf 909828291610361904) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 112155286503435) (lf 107764488208452) (lf 1204359)) (node (lf 1026915284114751620) (lf 774704901304713244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286981) (lf 7527172404258653405242) (lf 5973286981) (lf 5973286981)) (node (lf 15906726093) (lf 7305649320498383061004) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 123154362794036) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 8265123215508996046876) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 918844280784126024) (lf 5436448841) (lf 5436448841)) (node (lf 1121531563521933528) (lf 1044931880505704468) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10470203524) (lf 1117004866834595916) (lf 10470203524) (lf 10470203524)) (node (lf 12416639155) (lf 8265123224305089069100) (lf 12416639155) (lf 12416639155)) (node (lf 122610245066907) (lf 1035953265466703956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 1044946174291296278) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 1116987273641295896) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 1008926169741606964) (lf 12953526449) (lf 12953526449)) (node (lf 1603336999258325028) (lf 1103490771497566246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178841) (lf 891813892295540772) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483134469) (lf 774704900767711243) (lf 130857454469230) (lf 2483134469)) (node (lf 1035927981061849222) (lf 981870486713958428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 1008908577555513402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 882806691430170636) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 1035927976698888203) (lf 1695919) (lf 1695919)) (node (lf 1450159) (lf 94563637559340) (lf 1450159) (lf 1450159)) (node (lf 5704933397) (lf 1008916274136924232) (lf 5704933397) (lf 5704933397)) (node (lf 3227907) (lf 909808493958610964) (lf 3227907) (lf 3227907))) (node (node (lf 18143619768341) (lf 123154362794070) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644513974) (lf 100061195714612) (lf 16644513974) (lf 16644513974)) (node (lf 696349) (lf 1117019159478976598) (lf 696349) (lf 696349)) (node (lf 3522861) (lf 101165405175834) (lf 3522861) (lf 3522861))) (node (node (lf 1826975) (lf 100061195714584) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 8043618185729653817398) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 16443179088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 1044931881713664038) (lf 3457383) (lf 3457383)))) (node (node (node (lf 598041) (lf 981870486713761803) (lf 127558247759952) (lf 598041)) (node (lf 129205167038635) (lf 837755298235498524) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448843) (lf 900825484228100160) (lf 5436448843) (lf 5436448843)) (node (lf 2007219) (lf 7969669061156398088212) (lf 2007219) (lf 2007219))) (node (node (lf 96767761850508) (lf 105562176651328) (lf 96767761850508) (lf 96767761850508)) (node (lf 532529) (lf 8043618180232095678508) (lf 532529) (lf 532529)) (node (lf 48934106603545) (lf 1008918473160163404) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 738672807629848598) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 1035953265466703883) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 981890277923356724) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 9150639029324633423974) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7305703374689027883040) (lf 3408193) (lf 3408193))) (node (node (lf 1008894837821505680) (lf 109956800512024) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 8043699250522946633782) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 6124985642184786214924) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391859) (lf 127554489548838) (lf 3391859) (lf 3391859)))) (node (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458380) (lf 8486403079600620503068) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465227) (lf 1035933474257272896) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 828752501322055700) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 109960223178824) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 8633977040986658373676) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 9150639015030982262860) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227927) (lf 891813891356016662) (lf 3227927) (lf 3227927))) (node (node (lf 2214830101) (lf 1035913683047514136) (lf 2214830101) (lf 2214830101)) (node (lf 12550856879) (lf 1008918473160097844) (lf 12550856879) (lf 12550856879)) (node (lf 7181492323) (lf 134705744887830) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 7453232293481722200100) (lf 3195211) (lf 3195211))) (node (node (lf 12013887651) (lf 125351037141016) (lf 12013887651) (lf 12013887651)) (node (lf 127007083520195) (lf 8412697182392592056374) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 7231799293808627335180) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 100064618266635) (lf 127555698294832) (lf 100064618266635) (lf 100064618266635)))))) (node (node (node (node (node (lf 155659) (lf 85771235328024) (lf 8191246178216592326704) (lf 155659)) (node (lf 29140078338083) (lf 123151745466392) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035941177416278150) (lf 8634085132875273601078) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130307900137643) (lf 6051225687487578062860) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552966797) (lf 105557411659787) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 8265060165114212745244) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1116998268757917760) (lf 6375989323) (lf 6375989323)) (node (lf 2023607) (lf 828753600833699860) (lf 2023607) (lf 2023607))) (node (node (lf 46731190542357) (lf 1026930675263766600) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347856932) (lf 9150503889449974857772) (lf 169328347856932) (lf 169328347856932)) (node (lf 136904298930377) (lf 128649974693972) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162395) (lf 127555698081814) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638235) (lf 837764092583575576) (lf 103914654638235) (lf 103914654638235)) (node (lf 1499311) (lf 119852807913524) (lf 1499311) (lf 1499311)) (node (lf 15369789603) (lf 134702523744288) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 7969759141945038684196) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 9328836632) (lf 999907981276201030) (lf 1597579)) (node (lf 3691307043) (lf 8043555121041219354652) (lf 3691307043) (lf 3691307043)) (node (lf 128107668906181) (lf 8412616119798322495546) (lf 128107668906181) (lf 128107668906181)) (node (lf 1067481769849749676) (lf 7305658327697637818380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1302673) (lf 136348502523956) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 8486511165991677591580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 8486421118188385828936) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 972878684514615316) (lf 2007277) (lf 2007277))) (node (node (lf 47830836371475) (lf 123154362794068) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 8412724198492798189612) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489179290) (lf 1117021358502264916) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424553) (lf 6125039693076896153626) (lf 3424553) (lf 3424553))) (node (node (lf 6375596059) (lf 112155286732824) (lf 6375596059) (lf 6375596059)) (node (lf 106115557105825) (lf 1026943867054456884) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307766132933) (lf 1103478677137915946) (lf 130307766132933) (lf 130307766132933)) (node (lf 3318163) (lf 891802891542118436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 819740903416971292) (lf 1044946177378304068) (lf 11074117765)) (node (lf 401447) (lf 1116978477548339228) (lf 401447) (lf 401447)) (node (lf 129206375243971) (lf 981886979388653626) (lf 129206375243971) (lf 129206375243971)) (node (lf 24696963120) (lf 7305793435686459179020) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473613) (lf 900822189384204346) (lf 3288473613) (lf 3288473613)) (node (lf 1433767) (lf 1035922479140732972) (lf 1433767) (lf 1433767)) (node (lf 12544182333624451366932) (lf 8265123239698251857992) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3449251) (lf 828747003898052630) (lf 3449251) (lf 3449251))) (node (node (lf 2214797333) (lf 1026940568519524363) (lf 2214797333) (lf 2214797333)) (node (lf 172627285393434) (lf 1053942375476805684) (lf 172627285393434) (lf 172627285393434)) (node (lf 12913153249393756520526) (lf 9150612001129799385178) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3522869) (lf 6125057710773940551712) (lf 3522869) (lf 3522869))) (node (node (lf 87046200935750735069642768) (lf 1116992771199516696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 864791189650931766) (lf 15235375299) (lf 15235375299)) (node (lf 135805726957799) (lf 1103512763743715396) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539307) (lf 101166210482214) (lf 3539307) (lf 3539307)))) (node (node (node (lf 352267) (lf 819749693805658123) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 7527136358968959959068) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436448781) (lf 8486403099391829803072) (lf 5436448781) (lf 5436448781)) (node (lf 1859763) (lf 828747003763834900) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1008911878707740736) (lf 5570207763) (lf 5570207763)) (node (lf 97318457409680) (lf 8043645201829859950636) (lf 97318457409680) (lf 97318457409680)) (node (lf 48934106505241) (lf 1008918473160179788) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 7969741119849947774998) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 774704900767711256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559213) (lf 1116998268757737524) (lf 12953559213) (lf 12953559213)) (node (lf 6510223393) (lf 1103512759985618956) (lf 6510223393) (lf 6510223393)) (node (lf 3178821) (lf 999900283084193824) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 1053952271081603096) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1008906378532257846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835916005) (lf 7305577262904345001996) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375481) (lf 7969786166841337839658) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 9328558104) (lf 972874282441506864) (lf 548899)) (node (lf 6778429477) (lf 136347495612440) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 9150620988537844842550) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 7231817308207136849932) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7527046286980976582794) (lf 9060384820) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 981870486714220572) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 8634058116775067467840) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 1044926382947483668) (lf 25233924214) (lf 25233924214))) (node (node (lf 83418980732527781374738436) (lf 1117002667811340360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 1026915279752036396) (lf 1499191) (lf 1499191)) (node (lf 16644776136) (lf 1035947767908483156) (lf 16644776136) (lf 16644776136)) (node (lf 3326235) (lf 882787995705966614) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638221) (lf 94563637493784) (lf 103914654638221) (lf 103914654638221)) (node (lf 21475369008) (lf 128649974677556) (lf 21475369008) (lf 21475369008)) (node (lf 15772442819) (lf 134702523777060) (lf 15772442819) (lf 15772442819)) (node (lf 3391829) (lf 7305703376888051138596) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7158066364012550996100) (lf 125353386082328) (lf 118759604551760) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 819740897712701468) (lf 6912663591) (lf 6912663591)) (node (lf 127557845983430) (lf 918836584202731578) (lf 127557845983430) (lf 127557845983430)) (node (lf 7449927727) (lf 7969759128750899150860) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433739) (lf 900819990092513334) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 9150620974244193681436) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 981894675970031688) (lf 5839151123) (lf 5839151123)) (node (lf 16577847519) (lf 7305793440084505690132) (lf 16577847519) (lf 16577847519))) (node (node (lf 10256777044239291973655) (lf 126450682986507) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16577388711) (lf 8486529189186280128556) (lf 16577388711) (lf 16577388711)) (node (lf 745557) (lf 1053962166686400598) (lf 745557) (lf 745557)) (node (lf 3244331) (lf 828753601236353050) (lf 3244331) (lf 3244331))) (node (node (lf 1319071) (lf 123151745187864) (lf 1319071) (lf 1319071)) (node (lf 4765294659) (lf 1053967664244621364) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1103492971191943216) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391845) (lf 127554355331108) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 918820094950866972) (lf 1044957172494745668) (lf 13221798021)) (node (lf 58827831877675) (lf 819740899725983772) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 9150566947541339553850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 663569) (lf 981886979388424203) (lf 663569) (lf 663569)) (node (lf 3288719405) (lf 819749695819005996) (lf 3288719405) (lf 3288719405)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 720658409120333846) (lf 3383707) (lf 3383707))) (node (node (lf 10330573015638421454868) (lf 1117012563684425818) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12685107371) (lf 981886979388424244) (lf 12685107371) (lf 12685107371)) (node (lf 15101321435) (lf 8486529217773582450784) (lf 15101321435) (lf 15101321435)) (node (lf 3359035) (lf 6494001599448057430048) (lf 3359035) (lf 3359035))) (node (node (lf 123705863954589) (lf 105558753935384) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 8633941017687197483062) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 16443572304) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375473) (lf 1071957877524906022) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1400971) (lf 918828887084204043) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 9150449837458353291292) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007269) (lf 828750302298767380) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 1035933474257109003) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7527172396562072010796) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 8634058123372137234508) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326223) (lf 7969759134248457289750) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 900805692213133336) (lf 1286173) (lf 1286173)) (node (lf 12953542839) (lf 981894675969933364) (lf 12953542839) (lf 12953542839)) (node (lf 123709958062240) (lf 1103478675661520916) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162439) (lf 891800692518862880) (lf 3162439) (lf 3162439))) (node (node (lf 11208532131) (lf 1008918473160097816) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 1116992771199762486) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1117020816129425608) (lf 8191020978444014092300) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3473785) (lf 891806190077001770) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 105562176487448) (lf 1071984266475061296) (lf 1204357)) (node (lf 125905692565637) (lf 1026943867054456856) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973286983) (lf 864793388674187322) (lf 5973286983) (lf 5973286983)) (node (lf 1062978719843958954) (lf 828750301761896460) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647185) (lf 5771788299) (lf 647185) (lf 647185)) (node (lf 103915728511117) (lf 1053928081825890332) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 8634085138372831739968) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 828759098391920660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10470203538) (lf 1026932871938015243) (lf 10470203538) (lf 10470203538)) (node (lf 1396180759362289686) (lf 981879282807259180) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6107586635) (lf 1035951066443415636) (lf 6107586635) (lf 6107586635)) (node (lf 3277089) (lf 1044943975268007958) (lf 3277089) (lf 3277089))) (node (node (lf 846764701413228684) (lf 1026915279751708696) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559225) (lf 125351037157428) (lf 12953559225) (lf 12953559225)) (node (lf 55531981545509) (lf 1103478676869480486) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 8191147092427720228900) (lf 3359063) (lf 3359063)))) (node (node (node (lf 303109) (lf 128649974185995) (lf 127557845844056) (lf 303109)) (node (lf 127005875364007) (lf 918820090991247388) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 9150503897146556252218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 7453277316283856453644) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 100061329932299) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 864785690750517292) (lf 7449468967) (lf 7449468967)) (node (lf 119860928987282) (lf 1053952271081701448) (lf 119860928987282) (lf 119860928987282)) (node (lf 16510730462) (lf 891794095449096212) (lf 16510730462) (lf 16510730462))) (node (node (lf 100065692762246) (lf 136348770959444) (lf 100065692762246) (lf 100065692762246)) (node (lf 12886417590) (lf 864791188308672564) (lf 12886417590) (lf 12886417590)) (node (lf 794701) (lf 1053965465221333078) (lf 794701) (lf 794701)) (node (lf 3391789) (lf 828759098794573850) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 136347495333912) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 1117021358502264884) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041038983332) (lf 1103512762401538096) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359079) (lf 7305703377987562766374) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 85771235786780) (lf 1044953874094030918) (lf 1630343)) (node (lf 102816082665643) (lf 8633895967397272535068) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634058124478159274122) (lf 9150593969139103825978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023669) (lf 828744804740546580) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 900825487650652224) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 7379535393577343860780) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348821) (lf 8634112164368642523208) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 6272631657866327261206) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 1035951066443415563) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550824107) (lf 900825483422728244) (lf 12550824107) (lf 12550824107)) (node (lf 14967070927) (lf 9150621011627589025888) (lf 14967070927) (lf 14967070927)) (node (lf 3522875) (lf 7969741125347505913888) (lf 3522875) (lf 3522875))) (node (node (lf 123708011454621) (lf 1053947873035026456) (lf 123708011454621) (lf 123708011454621)) (node (lf 112713432342723) (lf 8265042165009354391606) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 5682263784414951669772) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 7969885243834116915238) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 8043681221830785957916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062962225558880396) (lf 981890277923520576) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 109960223162440) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 8265042159511796252716) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 8634085144969901506636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326229) (lf 8191147084731138834454) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 981870486713761816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581239) (lf 1053952271081603124) (lf 1581239) (lf 1581239)) (node (lf 6913040483) (lf 1103478675795738646) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 127554086895648) (lf 3293511) (lf 3293511))) (node (node (lf 11476983971) (lf 5772050456) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347394) (lf 1035927976699150390) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 136355080077512) (lf 6272568601973985820684) (lf 136355080077512) (lf 136355080077512)) (node (lf 3219847) (lf 101166881570864) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 9060384792) (lf 127556503666756) (lf 1335431)) (node (lf 125355399856260) (lf 7084324429206577840156) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973352521) (lf 900822185693216826) (lf 5973352521) (lf 5973352521)) (node (lf 15906726061) (lf 7453223273088327909388) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 125351036878859) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 8412697168098940895260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 918844280918343752) (lf 6510223437) (lf 6510223437)) (node (lf 1121531563521933496) (lf 882806691967041556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 47830433718291) (lf 1117004867103031372) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 8412697176895033917484) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245001371) (lf 1053967664244621396) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 972859988790345750) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 100059182432280) (lf 2214846491) (lf 2214846491)) (node (lf 12953526433) (lf 1026940568519524404) (lf 12953526433) (lf 12953526433)) (node (lf 1603336999258325028) (lf 1103492970520854566) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 101166076264484) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630618117) (lf 85770967089180) (lf 7453376426261984362564) (lf 4630618117)) (node (lf 1035927981531652230) (lf 1008892084880834588) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 1026922976333430842) (lf 113813212455107) (lf 113813212455107)) (node (lf 16040911023) (lf 891813890684928012) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 1053942377423388726) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 94563771777068) (lf 16040468655) (lf 16040468655)) (node (lf 5973385285) (lf 1026930672914841672) (lf 5973385285) (lf 5973385285)) (node (lf 3260675) (lf 7969903248337021779988) (lf 3260675) (lf 3260675))) (node (node (lf 1677910037) (lf 125353386082390) (lf 1677910037) (lf 1677910037)) (node (lf 136352328261814) (lf 100061329932340) (lf 136352328261814) (lf 136352328261814)) (node (lf 630813) (lf 8412724223781565628506) (lf 630813) (lf 630813)) (node (lf 3375413) (lf 999900282681540634) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 100061329932312) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8264979114614571089974) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 134704671424600) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 8781442903887011250214) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1188989885655154692) (lf 981870490002604060) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 129205167055019) (lf 8043618171436002656284) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 900825484362317888) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 1044917586854330388) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 105558753935371) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 8264979109117012951084) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 1026932871938080844) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 7969732112650693017622) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 1053968763756265483) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1008911876090232884) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690018385) (lf 1103463281961631756) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 7969786161343779700768) (lf 3440961) (lf 3440961))) (node (node (lf 1008911880453079196) (lf 109956934729752) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112713432342661) (lf 8265060179407863906358) (lf 112713432342661) (lf 112713432342661)) (node (lf 8781695141208057757862) (lf 6272559594774731063308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473779) (lf 8191327237512327004198) (lf 3473779) (lf 3473779)))) (node (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351104630041640972) (lf 8633977032190565351452) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465223) (lf 1053947873035190336) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 7305649324896429572116) (lf 2040055) (lf 2040055))) (node (node (lf 7748434236364146507923) (lf 109960491614280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9150485875051465343020) (lf 12282388627) (lf 12282388627)) (node (lf 103972048137830297584173128) (lf 119852807929940) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3277079) (lf 909828289865531414) (lf 3277079) (lf 3277079))) (node (node (lf 2214830093) (lf 1053928081825431576) (lf 2214830093) (lf 2214830093)) (node (lf 12550856863) (lf 1026932871938015284) (lf 12550856863) (lf 12550856863)) (node (lf 7181459523) (lf 1103472078994309146) (lf 7181459523) (lf 7181459523)) (node (lf 3244363) (lf 7969741127546529169444) (lf 3244363) (lf 3244363))) (node (node (lf 15235113123) (lf 126450682986520) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 8634058111277509328950) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098538) (lf 7305586270103599759372) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 123154362793995) (lf 7305793455477668479024) (lf 123154362793995) (lf 123154362793995)))))))
set_option maxRecDepth 524288 in
private def p33057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f32258c7cb09611e963e587a48f3f1f2c3cf47178f961c5a35dc7f70d751da63fb87688cab1f8c32a47db8fc219523c6c7df0ca91b0e3ed865489631e3425840118d86004235fc6bf00211af635e80108d771aec00846b98d72004287dc0e921f542d603790b4a16f01bc85b46a38cda1a8a227c071089d02460358090811b01ac04645b18cde16c211cc05504711146038845088ab01c422a424180aa090211ec055047908ee02a823a847f015411f426b80de09aa131c06f04c50996037826484cf01bc133507580de41d2134c06f04d11a76336869c8807015c201413b80a604ea045c06b011502260358088811f01ac047413580a604d22d7c66f0b5d16de33785b68b6719bc2d945b58cde16d234fc66d0d3d1a8633686a0a0d301b4834416980da05a20b3c06d02cd101602b8404880f015c2035099877e42628ccc6210d59465e0a681c68e43014c39051958b1e00ba8c9c7450e771f5c39d5191835a04e2099c053035a04ca8c7c36720d946363128470a31706c48c4c6ad06ce076a8c3c045022546160c68045023944ce0d8856b03b9102602b84088e1b44cc38647818eb21e02383c7f50e0d460e070813d02554606153917f81b20baa8bec02b07d945ee1079072a2f306b405f5177805a0fb28bac1ef043d41de03790768dd7125c2f240a18dd60282883d10700f545ce15f82ea8deb1f2c37a51718ede1b42362c0690d8a45828b7c7d90eca1d8c1ca4115809a04528b6c7710efb1fdc3be516b80de0ae405f445380e2114a882c0a1220a04b222bc07108ad45a620d84a2a2cf02ac05e82e6a2cb00cc03d516381560baa8b0c47d076a457e20a83f6a2bb441c03b46ef8dde02828adc1430259456636a87868dcb1b9405047dd8ff21f7432a5157876e0f9a8aac04b0225454e1c682eaa2a302e417546e78022028437386ba8e671e9c399514f81da453209bc053026d453602981bb0269452e08381051699451602980ed22891dae3f2876aa29307c4152514780a645160d681348ef31d643bc514381da0462883d10701414506023828b227f07c410c513da2460e52880c1ef220144ee061807700be44e636a86dea26302e4898425180ce09423a0c7f90e8144de16b8394a26b1d8c34987650fe51d463fc8750a2671f2c3985131814e0baa897c2f321bd44b634d8340a257036c17551298f161d64371512780960462892c0db05760baa886c06b01b20a4c88651238fd61d7a890d121136a2e3c0838a44a24344840828109152d4486500810b12fd447e3a287298fae1ca2878c0a121e2017a3c9c10b17d91b2e36587928e9f1d3c3fd875b223b0b741c747eb8fda1faa376c6ed01411e3e3fc878ea2370bcc18446cf871e1b3c3a7511985e60c1a877c0d721dd1bce37987f70da51cb612980a10dce1cb2395c7f50e551c7e3f2871ea22f06e41928138a22b1c5436ac7e50da904e60298138a22702848828130a2231fec3a7510f860e437434747418e820c1a36ec7f70db9425e32a90970f5944360238088a2171fdc396510983ae0eaa883c6e50fea1b6a362c77901421b1437746e98dd202823b9c7e50ee5440e88180a08dfb1f9437e51058dfa1f9437451038dd6428c09550ef80d6063487746f98fea1be2878d0f10da144061638055064608e287fc7cb0e1943f61cf81daa1f70694095471b8fea1c6a384c7f70e111dbe3fa876e8dcf1fdc37350f98dce028287bc711038d05ae036816a8e4303b409946ff8dfe1f2c39050f58e2643ce3fb86f2a12f1fec3ed422380de088a391c071212d1b0636087228f831fe43e042238586099a10dc21b0032088a0b6c06d01ea05b2878c7f50dc943be0228088a1db015416381ef04711f5602a82c703de08ea364c6c90fa943ae1238646a1d3015c1db8404a1cf006c0168218a1cb01b40b6474d892e15b2366c6cd0e994336866874ea1c707e40fd866aa1770da485d46cb8d961fc2870c07f08f1437e18490dd8fd2436e3fc87408d8f1fac363875f071d4366166838ea1af1a0c33683350d41435684d802e8d9f1b3c3ad50d3838a0e42868c317219f1d6c3a4c7fb0e911d0e3a183910d8e1d7a866c7fb0e7d432e5938535161d43260928316a18f0bc41178314a18b04940a747058d961c12861c1d70ae51e5e3fd8796a1831fb43a150bf805200ac2c950bd80fe07540cb50bb83a601fc0cb50b98cb241e285bc2c304c542d61608264a16718742248470a163005c01583e6a15f0d7c03781f105860992840c3bf210142b60388491077e115a855c36306bd42a605380ab0ab5429e1b386ac8803015c20050a58eea428e3e586fea143100c84fc5c50b9a19aa84ec0b1016e00ba84dc1f303ea19aa84cc0570922100284bc49308ad421e2099086a12b015c34e86810811424e34d8512a123126c05f508f81e612da846c1b10ab51a8e34086a28f4300ac08d41e58fea1e820efc1e5014e077a352c66d0d49422e336867f0d41422606d83a905d5421e23f80050992157c1fa908589461dbc3fa8782a10719fc34285eea10301c4248844ea0ff189432d907d86d61ab283dc65b20f30da43565077858a099a83ac1f704c541ce347859b20e31fa43d7c7f90f5d41be32d906d8c4a1ab2835c67509d21a42834c0fd02d1419e33b8690a0cb0b6c324506385f20d12830c2db04f1417e24e84a119f1) (ReplayFast.packedGroup 6 0x232953c0db254b06bc05f52a388d21ab2950c0db253f06c405f529d9d4a106c74f529b8932101a94cc2b905cd4a5e15c8283252b07c41315293835e0af41d0838aa5231684947d0710d1d4a362bc859ea2e3013c8f44f23a50202fc036835e9ddf117c22d8de49d8749542ff4e958c8e398636487ee9cb345c41fa4e539cb2394c09f814b1e4617ec7774e539d2a051472985fb1cc13a5674a85fb1d854a2e6f681451ba94a2630c861d089d4a1e3c0801086370cdc35043138626193418d52858066117c03c5283834a03a40aa51b3808646ca940c06f058602fa93fc61d0c251bce20e84c30de6017a93ec0e101d2375a379c6f3021d49ee07d90e4a4f31d741c852778b56087a2c5c58b24eb1a24335527385c20d9c3128081054949c615681eb04de094a937c1b301ea04ea931c49124c549b60da835b05860e2a935c29905db036404642e585da02a4172475fa1821d7a934c0870335499e2bb859aa4cb1ea43d6411d8aee1b0a08bc11d002e045a931c3bf080549863d587c287df0c2c328859e87cb0f9400d83eea4bb0124235925b87720f9a929c08702c60662891c7b70e6925863a990c12235257e12e90aa92bb160c30849578892148a4a5c1630a49250e2c3802e90030f7423c47578cde46621c9c5870b0a00ba1a4d25d12ae0e4c4a5854f069249744ab83931296153c40080610ead24be16c827c92330d8c35648ef8cea1a4446ad123072122f60ea81cf017d1d5e3ab9261123121f616d827c8eaf112429392530a450d26930891912860d24330852312960e4e297892e8693257c92e895700ca01a403386b70c5218043e187c70fd61d8c3ab85710ada496c1a481bf09aa23bc46a839307020b6c45e887d20ce18941b191bb12c1250e4af89430d6e125416586409287498448c86610cae19c433f894312c224bc29784db12961a4429287e90ea21f044ae52618a7624ba929c661036a1adc165865b0c3a18e435680bf06a2489c0ea857092bb01a4033860324a219444ae86210d5a494c1a888d4a4bf0974309525d8a6a24ba92dc06500ce0d241ba88d4a4b30bcc1a5525783e20992928c06900ce494292ac7eb0f85494e0328067069549462bc8602a49f1254320448980d21224372524d80d6035c05f524b802e0862924c06b032d491e3558470a48b0edc21084008f1b17043de878ca4870124045524188a6115c1dc8478a47f012c10f523d8dba1dc291dc03b018a48ec3e686f90db548ee0bd8076a47319bc10f52378b12184291ac03908220fdc8b8d17100bd48ce0d980f502cd48c63128476a45f0af4173471380ee1c4c0e3522d8b560fb2915c0ef0356060c0b35229819200fc232807aa3c3186c8f0522782ce05ac07e8522a44b011408c5223874206bc0f15221837204d28cac03302e601e275fc591232917462e885d50cd5396672c813f02963c6a72cce59028a3afa90fc2bd05d1487634386b6a2a345440ed521b8a0e0d021e1c3c3078219aa90cc3bd07cd0e9e1d386aca42f063c3565215857a036c1d082e2a427108c201521189021b92907c053037202fa906c5ab0bed0e8e1d186aca41700cc20d846500be482689c8078a40f06ec09d52058c3a185a867d0cf071d480e31c86b6a1ef1be487b52018b0616ba192c1b9057a0e74192838aa3ff0afc173517980a645e28fec0b903b547ee1d082bd225547e60de838aa3ef0af4175437386e602fa8fac2950c2e07d42c1821ea12306f484851f38b12185a8f8c3af07e947be30f82a6a3db013c1f351eb826a00ac20047138dba1c4a8f4c3bd07d5479e198832d0cd5479624b8408a1230b2c84851e3892e101a8f0c5830c2d477e8ac84a2a3bb44540e351db892e10028ecc70702ad475e0148118a3ab0bcc1a251d388ca01e28e8c3eb0c4211d28e7c4a72345473618390db23971d741c751c98ad2071a8e3c423080147162e48408a38716ac8cd51c181ae076a14ec29d05361ab28dfc3b7080146f634d850ea37719b435651b9899e04c28dbc6e521ed46d63ab8654a367130c08751b1a3420e2a8d7c10f0deb1bd435f51ad876e10228d5c01f0431428638f90a0a3530d0c1c551a7868605528d2c66d0675468e361873ea3430b2c35b519f861e0cda151c3af07ed0a7e15186ab053d467610c81f50c2d466e1db842307d5460e3c184a2a2d3011c06b829b22cb063c044515f8c3a1ab23edc5ab07d51e6e3cd87daa2b706e409c513b8c3e0a921dec3bd077619aa883c047053a11bc04650a1834e12043745095834e1b923fdc0ed02691fe60a190fa8fef1a6c2fa47f5808a450a3f6c01b0f411f9603191068fc7015c85046c5890a1b123f0c0cf22d11f7e031913a8faf19b484a47cd8342460a3e5c1a122b51f2623f915e8f8b018c8b247bb809608620aac06502a901ee031807a84a7019c129415780ca055a0acc06502b101de0318076887301a421c443780d210da21dc069087501e6031807884ab019c12a443d80d210f23d8c7ed0f751c9e3f687268f571fb43d847378ff21cda35ec7e50d791b963fa86e48d731fd435c477b8fea1f223b2c7f50ef51d8e3b287628eaf1d943ab47478eca1d1a39ec7650e791e6e3d5879a8f7f1f5c3e247bd8fae1ef23d9c7d70f651b0e3fd86c28f6f1fec3df47a98ff61eda3acc7590f511e2e3ac878a8edb1d643b647a78f4e)) (q (ReplayFast.packedGroup 6 0x4d1e9a39351866e422a9a3cec909f21a0c34e80b5014a004c00f93471036205c2f682eb043e4d9416e9354a68f02cc05281e3016a004c00f8f57048a091c76f821f0bda4d1c1758f5e9d930a5402e893f894220b2494c5eb085d1a5e02a8053028a053476444f99252015c49f84f9085e1a5c845493fa1ae1a7427c935126c124a614a80b3014a015c02a8013003e078c27c893f085e24a410785ed043e4dbc7a3935b0ad220b249fc80d113a138c44a492980ae10bc2f689511252135c49f536f841e029405a82eb00a6091c76c81450ac620b28e6c2f123994db616e83949213179c48484a126814dae2668ed4a46b0ebc91a500f910a083c4744fdd80ae01547bacf7b04923eda7a6c20f1e3d24262f385ed12113c7e9338ecfa5820c1a14ac0b3052a02940f1867f1fba1a7405a8ecf102e3c7c27c85ed0bd60bac417883305ba19243e887af24ce091441680550aca3d3a78fc0b5014a3c7c12382eb201d3c7e02a8fda9d9f02cc14a80a503c63f7478f8053028a05347674f1f9eea014c0a18f1e9dbf014c76f81431e994d7e123814b1cf54d6e009801f043e3d5c9ae935f09c6227410789509eaf01540298ee702863d5a14ac67f052a3f7402a83350d3a4d6c9b08fdaa6d30ea49b3c2491f754d9640680550026007c10f882f041e3dfa9b1c05500a605140a58e50a6bb0154029935ca6c3015c02a80530026007c27c85ed043e4d7c9b0880d105e083c76a84cd1ef54d86009801f043e015402984e3117222744a88125041e3b529afc013003e087c02a8053104a225449f820f26bb051476a535b9fba19fc34e8295066a4d6c27c93518bd64d4445a44f9a6ba4d7c49e84f911f94d7e27184e712094d76416881b09be2092496c92d045e22c29adc2951fba014c78f83350026007c33f8247048a1a748078fad0752087c7ba85e7028625029acc67f0d394d5e1239355848a3e529a9c76907a14d464a084e3268322e4117895492834d0440848b5928208bc45a534fa69e050c0a38e56a69f39bc09f8ecc8dff08c437f8130a69b007400981189ecf050c7b3526986d649a29a5c16303294d2686d8308a68f241440d81c511ad396e0a181471cb54d1699883eaa687049447e5341845e20ca7eec2950d363f7299cc0b5014a0baa41fc80d2232204a3cac795107d404629a88dc9fbb02d405280551fba091c808839d05d50a5633680b5014a015499c8fc7048e09147fb8f9f05ce0e6414a4f6380ae014c77e81431ec54cfe419881b07e2209299ec0551f6a09247bc533b848e09147c54909915e08bc484533980aa3f1c05a80a505d6091c7fb5337927a14d44905335920a14d447b53338a6a22c2998c05700aa4cbe2c085e0852b0a54356532d80ae09147ce532b80ae091c7f953298026007c10f53278cfe0e7434f53258dae1dd420a83f5000a017a991c6650cd20802990c1b30269103e1d7840f07e94c7e3b5877e880712642014f618b1218627accf61048e3d6298ec6370b12176a98dc46b26330ee4227451d8a3a439298bd0e304714c561b286aca62714640ac531183521bb2987c3c70cd54c3605280a307720134017530b8a3e4202984c2b304614c1e46a8692a60b07642b8530386d64c060cb819b01de439297fc4950c120f1c228488f917a15c2429c853111e25ec0848a92911f041408589fc90a726c45208107171520fe401881f021620323cac795107e04244294795820e041444747918fd21ebc2cc464f8d0a1ada2cfc6730d190fbe1e683ef098e193c329859f25820c221f7c7910f2a1ecc3a383eea5fb0f3497dc5790b314be697c87b30b36192c328868f21ba0c2a97cc7450fde0c2c97bc64d0d1d4bd60d7928088ef112423b52dd8b024b7292dc5b10b5e013c92d52f38b06096430952f18c5615f42fe52ef86d6189404382a4a5db01fc85e86ab08e94bae1ec83e1005d45f600b917ca5d3083416b8280a5cf012404851f380e201bc8f952e58f561f4a971c6810d3d4b868608306a5bf3fb472282711ff94746038806b004e00548e88472a5bb17a42d752db841a1682701c07100da149a6fed2db1c06116c6fe52db88be118478752d985661b9296bc3050cd54b56038806b0c3a11d2969ce6f1cce05cc6f152d1a1b6446a967c309259b1d1c3f98690a5970d9c964c66f0c461ab2963c06b00de0a9414f862325754b1633b9072a587166c960c7b30e89443e17881050611248e1788308908f0da4035806d108d22ce105889385e2443a42dce6b02e6376a42bc5790b35212e038806d0a9e149a423c1d7032d201e4038369108701ac011801500da208e08c8198900f201c42588470a7a22ca403c8071086203c08588229087041c0828892900f201c421810910ad212e038806d124614f4297884b100e210c42f82f9061214a4293873f094a216c2a087970cfa049426e84d09247208c466889305f20c2439f87491246432633e90c8a57f01ac011801500da04640c945c38b8619aa95ec36700d600540378025214e48e415347bf849e0d2c2ff87bf0ea94aee00a8025043d1b3618b86cd0d1d1d2e3a8874a8d9b1b343f951398066017c89c87c4a57302bc05182e6a56f0b040fb823aa56b0aec95852b3809202320ffc1fd03fe19aa958c1ef0475484e1db9212a55f16f41fc52ad81d24412955c069090e1b92954c0d9050e) (ReplayFast.packedGroup 6 0x1a3a3edc7db124e138449047db89da136c49e4699a6ea1a3a14bc40b052e1a64430805300aa10547908ee50fb6091476e486180a6104420a8f0e8d3321e443082970822105434c904b0d36102c6bd80551fa6091c9b790008dcf0614045469990f221849c586e7027e21e44308297081600840098e110d324d1499f4e118816143c43c4dff82fa071a6e2c6c70d2536ee28f81689af73a2c6e2493f896e19aa43cc297082a105c208904900aa3f6c9be840b0fb64d82430c297082a015c02a93551f8e40cc1228f2d1f3d0d560d484cf02590a5e02b829706aa1f361f9902286ab015c14b902900ae0a5c02a8fc30026007c12292771f390a5e3e6829706aa21847968fdc90c30d5402b805510773f6412390088f9b015c389805727160e8a389d045083641521d1c3a3083e107482043a3a086106c829435587524ce214bc29700ae01547a9840b048a3d2c7b987db1ed6106c7b74297852e015c02a835527023f521aac40b00ae015420d8fdd06aa091c7e887db1fb10d5602b8fff0fb6402214bc2970dce015c08080a500aa0e8c38983551b763f0c1f9819b265a441c35643558e26128420f93a10dce051c065840b06aa06841ce81c70e2a1bf48cf87cc86ab015c0298d7b1e2a0d5478b471380ae408c1ce933887474e84373814710050d5634d936e852f1b9c02b840b014a004c35586a9052e15c41aa871302de05c441d841b07463844044829b1e764e347ee483b80ae392475b8f428e271b9c0a3880306d20dac05a80a51bfd0e8e35580570042004c9c38eb70a3e4e747234355852e15c435586e7028e040420580b300420074009807302f6200c1b2819321ca147c23a8eed08360f9c0bd81470196015c02a80531fa23c2c81f80e10342117c23e8e1a852f1b9c0a38035052e01cc0bd88790e26128402a80571faa24fc12391ab0522400a14bc83b06aa1b9c0808057052e064c7088e490942218214bc6a90d564e6c7ee83a3052d24fe02b80551faa09147d3435580ae015475b83551c4e24fc1238e34927f015402b8e270d521aac05a80a507460b8c12282911c3920ee373814700ae24fc81143558dce05ec75b88790d56051c01a80b300ae007438984a11dda059c1b1835510763e3c7f74eed80aa015c7ea80b5014a0dac1b4824705c6400a389c1a1019602d4052871310c209b41b48dff85c646ac7ee48798dce015c0298efd1e2637fc25088789d6f02cc052801d0026062c75b808890f31aac05a805700a6007c0bd886106ca0dac13188791dda3e3e13882730d52015c8d593a31f1d0a5e05a80a5052d3f769bc80571fba4e961228f8ea357004c8d553a3816a02941d182e2a7431b9c0b78794a73f05ec0628078a73b11d41f3539b8026007c14e8218a73309d403d53978b0216ba9cac7ef0d254e4e3ac8700a723091c6f0538fa71e015473bc247049239da9c7c0551d0b3a141228e7aa6df4dbc9c6c3a326714e2e34d840b0a1d4e2612790628d971b2c349538781660074872836502d14e1675084151d494e0e33a8690a703091c80150dfa1be1a3a9bfcfc9048e3fe29bec417082a416a9bdd2c10b414de616682471fb93ade1b181669d170084009866f07d51b9e9a686e69d134b3488d4e818fd2436c4914e7f883e3f52373ce8100ae3adc75d86e700aa3a2420587db048a39fa740c4151d82102c208841500aa3a2c7408eb2a6ef1a349bac6c30fcd4dce2c085b0a6e317dc2fa85810b694dbe05a80a50bee188c17353698aee16629b0c2451f59178e86d830c8bbf178c32f85dea6b702cc05281e29d031f6c1228e80a6ab408c9a5c41120391f6e01080130fb54cf699d933c9e5b16ac9944e1b80c600cc03c86df0db61bf4372822b025538467088f2d02ee386a708c17b02e238429a3c4490c210a5e14b82e2a68718940438478a66b0ed421b52ad834a4ab2897c7410fd120b610791188d2b44bc34944f98426168214ac0b3014a078c0914059852a13e402c882d0d361a5405a80a500ae015420a8fc305d64caa34ac4f900b220b49a18695266a1a6c05a80a500aa17ac40b82eb12820b747da4695a68613e441686950d360154029833305de4cd42f685eb101a20bc7a68832a68713e4416869b00b202cc052801d0026078c80cc11902453be63a1911a905b3be4416813f028602cc02c80a503c6007400981191ce93be60598059014a20b40f180531da6014c00e8013028e046472f4eaf86ca4d2a02cc059105b20b445dc535103d1ff601c805f07a61da436946e780ae105420d8eae8247014c9a7405986ee016409184f90a1617ac496853526810fce20a841b2031048e27c80590d360154029801d00263b8c09f81191d0d016627c829500aa014c7648edf0d32048c02c8ee882473b2427c82951dbe1a6409142298c46429a091c01d00260464029824700b23be472f83a9028e3b4a02cc01d0026046402b812300b204fc75d412380aa04fc7474059803a004c08c801f00b24cc410f813f048a3a0a02cc47f116a0494091811f0ffa22ec116822907e6033c02c86e69dbf19fc34f4ec98d060cd434f4909882a409a27cd359268e435c76484f9052a01540299355103622bc76f890926863b9a9aad34721ae13e42f685eb1dbe25049b24edfa68e13e402a8013003e422c10f8edf1eae4da47bf4edf848a091c76f83a91f29))) (q (q (ReplayFast.packedGroup 6 0x14b45865435841609e2a19c4ad161150c6a18852d0a662a42a18cd0b0a722a3aa17c6c70d1d4a3e94792faa85b0b34a00542b895a3422a14c52f199d509e2538d30953b14f454e54258a5e14ec67554238a5e14ec5bd53e182124f826a1c52f0a6a350a54ec52f0a6a2a72a10c04f07d5507e1789376a16b14bc29a8b9c99d314bc29d853519d140fe06b80889f0b3e1485a8495207d507625386c2a39f0bc48e7541b8a6a294aa0cc7a90fcd505e0df8390a82b15dc3399072a8270bc433d86c2928716dc2d883e312855046960830ca81f0d949f5844102c63ccc29286650cd242bc2da82c308d60f8c13281971046007c97a540d89b613c465e540b8a4219aaa04c10912dd501e109912fa25e419aa02c6910fd21ebc86d928d098a0c329fcc36502c64fe2411c07f1045500e3af830ca80306fc1ca53ff8cfe1ada9fec6730d1d4fee109930f85e20c1a799c3651e65410e1e2930ea083136c2768d32912f4104821889706ca058c41153f98a4a4fde32d86aca7eb19842925041805200ac8204a87950e4fd4541853715214fd629c853f19b92a1e29d85350a7a2a1a9f9c04701154fc6635853f14d14fbe960830aa7db080c18353eb896a059429253e9841e499a2c5c2fb0b154f9e1df849108a144be178912ea7cb1a042f253e3a2360c241788bc0a7c3178c34853df86ce46ea3e1c7c30f564bea487c297121d4f7614b88d6921b0a5c48653db857209aa9ecc029005609ac05e8456a77b02e405d93bca7af1d449eac15124b14f4e01593d1803604629e7c52d18f14f360848308a7970b341ca513da27a1a426c7c3411b1d4f263db87cea78f0f1c22b46998afa19cc34c53c58d0a16042f253c3892a0b149de53c18d0a17929dfc3c7077216ba9dec26b005a115a7c7c6731f1e4bc29ddc3dd25b94ee60d980f502d14ede10185b4a76b44bc34953b38fd21a3a9d7c5e70b024eba9cbc5e7272d4ec62bc827ca75f1a042ed53ada1820c329d5c73f060d44d689a83948bc7178c3f452618af2498497e53a9821604244b653a78ebe0e529d2c01b043d4e8e32b86aca743007c05a826aa73f0b8415450cda4b2433488c5261a4c2180a9cec3f10b7d4e6e283856c823b19e408e53998bd617729c6c3dd0b694e2e0278478a70f13ac26b8cc2a7031d1c1844e819d02419a9bec8d520cd4de61f182170b694dbe1f1847892f304240858978a6c30a5c444535585720baa9a2cea51cde1584754484d852e213299fc29711ed4cb626f8d06a64f07dc160826aa64b02a4053826b0052059a990c4eb09da135c662478d894e1e32989c4e113ed07860d581e0a61307c410f522d809e48b2088c043022138760658e1ca5e7033c99251978196465a362c0cf0d893c4e33a8f12924f187c49352af807a4e62953c1a726254a2624692aea3a703248e95255857a4a9a929c36524a5482e064920a8fbf00cc3ef4fd183f23f42745c04f1d15391e23e8e46a43b06dc6dd519f80764e7a8b2c61f25e543de07a93208f8b030c3e2495d8c36257275bc1b71d6d41d61609074912f225c821808ca16b114c228802d078a252c13450438032006c820c265017a114281fc6b70cc20d6c292502382c6149a7c2c6ab1e67058c454c5250cd20d7a451c06500ce496244bc0a90156099401684509107126c16280be910309141238f908f8f125c9224735842609fa300c1d70ae114762f3869f0d3a17742ed82c70646125c92285b3069b07bc11c427d841e166a13dc34d04fa09ea1a6c88d0a76224213ec62505b2219213dc27b1146187c30d861d0e6a219444f8f33111909ee28e87c70e7a09f413d834884fb14743e087d10c56191a13dc51d0f861eac13d88650c46189444f888d0af2225c2cc427b869a22a4031806704fa09ec76f820d0bce227a28ec34d115201a497892510692227c2f386231dbe09f4432434d80ca01a4033851d0c020ddc44086770d1e1fa439b87510e6a228c301865106ea0d34441473580c6019c39a4f338e721eac96d8897879e224239ac61f0c36219444f820d04f518063e187eb06ee1a3c33b88808a3b3e14451851d0f861fac3478675112d1476034806300ce4944301889f0c96188c347860110c909f6034806300ce1474454827d0e721cd43f587b70d1e192c30146018fd21cdc13e451d84da018c0339023066a14743e3873d04f914762fc86a700ca01a4033860125e2494430186290692227c2ba85e70d02193c99385dd037a0dd41bc8e350472438c79980290a39408e0318067110e09f4800c73b0ec20e3a7c2c06900ce187c30d82e510ca227c10d820d1f0a181c7c84fef841a499a088c4c302213f760148017043d3f4e06b91649fa30c7c11e4f8fa4aa1a427bac5830c3616c27b7d2890c253dae3248e610d253d4e33483329e971254162860d0c813d0e0f69308950b14bc5424f2da05a40f42fd8fec9e27136c25384d2950b14f429d8a849e1f25cc4b784f113013c2e4fc853312e51c4e20a87129ddb1a242c085da9dcb0d7c14190ae9dbb4b943234eb781fa1472745c2830b5639260f8821c9c8f0ec422d8436880717242014e3583ee42d2713cf75048e4e9270ec1a5028643dc3fc4e1ba43a0e2a708ce1118f2136c64c4e1189ae13846404d7b83de0902493c25d054121e6024808890c3137427184e91a351e4633985770f22) (ReplayFast.packedGroup 6 0x4b0a8e7c365005251b28d1c67d23464c3a685c6c30f5a215a3ccc1c50af21e641c08d0b239e2c762978b1ca39f07142bc87990702342c85ad0b50a5e084c6948bfb261e19f48e74d0b9a162e246808be7290e12b4a6dc67d05e2468aa43cb0d27f62f9a3ccc3750f31507619b8ede8f331e642bc8381038a058c1b2948705de0c0ca3a9225020206fc184873f21b61d741c88c791796321433e941c8f330e040b18579038a2e247c98b95290e2d0c4d7894b0cfa049425384dd05de15043ee879909a14f3617893cca9b3084c83054d78a5a14d458554d583c6489297cc5790bfd09fe10992f904fd534e10792c08e7b215c39e87b4a99314d45c541c586ea0712a5ac5350a5a3432960d30f2582215a8b7c2f121a7084c767cecf10ad43168b78648955352ec1c741c5a9922aa4336931507024d4426a878d0e0614d4862852d287250dc4fc8d0d296a071410983950ebe4c3a862c52d18ed1c0e1b2878d02c63e4ca43852905de0c0c2369225033206fc08085350e0643144c789bd252227f2862d0d30ebe0c22381cc7b15ca31d410990c5061a436c38154d18a6a2e3aa67c57d0cf618aca66c22f0b815326a6481631739208ea658365290a51141af8019003e00a416183851045532e2ab84410a4d53261c090d186ca521c1819225037e0bbc29a89a9170a2d6c59e8125072219f4868548786ca521ca2250c5978e43144e754c78926156aa62c4952086115a554c375155233a2961d2c3060d51a69fd8b00a7a3083c1788f1e95530d940b18f931552252c29494450aae1564181845127a251a2a60d44506be00a4a6054c387861022a60c02d096e07fa554c01900522aa2912c195244a065aa5fc2c9262d529e2d7804f04311e363c694a717121e34a2c94aca94f14d43c69459294d52f62f69358a9771b243b046cb82021b2a82bc3f120ad14762c0851ca973126c2ad54b781f204daa50c2dd15c151de2198470a803124c22952bf85b2191a8ebc2d91ed5225e44b8b9d8a6a14b45c34897971214bc5ce46a58a161a923c6c3650f1a5164a508163112e4afca2294770032475a95fc16306ca19a418185290926114400d8aa9823252623c6d4010cfe52843c693590a163e4c02c8aa89f27058c1b292be8f1b1e34a0094590bda19bc1b286ad0b520b9429b8535292a31ac58084a104160b5c7c954b585b62c2aa59d499296301240cc54afa5d616baa55c2dd0c8d523616d8646a90f00640149486a91700a401684b68f1b0dd43c6546187c216ca3c6d4010f1a3b7c1c08336a57f19a425a94450032521a554c365257e058ca46866f0cd651844a58303037a4baca3491270b651e36a2c85ed0bce2aa4a2c82e506ca19bc35685a907021e3429d8b0d18f2522c65882db093a3e4a3c6ccdd17be33d467382f1045e19ec2be862b0f191f3e3d487ce95532aa468c46cb87921b2aa00d4ab28b25004a56c5350a6e2de2a55d459280252a65c494a78a762df267cd4a919f150061ba9401294e5164a54c5350a6e3392a53d40128b233e668d853b19f152962498450a8035284a2c8381280214d4a51d4a309c214dc66c54a382c60d9429b8b0118d62f6c16d82f10cee4b3aa00d45906ca52840b18381280214ec5f98b0518de339c5ef82db09b60bc4967540186ca52840b1838117e62c3463c8d0117ce0b6c17892cf10c227ea967c691259e1fcc08087632802065244bc163112e149aa50d45919d1527e31486b6a93b0b2411c549b8b0216caa2bc4db19cd33a66749456a93306540cc80d70119525e00c802d07cd515ea2b85370a5a336a93ac66f0b0249d2a4acc9d0a6e32c29bac2db285d240614b89009d873b0c347459f8ce615f49ba859ea92719dc3398beaa6df1884041936ea86b0b64a1a549185b209e2365c6cb098d523e17886770629523633385872889351629a8d44a917082c5865487823251d2644c5350a5e3222a41c06b00e211d2a38c6870671503614b881a9a8b14bc6a25321a81a4c84a388a0310c23422a06d487281a520aa44c52d1a25521e6808d1b09ca32c2a42c06d004a5112a41ccd509b234e2a40ca150a5e280aa3fc45328fb124c24a93fea8f715f431585fe967f19dc33a8b3ea8f351e44d784e9172951e627d84e1135551de1b29445032a066400c81d3011951d61b2946928e706bc0ca547189f6138427b89dea57f028c05681e3257d51be1b2946b005e51b60af9444a8d70c04181802ea8d306540cc80d703c5519e29b852d17b9519616d838e97e719d433b8bf2a8c7043c87a81c6a8c319bc18085870cd5517e1058306a8bb17842ee945b893210029ddc6212775516633786212629515e685853119b94eb65fd853117bd4be69d687389047208c05f5001a002418227cc21309f2131497c545584164c3a554c53b19ed2a5e54b8aa8a81f18a43234a978a6a14e454b4aa99a3214f455448979e66225c310940e9a87350ca29c5350a5a34426a1cd431a31514686d8798a89f0ee422a529185b6084c8e64741a0e61fa4328874089f3084c94884f9289b193476745e38bc61a4aa25d2c124cd512659293fb1801511e2c6866aa88b0d7c1618264a887510c63785311911510e296853718d95106838868ca87f5044946543da5860c32545d43d151614dc555543d8a7e14e467c543b9a1e14c4670543997ca14b45f354379616)) (q (ReplayFast.packedGroup 6 0x13644f3421182524fbc3ad82111f0a19a417794a321a6425a108d361052e22bc10888fc8eb715e409493ef267e3e1433482ef29461d6a7c2c67f0cda0d947c290d1216a53028e7d1cf132213644c551cf89e6137457951a389e6137466144e79a12280c2738cb893d327a426c8a0e96372c5458d84dd133943467c291cf06ca5214094866121a2530250acd131a62137450a5039a6f60c1a435c29710d5180e12686029f27058c29449019ff240bc32190388c0710cc30144f99666084c5da44bb8ada15cc2a988bc86370dd418d84f905f612ec8d18f93208214bc48050418a5e2e3a5eec52f0a762f7225dd04109f20bec177831b259e12ec29793948977434c297857915a219dc18084bb251d4e562bc8b410cee419c94787e909761f72967c4f9234719a4a518128a0830c6c27c866905de0bec82085790252528c8d18b0b157a2b3c9678300a347434c59e82db0d8f1b1c8334cef8a5e14ec677504196b62b94a038bc69f2741045d149019626501c5f644f99f0a0c6c48091a31f2614bc5d184f916453e4e2bc852f1f262b0434987e90f5e4bec25d830107022b427c9c57905b64e542978f931725468e8d18b8f1626084c9da86511a65468e2bc91a316162af4967830107022b3a8d1c57905b6468c9cac2131a65468e5c28f938cea1b1c346490186363e147c9852f16ba323c4808ae69f272d6c63f8ae51203084c381478d8d121772254c4a9094e320a18dc90106360bec334812929463e4c3c694531f261e342bc852f1a62129c8d1478d9a122c546938bef0f1a344a7c9cba50a5e2e4218dd3951f2604a417d86630cd2528c1ba831b258650fc2978c8f1646333410982db079a532ea4385a0a87f14bc5d152c398fe2c4c5c7929117d93e4e1818f9306b250fa84bc52f29953e4e7c992c28637141c18d4f9382520bec177866929464fbc29785791f262c5c568909715e93e4ea65821325822f544e083cd02123e4aa65c57917262d045b79097894e19f484b92fca947153c4a552c385f60bbca51857925862c2c9678b09157a2b3c33e86c30f5a09f29cec62b27394b0e2bc875ba9964b0c5c28b5b167a0b6c256867d0d861d6c1c754cb8af24b0c5c3478d895a1e32a51c12906ca46ec17d86630cd2058c4a5852908da065c2b5831aa8eb083476e546f9a4e514e2978d4ca89b1df43c254338d0250caa24c37d06fe33c2a1fc12903ae0d949124d0b8af2084c1788d0aa867141c8d7c5eb0d3942f6283857299e30d94a42812902c6511485e801f017e11042a6902292033e144809395125324a4297853119c924a6689853b19e1240648089290a5e4a348d78b9092533e146898d31094e35342bc838123462e92480cf850252473c1b294850cda19fca6090d10cd642d400f802100ae164c49489010a5e4cfa85ac66d0cfe0e0c1ba90b50cd51e362bc878ca85716f4189541fa12e499aa02cefb0d363c428d7cd09162a349c1c085790f1a2fba8d1cc0129b6512285ac15b0cda0e047c28365290a04a48d790b527de164c00c83eb23454fbe2839350a72b0d9431391baa59f12a4a1950b58252056c1b2858d28de020c9678553117a4f1c0cd804d21694b3e35b85710c7a22f2946c4a9285546be1de83c7216924a62838928a34742d4a3e8456a1a3056c33084b700420ef41e28383216b11cc0c2807f0ae2154c05f4f8582520d94a4281630a9e51141c2902327f20e0c00f8f85217a532c05f50658a6a347a820cbff280e2c8a7c9c21327de4a32708d44d0b3534ce411859a97e713842768b08973b0b6c832856707291e3610982f12345081e39b875c82530dd4103878d1a6634540e28129040e34cc3c68d15174e324c593836502c60e048208bf3173a300a699c3750252081c3c6853506ca31ec58794b502c60e046818be90cea13845c58b9d85e20b6c9674129840e04a43c68b959aa614d46904b7da252128a4a9c73d20c1208e3d993948f331f0c97c47038f321a4a18bc52f17f50c0633b941e840f0dd41808129062e081c381838110462cac69b8c070426136c897482397e615e4411821316322b4c26d84a7283d208ea0284bf098250fa381c38102520c0418b8b95094e081c26d8675175615e45618b4320ce1fa429d90b50fba1c0c5be4207825235645968d39175a084c103838118110c5e68c8d1b161a2e2418b8d008e070bbc41143018a6a04a44a98d33060214b45ce9453286e33fc18bc2130af219d483943018252254c69983811c220c5c0b188230cd214a44a5855906060c041b2838129aa51d403f930d08f21c0c8684e11a94652b2411c163104534ce58a8b91140f084c16d8381239a2fba4a9cc8118ea2d6c5728c7f1c2219d4109868d0f3341c442b457f89ea136c503431789f64c4a108c213040f0bc42bc84a7234504a61ba8128838b14bc69f4129838a1e343cc81290702300a094c1c50f1a1e646498b271aa20b6c7c98d3f0a5e2e9c178895302de34cc256867d071e47343ae875b040e08443a490db0fba0c5c184857f024a04a48d74f93838a1e343cc8d1507021e640e2878d180634cc3c68ba705e2129c33e81631f2651d450b894b02021374092854128a30c24a2884d08f330dd40e28799192e07143cc8b2b05b62eac1098381239a301aa6ec0a10f4a152276ec2dd1dba215aa43c7b528db1d8c1c752c38426) (q (ReplayFast.packedGroup 6 0x43c42719003024a22ea271c4e109c620e2801d00321e20c3c029833d1e0543c611680b3014a016487881e30a1a22ec029801d0026138c86850f1845a0ddc99950d182323972825c6751d11400e02c850c9fff16243ff4fb7861e0cf24a5c6610d66252a7b3c76326d93d7607084af09a13bce7b38f049cc30a5c47e495b8c1a11424a8c75112a1256605b80b50c3e19024aac10b124525461798346927b445402f49058a6a08b2468c411209522e6730868e913b0bcc36147db80a6397a316c4cf0f950c5617c8314845b18b444e8297120a01644ad893d0fb617a44a8820f045a25642bc885722f61ed433b8747117244641c088d0845b18b431a822c927b1a1431647db80b2256c44e862d00ae01542f093310aea254410787db1a65239e2c0805700aa4342316c93d12aa08b431486730d1e1fbc3648ef32956239a116c93d045a18b4779c9550ce61a3c3f3874906ee22e49a0831505f20dd446847ff8c3e497a316c297120a015402b85df0bd2254411693c106ee15d445c867726bd08b602a8057045a4f144a885df052e24142f5895b0fb64de497988b8845b239c16e80a5016a0bac3ff8955278618b402c895b0bea19cc34787ef0d921f6c116462d8c5a24f602c895a8c5b255405280b505d6015447382dd1f7e18ac4ac80571f6e014c770862d099a24f2316c8e712aa19cc34787ef0d921ca414b8905014a02d417582dd27861ffc02a93a712a2160c30d822d1f76092c21393b6845b0a5c16e93c300ae014c1169431200a3bcc805935b084e18b48018f5d1ffe033c0d08143007243c2a18c5bd0c8d4f0e02b8055202e40242de8fbca74f1a2c02b85950f2217c41e4842aa6f3239c16e80a5016a0bac2ca868b00aa0c3c9bc8959274e4d042f88fbca74f015c02a858927814de633b857926bf45ec44e52f38d261fcc1bb8763223a239a957c5d9287d48c60439230953b2a74a1851f58c4a4de28d0c60d2785249e1b189269cb3031c95744778c3a11da608c6232a01303614191f4981709149af451d8d0214725ffc41b0072017a3e5c14325e6105485187cb001a000c72c4be1a74e446a16fc2e105be02fa5e7c67f23412f0e312836b2375295e85892408f271e4c5f648c1809a0f9a3c9c7930ae2153c5e748bf8aaa15c23c9cbc317da1e4c35b82cb118222fc5f088bd0a7a295a5f0cbc317da54643c981af0d6e0b2c1c580ab092a076c8118bcf8a5e2ffa5e1c54f17fe14bc5f64ad583b254523c9c67f182254645e78685181a19c432b81bf0d1e1fa43f990db0ec644dc56a8be10d5a0dac48c8a5717862d1c3c9911a97c3188c3128c0b17c2546c3c8551d91aa1a3aa8dc3cf17d954660eb8a570a7a2fb2a8bc4410a4554561bd8379017d544e2a78570aa233a9c09f8f02a73f01f49cf550f8c2641d42f2550da9ee0b9aa85c06d00e214a2a84c4870a324cd2a76d4ed18da14ec63b55078b6e16c42c283e6aa0b1c2436945d78bae19aaa4ac36903ae066a651d4950a6a14ec65155038d121782a80c587042a16c2a7fc1ab21c953f60cd819701de449a66ec4fb19b953ee1278278a9f33e8c72282731fd9508ea118b870a622de2a76c52f0a6231aa7f3c20b284d3e1e137838e9ce70934a764e3980da01bc1af4e2f80e239ca710ce211fce38e41398f949c43388413782751c5d388671082711f0d2ba6572853515d13e160b08f84a9ef0ae415f8612a6df4dbc89f54f5849e0d12a60c5830b625304a53c04f0b5d474e01f91d2a497199c0f994a6a02706d48724fdf8052492a768cfdf048e404a739c3b9005d39767688e7302863972096c0e102593b4609f81471da153ce161826aa9e317ec12954ef878a113a910d22106651d0e3a18306a9db18a430954eb858e08ea956c4cf2559509ea32875f2231427625a8161213a5294294509d8a461494228816121394a3694694271a2553a60ae8524a9cf1984a2e54e58d125214335533b806a017a962d2c526763de2a71c20b049553861059118a9bf0ccca6dc0f90cd5535657b84ed15e153062c18617227e16c2a42c2fd29092bfe57f8b2d09d62c52962c2492589521617f802ea8a73edc2678ee0a87f0b2411d54079f9209147d0443f93a210fa9f7cffd272b091c7e65303810e11d2967c4f118414b1699d8fb4a5870c141de5241809a04628e7c15d0a5103ce07880f30cd5468e19b869ea2df02ac05d81e2a1a3179c34085e0a16b01f40cb5097917a02fc03e930291af0a5c16e88d69f0b12d42924d078c3e0dac643c66f0d590dce358866a86e30dc41b949e78c3e429a21fc43f190127464f384db13ce13d44e849d993b2136c27a8a04942b252c8118a0d89661142108c3750421281e24b842e93d3285426d84f51419279e63a84e9139d27664fc84e919fd08461c0821089cf139c4f484f309ba331221fcc8709ba276218dc475248210fc39142118422279c18d44fd89e213f44fb49e793ce264650384db09ea2642503cb0909d2263a4f3ca0713ce15e450acd0709d228024f3c9e7170a2f8c10992c4940f136c27a8a0d135645bc4df49e78cea13a44d4821320e51d6e3ad84f109b62bca3adcb0909ca2bc2108c31b04222c6c108812906364fbc8e78b13157a534c5674211863608443ad812909aa15b42a7852f14291d6e5c88a0719010846094831b27de084496191a3141a) (ReplayFast.packedGroup 6 0x7bc6ed802d004a007c15a8df32bee42446f784cf1bce1764aec55f7856a37cc1568de12bf257daaf2d5e51bbd45e606d91788dff11f41d884388013001c00486feabf3172c6f854db81ee536aafbcdeb2bee09146ee80a92bf6379cafc823aabf7036c6ec81430342019c6f580c1082a1f2c26795651bde1b4437282b52be157e601680ab081157de23e847f1bd254c46f351019bc644046ed55f585060b92af9c0f5026957c635a8df2a2a7454c0e555ef873a378aaf6c4831be557ae3218df2abd30c9c6f155e789260f12af2d5332bc70c8c6f155e1861e377c9368dd6abbf147c856551986ca066a2e1c5c70b854b4e2118402a0930dac03e819a8ebf51943af945e8823104420a90489d9b13d427d8d149c1b38349694e4f9eca05147664df9828a052c0a68e4e9beb37d4139826f1bf137d66fa82711db128764ca951892cf259caef8a2502122872aefc105020e2af24b3c98f12ce042c4c14eb39dde3aca75ed5df1d7a11846f555df88ca116c6f455dd88fa576e22d931eabaf1264aeb51758cde45d2aebd2af0bb200b420455a18a1a36faacac04f07d944e606191389b1f19b46c75593809219bc1dc95929aa7565c3368d532b2a135c2708b90ab2b354c33695d72b29354e337866d2b42565426d820f1aa55686337866d09ae1384ad055d989321022aebc4db1759575619c8dc0aba700341fa50ab836a42aaae8c97d152a04245214e299c5238ea569cb4315a6084c60155cf9d3a091c74755cd81f6059aae5c2f31c215726578853d1441571e92d83e4aa470fac0169522a28701348a155c580d601bc89d51f384e609c473d4f618c3e47ca792c62520f939ae038806f1ec1176e33186670bb5398e1278e6890b7216c7314e139c263c940bb8e6aab8707040828e6aab831884a414e1582ee3852056c0af015a201c1c555bf82e6071aadec2eb053d250e3108942ab77498c23a55b9805a00ac18255b78c4216baa23c685288d4e0697d928f0f6a19349c053a1854e0aa49d0916a94c356dc530853514b956de29c853d187954fe01584b30a5254fc29155b598f214e45345441a8824bea555ca990a6a2aaaad9c5390a6a2a4aad8d5af0a6614bc52e55af94be14f461d55ad8882153429143038b0600ac12e83030ffe4784855849502ca113aad5c06f00e24782184c25d06c6249c17bc2a701b2022a081c2f702060c22acec66f2b39466e3378dab233636b2ad4cdcf082a372aad3c0cf2469569628f908cab47033c0668db0ab43083c69048938cee224aacfcba7041a2b0a593c20f04162c9aacbc4c12b2d5676149821aab3719441835597ab2e2e143378d030cda1d0468455998cde19b42fb55978cde340c1078b84ab2b19bc68a820f17111d9e3b78766ab2711ac1f655918dba01e2ac7c0cf17fd547633b951cab1b2a640848a46941313d450449f7935625d408589f6ab17187c2c48612a99b19eca6653bfa77e1142761c57d0c563b0a88fd11f29c55626178867b045e517c2e087a90e7d561e2c495858c6a184a39ec73d29f5560e16d948692a7093c4a95581841a215a1e2c3c50a36115aabfc3330372537c09a557d84261d027d3c4171f4d55ee1638323262d55e61078740aaef188c2d8451d8a3a4ffaabac53d13f555ce31a93feaae31124811556f8936124c91b556d8d0a18d42ee4fbd8cde485c237862325653e0e7c18247048a3e627c1cf8304923ef2805c47f0906402a0e4c561039155ae06682ad014155a63558196a8c703840d09462a63f0ec421c931f07a5502ea05835e9e5319dc3474e0daad23ca470645b78c4216daab4c17b1c19559e0bd81711c113cae69e8a1b09ba3492738c2c504d539b633d822f062939a636790629c333e8c7fe82431f99383e707817702e23862707ce0f02f63caa70bce171bb9399673481731ce1385e73281731cd9383670b81711c193ca60bb8f289763082c1068bb0917322e43244e29848e38a2ab2c03700bd558e1238ee6aac305340a18f02aabf05340a18ef4865308fc11d832921c555760198076aab703a40ab555986d2065aaabc1ff04c55556249851f2631554e0da835b244d554627286750d1a4374a2f554f9d82105475d554d89264c62aa5cec5099e3aeaaa4c6b52781551e1da848507ed5516019805eaa8719dc33a8bd2aa830be41a3553f836e059aa9ec1bb027154ee2d29522a58700b401592c28dc71db437155398c4616baa9bc36b0c3e46ea8e4c0d3239154d62c085e70b6154ce0fb82c1047154c624883bf081154be2338280aa5b109c3fb552b87725292878c61b21e154a62478632aa4f112429455258a9e14929a4c2c9047d384608493488e831d043258e108e831d043475177809e45dc1105523809e0882a90c2350431547e58285351601546e33285250a520f1ca5255018926113a4cad501132a13b44c75519962a2cb4a82c4ef1339540627d84f516192c6e4c88b1aa86318748dd52e5893a0f2c32292e50b314f0e0278e2ea76f141c34e43a7874e076a9d3c1ab02cd4de631282e4a6bf173c9095341806a038c0b880cb266f055ca82805ea66706a4265812c881f122c207533188fe133420752f3890a0ed41fa525f81c6067c0ab46f3806a1bca8dcc39b0d5945ee0d491b8a22b051c0a18e54a1e3160c309500392a21d7245dc3770679138e99b8059045a))))) (q (q (q (ReplayFast.packedGroup 6 0x25403286ef0ef21bb43d390f90e120c942de80df005600341ce838b068618cc0ac85f90a2a0bac0558deb08ae45846f44325812e379c246809d1bba16f40f48dd5034a019404a80df061e10f437686ef22061b043bc8231001e01741fb409d80520b1caf18238812f07a46ea801d00460c9c6ee8097035206846f78dd9092e49549c84097812e0c9c6ee8de3064a02742dc830f012a00ac00b801d004600346af843b048e37841ce8deb0716033c342946b048a37c46ed85c50b9219ac6f980fd1bae019437687a70c6617e417283631dc910ee15e9390864f02742e78df0864b02746f885c92c0637ca04ec02b081207a46ea809501be00ac23d8497092237bc6f48deb035201a4067809d220a10ec202409d9bd6033c0f48dd508f6125c6f781a9012a12446f480690dca1b4404b802b024a132c2028ded08421fda04bc1e91baa025406f802b012e11ec24b84911bde37a46f581a900d2033c88984cb1bda0274afe8404813b025c24b8def03d2375423d81a91bd6033c06f8095092237a40349113099637b41ff8de3237a37c204bc02b080207a404e90a30dae025c6ee83251bc237ac21d80cd17fe37949af8df0864b00a419382bb0649025e04e90a30dae091c3058de1012e0c9a305c1e91be21094211928b0fee37aa04ec1e91baa182c04e81a51bae03ec07e8deb064e37840158d5f08121744af5460b83d2375406f812b087757f49454327857a07a46ea809501be00ac00e8023001a357c05f80c101b637640a181a10256440c851806500021b5c6eb805f01f603f420587e31be10c96b018df30bb208ea0f4c1e9064a0af46f04325848e37746f18327087507a6011801d001a1af405f80c103d2377407a8dd700ca03e407b80950056357c6f883251bce1f8c2058423084a37946f58ded0072091c6f092551bb2067c8f7927d0da237bc37286b52bd90c96011801d001a1af405f80c103d2377407a8dd700ca025406f802b0c1637cc2de8247091a378492a8dd91bd6067c6f180a10dda1b1419290ff0f4e37a41a181590a2a18cc2fc84568c1700ac07a80f701f21af4011801d001a02fc6af8df10b86182c0608dd700ca025406f86b10cd61ad46f781a701421bbc87f87810e1e37a4316c6090c591c3e0d383b50a32055c29f84368d7b02ac0f48ddd048e3784af782ea8c5b149422b460b8c1637bc24595d91bcd182e6af95d91bce182c2428de88c1719042ebc6090ba71abc335443d819e37aa0f4d5e903d110ee006813883d300a411c4095812a0aac01482392bc60252098c131214a4bca04cc5d30bad02560158017003a008c6ee82af056637846ef809528d60d6c1a780991dca09146ed40999bba0adc6f995fb1bba0acc6ef82b71be618346f485f9012a0d6c6eb8343055e37840118099003a49546ec8deb013e037c0158519254e1c2c38786d50f0210f421d8005076a3bbc6f3924528b637b420591ee812b37741578de1001a008c1558099003a49546ec80bf1bd60acc6ef82b71be6027c04a802b0052357c13590b705c20e2c17f86b50c1618d46f780f92bb237543168de68133377415b8df3092a37a424c8de7076a126c6f782b31bbe0abc6f080990556037c014863904ca09ac141834306b6376c6eb81e9254e1c2c01b86bc8c171ac4305866aa4fb015c2af84d50902033c0068d5f0dd21b9436a878317fe1f8493e928b08b201c41df84912102145420496050272171400b84b529c958162af80cf001a537426581351ba9580e2418deaac030afc1bb82eaabef172c95854f1801a04d2a23c5bd07ed4abe2e49530a4fb033c6f48ebd08fa128a8f7c0cb23bf053402f412f856a53c2006c00d1bd6511c6f380bb083e106c93e8dec801b37ac0068481025d1fde5ff8de4801b003403281b51bad00366f881af1bb237ac06794471bce00346ee80bb23de37cc2e492131bca1fdc1598ddf037a4abc7a58def17fe3af42b091de8fef02eca238de723de37cc2e492131bca37ac067819d0dd21b545ff8de32bee10943fb51ef9bd6033ca238de7001a37740ce80bb23de0adc37486d517fe37948e3c3b7238d57f62128df0a88f57f4a2355ff881a47c2afed5fd099e04baafecdeb035e3764afcc47f01a61f2aaf2c2471bb94abe0d781b91bb2050c6ea527da48a37921e2c1ff04d5016e2c4860d0bb90036006805b1baa02e48f78df31bc60f14193834c80b702e402d830f001a47bc0a1805d1be637641e281ab036207bc958927d1bde4abc2dc8de722f6133c24587010ef20fe2006c0b9001a578c11f400da88e37c42e58df30b9e379c246805b001a04be0de8dee80b7029c05c823903de376c1248de105d6378c124839d1bc100366f384cf1be616e40ce830f025e1c043bc91ff07f6016c005800d22060ad4af243c59bb609246f883c51bc157de6f6928b029a06b46ec51efabee47bc6ec55f78286511e0dc8dd4a3df47bc6f151ff899e0fe28f7c0b9211237843218dea878b02ec05380b90b9647fc1758641256e0d9c8f741f9861e08e2093c1f71bbe019c0f78ddb1baa57dc16384cf1bde06f40f385b91abe57e4afe8127015607dc0fc858d005a511c28d8f6f078957f66ed8dd5099e37bc0f38025003e02fc24981279bd637a41da803722c21b143b881270d7557e6afc802d2bb2379c26795fb8d6a37baafbc1f71bbe) (ReplayFast.packedGroup 6 0x2fce16e8ffc89df1b24a0744df8a6a137a275c61d2629137e27784eb09be2bc42f685eb161e2c442bb8bf30ac619225f9c7d10f5e09f455e49998a722892277cbf32a0a2c5204bc61b012d13ae26f84eb09de13b4a8244ef89de26623d8c7d30f6253324ccc4d5131617b42f5899713320b744c490d7130a4f444c144eb89be135457882dd15ca13ac2f685eb21ae2c3c5888acf0aee19ec117898f157a083c13e82f10f5a1ed43a487470632050418544eb97e62c5226fc4eb09be2c22727c03f07a21b8c03c4e3b84261ebc86d8e31ab36166a711c3270cca549a6f9c1a1038d37c60a393409bdf04140848a688cab15dc33c86549bdb0bcc81c43a781b60e9a192c583064e188404b847703e2011c14583249bd7172c9a44de98d0a154c31e86b69bcf0f742db47cb89261f2a6f2cdfd1e19378e02693d307d537860398df51dae09d47754ddf878610026eec2c723f1376e05491fc928700a4016949712860faa6ecd5d11bb2041c08589b29bb327fc0828b8c9baf05248e490f52365375607186f29abf065c02281949a8b012c02381989a5f093ca3d4d2d8c3e4f7a694c0ef02d1320e05e82bf05723dba623c617054e125498d4bff8c3a4d1a5f8c657231d2f7e5ef8249048a3d3a5efcf49048e3d1a5d0c61f04ba0d8c1534b17893e1912555cfe3048a3ec250ccb9f15823fbc5d04a0f8b0217a4a30493b838204145f04939849a0d123d3c6751a520d1e3d386750cee193433886b717e224e449d85530aaa0e1c1c08377188e320c5078d2b05ba0e3c3ae8751068a0d1c12690f11a5e093c58b9097153605d40bc8be11725283e33a9579172527ee1b5819493eb1a4c0a787050fe1218655486468fef189414f82a906c6468423a47e388f211d43e5c3b908ad1e9e31487a713b21a4c3f786c929551e9e33a867717e20ddc641478185b644dca5d86468e3f19d43398d2c8e1f14f453b47018e022a3c0828b868e03041c0848a3c89f7218438084f509f63402137c07109264a7a093c1271c76388c1378e308e03218469c886109de34222bfc57f1432280c26b8a0e8ddb06dca6346bd836e4392319d511028a052c72b457f8c6615fc4fd463389da4c4a307c9eb13de13b44fa460ba87e184a2ebc5890b0617ba21ed5611c9d10ee31185b487f718a487843bf8c360984975920086932f7c29d8be6865f187c12e8616864f11249024325811202a4859826485472aac29e85391a35094630e8625025109066a294891a3508c63129302844f0b2c95241e1822e4d3a0acc0d102b1049e0938feb04e63e62093c27504e23e2204fc0d3242100260248e2e800f036414392988007000c0038ddd055e0acc1228de11bbe376c6f1839d2be9001e001809f000d000e00180091bce07840558deb090611f46f98de9077e47146f8400988fe37aa001c0031bba001eaf180091baa078406080a9047208fc8768ddb049237846f880db0b9e37ac6ec8de7024e1f2a001c0091baa078406080ab048e09146f08df11bb6378c06d839d1bd637640a181a1000e1b9437486d10ee62ffc1138de5000a000c881822f0f92471c6f34007801237540f080db1bb206840a1806700ca5784003422783c203040558bff00be379420f84151bda49146f3415f8ad6057a003c1e11bd600246ea80c100ce001c6ef812b1d16428c6f286d717fd07e627084ed18e907a6205909883c30784af281e1049244020f0cde12bde47da0b2d0e30475056615886e8813b11fc20682a2812f160c2da4095876e4b4a004c00929e100360d192aa8013357c01580971bce05646eb80fb01fa002423d848d091612146f98def1bd2147c2eb8456801310f400480971bce07a46ea8deb001a1f2c6ec400d801a0c941938de0801b027421d8ddc801310f404b8de703d237542668ded013a37740048def02b2375c00e8023001a06846ec856b012a091c6f092a1074245ba04ac56b015202f4846837902c20782006c09d1bba10ec006816503f237ca006c09d1bba08c46f1830f02b2375c04a800d21f2442c11382471bc20e74936838b1bbe0d0c128826d05c908c60048def2be202746ee80971bce02542de81f90dd21dcc38f8231001e0fdc20a8dea83f3025c6f3809d1bba16f431480091bde05646eb802b00ce01a41a48ddf1bd2124c28f84570c1e4f020afc4932b49002601480091bba0b1c0fc80091bba0b1c0f48dd50352025c6f384cf02b2375c07e80fb012a037c0148d5f22f61c043bc843d2226019c034800b1bbe37a41fd835b0b724c9c120860f065e19aa004c60b012e379c0af8df30b7a07a46ea81a9099e025406f843d0012444a305c2471bc2057c2a0830f1bc60e749ff833e864f42246f1415f848e37840f48dd50352025c6f384cf02b2375c04a80df001a0afc21e816522260c9c1878dd90742036c1c5815f03b505960ac8dd7005600a403380691bbe05946f44327887a07a46ea81a9012e379c267809501be050c8824165892a1834135816508ad056619381591be607a46ea8065012e379c04a801d0046003415f843d0c1602fc06d8dd91bd6050c23f92ad2bf5182e0ac8df303d237540d28065012e379c04a847b092a126c3778de91bde37ac3bc83b5099e10541fa43279bc20c9604e95e482b302746ee843b087a02746ee939103d2375404e8ddd1bc6025c6f3848d034a)) (q (ReplayFast.packedGroup 6 0x414e90790528263133c098512988fa117c251912900f515fe033806300d238b227dc4fb0afd401e26684cb200d483e32190049e3312b463b4e018cd637f625a84b3005d37966fe8de51c02119478c5195950a2a0a8c1c3b907ba43c422850958bda4b42843c573036215b2761d155022a16d2737c6731d85399e19784950ffd3036023821e92b707b415982528b23187c2c8825b0c25220e1b1825d22751fe62f48eec891312544ad4283a2de48f4914422b80de220a011c22b1d523a9414180228807019484a4283850610947554283848e3a5c067848108163a9c2af84a30f0e1e0c36a828301b6033c02b8eab0846100c74f8ead2b1e0adc24486330dca3a8c0d68067092245ac7494283833a06a40d38e572be6399a011cea508163a8414180230bab091c74b4023819e120420580db0046128c2ae922280471e1c3c287830ee61df42ea84cf1cae451c01180f51cce01940d386e505560adc8bc8ead092a542475145d5881647c474f84271d550a0e06784811d4e13242af908709461e1c12387730daa3a5c94492f300be3ab47518633057e01c424a917884573aa47528481081639bc9a280d309461e1c3c286fd0efa1b742ea82ab05660abc15b8e931d2e3ab41158ea10ff207c41418265175e17e475183b5087108ae15b8ead055e3a5c1598e93093208ac733835b252e1fe61228e7c84570acc749806f055e3a5c1558e6f0456483c06c9195000508ae7378e5704561fe22eacea5268a3aa4240840b1cde034c25187830f0e1b543b981a3001a1b9475180010016175475694471d423aac205842523de3a9a2eac0651cce019c749800b1d523a94240840b1ae2175475083f70b723d2a2eac2c50c1a42b429095310baa17441ae83c4801b11f4069800d2305100e20194611d2d100e04a85c909320afc32094ab012e52bc212840324c600b400d8c0d043152be2e484992956165415f86410bf2025474f908b0bea102c75280392a62577475154ab8be617c4212908aa8c351841238e86a91306d41ac95cca8c30b241248eab2bee39f2a1ec45b0bf9504627884ed15ed503e29f853b14e5271ea079411138e136c4df541189ba13d45fc540f937a2f8c2748beea3e747cc001454d8a9a149a9cfc067055a1ba28b6d1ad22da4bca9c8c25d21e14df633186670bb94d7e3128478a4f3083c416d44b10592a8e2978aa29c23384493c5347841e37b29a0c49526314cd631d8612a667377c2f2500382a2400a867cf7507ba17d2736d0cf1cd94c4e35587e2a60706dc0b552e38cee437a969c49f0c914b461ee90d4a56b18d491b52ad8bd24dca49cc6351272562a801d00307214aae1ee8096a54f125422752a5835e46c294fc06b053d470e11d92b705760a7a8a5d2d10eb93b4e60894ae9407013c8e147018e0227e408589ac92d7452c4b589a093032604ac68107020a2e424c0ca031302042c4db4a3f8a6a28fa73ace75027e3b4a945c2f324fb083c767525f85e63b3a536d5b50a7a14d453642ff8cce0bfca574cdd89ea33724b5d25f14ba04244b5525f821604144e452118b6a108c2d85203a5fe148a900c6630cba19a41e2413781ee04da8ffc6670cc60cac2ee4e95833e3a527a7c5891e9d2e062758b809be3067c6f851fd891647fa8fcc4452a7d47de033956aa13b00a484e51c786d24e7a820c665208146f631088008423165410851ad890a4cd28d0c45b0dfd45be23f95fea2271624ab641f583ea54ea882c0c32a89440e0a09332881f1324207510182e2497a86ac61b240105b60d9816ca1930bfca6f509d802e4272820c4b329cd139e27e84e69ea7426423a4f0981ae490a373c0d70dcd1bb628f86ec9d33012c86a4e95818a56fa5dbc2712ab90e661cc86ac9767147c3914baf858a183492b4bab8a96079438844118cc23d4a1d1c3a3082e10425d1c62107ba11c25cdc2c7047d2e3e294818b08e92e06094862526292dde2ca85f096cb074c1d54b5384764ad42c385b0968f07c47384a458d024ebc997937305920d324dac431235a10ba452c5eb25c50c4e18994d11755080611a820091430be486443138626153c8208ba28ca73a5434745998c4a2462189c56d06262edc5cd93ff0c522e3c2838b770ae2194c2cc853b1701194e2b8865306262edc5c789b5179e22844528ad524aa223c5b28a45022e041c16e8e988ca715b41898bb7171e2e6c9ff86290a0e2ddc5e788a1114a12742b88b810b32223c5a945998cda02ac6f4947d176619e41f88653175e15dc1e6910124ca1662329c1af0c4246e423884751f7a076a189cb9b0ae215b426a89b520d6194c3f386290e921e5c35b864f0d0e2ecc1898b468ca715b45c784d520d61fbc3f886c90e0a191c32981bf06ee075c5a38a45024a041c0a74b538a7a2912329c2dd16c9134eaa0817126f90c4e5cd8677061e1a2c092915b0626432432982f909a62d4c2de837506763c22880c5770b7d43d6040831aa1db08bc7ec50b78a9e4ffa852c5e71d9142360279522a073084c78f4fe3aa2a3e262ab92029e9f18d491b86190c3e41d27a4c68724413d1e2c4858d04d537de154829f06c639c227ecdf709ca13f26fbcdf709d213d46564df793ba136c4ef472d80ce1cb26fac04d07d537866f08df51bed3c3606d81e29ddf0bcc1854ee5a822499a76bc20f28793a2e7a881431dc5) (ReplayFast.packedGroup 6 0x15402995631de902ce01084ad05ba01640a2814d0296008c029801f106a3954765923f10120d02010c059095a02d4052805305c621ac16b955f00423b2c0a28f5e804302cc256886b05ae029405a82e3003e00843dd883580b2015441a81451f2a09147dd483580aa014c419ced9048a3b82059c4ad10d60b5c05280b505c6016414b80530026007c10e8907041a3b640a28f94804302cc05281db10d602d4171805900a6004c00f91ab00420d947e98263016f38840a28de08043008c05a8059016e014c010801f0682239c8dd86210c36114413286411ca624322dfc01f002616fc02a80a5016a0b8c10c8f828b7f015405a80a505d6016401184ad00a60b742df834110123d649a69114901302cc05285fb845a076a2dfc055016a029417593291f05016625680b7016a029402a80210026007c46c882f00b20bac2df8f8304060874146861f0c4a20d422882dd1dba40342fd8fea8b7f22ac46c882f281a12b42f5883305ba16fc404883fa90e3fba2dfc4ad281a22ac16e85eb106602d4052805905d62364417805512b2187c41a862b1dba09147df405991562364417940d095a02d405280550026007c2df880905c6087416b820d1f0617ac02c88328b7f138ca0688d91156209441784ad00ae01540299433106616fc99c82dd28a625041228381289620fa2dfd40d1156141c41284ad00ae014c99c82dd11c216fc8038ef691c322ac2a7882923760dac299880291b3138c011940d11b252f41a048d98046486ca0648d58c565232263c47f07e912ae29785490f461dcc8f883f50956131a455c3410045229e0298df891133e1c83148138d160d023a1c6730c56194a268c2f125c50a561b580870c4a0aa2116c36b0c4646ea086c09300bd033610780598aee521c2cd4023852a207c01182951019008e14a874300b212b40118905021a042c205855d045a135441c88250cea4e0c25387f30ec6134440980cb019a44f2409c05f0dae1c5c1c887978346071a268c4d527061fcc3b187e70f2e19d42ae84d107220e3c0d080d1102508b62ae840b10722094029867509b63c0c11681a10196204e49e81c6845b015489e82cd26fd008e14a874300b200740098023045a209408c84db1d4d08b602c82951071008e26a8055003a004c41c853d0a6a14bc29d822d104a0464401882920963a1c40980230ad63aba14ac74300b212b402b8053003a004c44481190c664d3c14a856b1156229c4a281091187395c75084cf1d5122ae0298013003a0464319934f0ad6015445581091d0e14ec01148ab80a6004c00e8119269e06fc4614889895a014c00e8013111204649a781bf11562482461c89511572354835488980b224ca442c4f509d224823a1c743269a205a3a1c1bf095a0164487829711fa1d0c477481780a64d3ca0647438e8613c427289208e8723f426d88f680b3422c3d4940d052e205c44484ad00b21a0c029805506660bbc05a80a505d64cf416e82031de2050c3a14817a1164d34283829480b33b7c02c85e7016a029417580550026007c40b40598cfe422c4428053003a004c45586b700b215aca068119269d22ae76f88850be602d405b86410cfe422c44280b3014a014c271934d115650349a781db0ad60d948d848ab8c3646ea442d08b0f53141c27144ada7ba12b405a80a500aa004c00f87a911e63b7c2f682eb102f087c96247a9910a1ea447684ad016a029402a82eb27fa4b143f4820321b644644618817070222aa40bd30f11091ea63d484ad016a029402a82eb27dd1ea605a80a50026007c2f482eb043e12b499e4645894e4dda2efc62b0c8916fe02a8ed0895b0d0447093dd0b7e016428394bd11d250cc47680b5014a0bac33c85df0a9e239425688850aee09f43d686c328260bcc47845dfa7ba016428394bd00aa004c00f821f201e3e5c1238f808b7f02d405293dd0b7e23cc2a082eb27fe02dc2ef864100aa014c00e87a911d252f484a85ed0a0e4d6c40b88d91eea3d64116849f224e396a3d4c5df11da15dc2ca85410b7e23cc9ff8629110a403c13e87ad0f6a1ea43a394cd223223c645583811185177e9ee85bf11e650cc27145bf8a8216fc47689f511e2177c314864e93eb015c02a88dd8b12178631a93c08bbf16fc47693dd0bbe17a4474857911b9177e2df88ed0d0a015c02a85df265e178431488e90aea2376470867520e6092432945bf8a8219cc34787e70e921e5c2df86290d6e238434388ab102e2374092942b1e2516fe47094b10b7202d405b94710c8219cc34787ef0f7a1fa43a8854100420074808822d102e27d426781250b7e22ac2ba86510aee0e0434388e9118619bc30d831d0cd60d14126861711ba12dc29d844911b127d646e8571037e221408489f4a8e31a2c2a094710d6d52c626d88dca16b074c85a54af809a52c2a30c61f12be197435648d1a4660dbc937435d8cd60d74aab47138e26234482a45db8cce198c33485e1297e176a900c2c32401511e7c5869b1f2950f61128318a68b18d428e52d181fa52623e7d4cf0f9e191a94bd43d0c894a262c381ef0b61498e2768abca47b117c3e24e1383361aac23c4b27964e567a42dc85b1c2605ec0b88e06818f031c72180d51c65031e06380c91fed488e1f583e70c424dca3b3c465007e10341d7809d0ece0f4a907c51b092653ba006c5610019))) (q (q (ReplayFast.packedGroup 6 0x220644081bf2a2522be3368c6513ca14f453d8f2515f20b6c1c7875d2b962dca41cd2270a4d195641c884d102e0c2c651854f0caa3274a078b6b05e622bca9b957315e240e465a48afa4fa32da32ac54f109614f429d8a71193e276c5b484a705e6042488d874710521954653488185e63842426c30b109a32e4440853519a922161c7824d059a4bba426c8af110a213429a957916e122c629a8cbc915f32cc44288ab8a6a3342442c30b1103143c3ca4839996614ec6524817902e307c463830b107222142a6c0130a9e4c141bd951528fa153430092269073205c60f830b10722204442c53518492206609866d216e18a429e8a591e4a2b5ca8981bf0f0120e660f853b1839205e6138817185920d6107857705e2504c9d54817aaf22d2a3a9c5892a1d0c2e40b888110720c2c60f8cb316d632bc42c8af10ea614cc539475384260bcc4128cb7049e4b843a991d4904b0da4a18430b910a205c41288350a5e2dbc57a89e105e60424109830b0e8a1ecc39d926719964ec413e9491199a15d412688a78c3a5612442c8391102205c42cc62527bd20e6440866d102e20e46578c1f196631745b582f30a6629cc7928af1042644643a282131e3e32d47678cb70c3a18d442c48399102205c41288850a5e33246308b6f15ea0bcc10982db107247345ea48398a6a331c10989e10212434c7728ccd199618746f48838912b187495a48858cda3c94387c52f0e1d22064359429106a14bcabc8b6e90d7213c65948598e761ecc830859b049a15d4309484f99722136abc8b6a908b189404382a69073004c31a92b50b121a1c48185350a7a331c53b864f213215541c390972a1d20d62978cc8905f004c1bd951505be2d92414c0130c9e37a4165888e904b14bc611481f8be63b7a40dc63927fd18662c486350c310476253811c902f205c650852f1939205e298853b195d204629d8a70901b0d8ca30480990120d6ca9348098c3a112435a86149007255cab8866506a50986009861b262a56ac2c1915f04c20c921a9c449064e554c2934261864e0f8c13083531c0118262a786650cbe148c30485be8c0f408c9fc86071e651fc651a821314f51f6e33587a980263afa3cac54f0ad91e3e25984890b7d1e365b684db16d51c1626794dc8bff18d47ff45bf8a9e1ada271d48d095b0b6c55444aba976523221ec56b27fd0fee12683fa85c7112430e89570a4e41ec25a8166852f187c356428386ca0dac56b41238d0a1adc31483450ca217fa059c6350c9d015ea7f819a80ab0c8ca99405386b605aa011c4cf0505008606d9354803f08d43c6401da9b604d2009c4e3003e008c010805500a610f419a8013101a2094a0694331282007402b84cd1daa083c41785ed1dd1015e0108023087a0cd400984e3281a50cc4a084ab00aa4d942f68fe0803b007c011805700aa3dec107882f0bda3f62009c2e3095610f414b802100460cd4271801d002604640919363095a137405985eb11ed12b6271802311fa50cc45a41238026008400e81190956138c00f80531cba048c0eb8795271d0b8e2558021004610f419a84e3003a004c34e8681023202cc2568895116a042417144ad8956007c02a801d0026137408c81231f0512ae21e82970042008c19a801d00261ea434d881b11ee4d8473088af0232042409287da887b10f48458022887b0a5c01187a9095a206a188c57d2739048e01080530c660ea472e412186d24422011c023121e04840118122829f04247444123a67e13d4010850f0a7a213409181d709c5048e029801d00264342090c0232819007e009801f0242086205ac61f0c25008e271802106ee008c05a88450042075c19e8811269a048a090c01f002648e40108229043d02d601180b50a7a22c205ac3770041029608290de80b322047be82491f71008e7db80b5014a01540298311087a01640118945024a3b8c12382451de23b6c78382e70526109c9af8dfb1e023bec232891c80b30074009856b2031008e26a90670816008405a80a500aa014c01181251dc63c1c1238245084e3bc476d86011e023bec173829326be37ec232805880471fc438287e90f1e157402989210b7e12ac0908023100504860908f050346053a255c02100a60404083934f03ae2162011c55d0042014c00e801309563aa40118ef2900700847b183a1265516fe02b805500a63b8c7e18fcb024204fc255c48b095510f621e881f004215c40eb853d100510f640f854f0a5e20a2188c809087a3ca43f38677061e015c02a8053104a207c2df84a71e063f2481283111282133c36190350aea5522404c839087b008400980530c660074011843c8f770fc47ea4697824a0bc4a2845bf910a209426d881e895b4cfc14b88fd0042029402b8053003a004c08c936109c6205c319810903ae44cc46140b3925a248405988b085c701549b18e8c8167008402a8053003a004c0928ee726c61a5c011c1d70225008601185bf225a008202cc9110a7a213a010c02100b2091c99c883480b302cc02c80b500aa3d5c7bf912b26cd02ce02c80b505c600848958835048e09249ae4021803e0084009821f0b7e02cc01142e3804216fc02c8023003e12b417188a6895b4ce402c8055029a2f7a171d23f016717b41a04021a672008402c8023003a007c05982e3027e235c41a8e9b22aa48fc116834085c7) (ReplayFast.packedGroup 6 0x480c2df4ea78a763a6e2988b0a9d330dac9644b1da9ae2c74a1b4e8d8aa602fa744d5d923ca1ada730c3db2b6d397687891e10c72113a720d2b71c810a6e311866f07ba1ab414d935e9cb73f7c8738219096e426a72ac0470096066a729c581265e0edca2e4a3f947e28e429c8b8899eb24142914ce199c233d429d8d1691fb188c47e4e4184760aec1504e3d85ca03722a8c5510ae138e627694568c174adc3054c859872138461e41f983f2321426d8c789c5f4fcc1524e1b8cce386a710cea7028e3d9270dd24b0b61384615d83289a07340c2978d2a996342fc0794a09996228246814a0b9416341427489fe941713d426d8a0a9c0314b429a8d0e99c314d429b8ce0942f285c27689fc9bfb14fc66f4dfb802e02326fcc53b1a29357e6af808d2ab133c61b4819a99a30e1c05f437f86fa0dfc05f4ccd876e516a664c2a1181a0a92625c52f0a6a312a547c531151d331e66389a909d22e12663c4db09ea26aa51fc53d147d32ce0de80be996313a426d89fc994b14f42978a9e993b053c632c52f1899318e11a9502985b14dc29a8cde984f03b41994aa5ab6614f45524b718a722dc2612cb6b0a5e2dba5efc0d902410d161a2940f19392f5e669853719512f46121948e944328842998af4971f04f4a314b738e92523a5b2c087032d053e27a814e95ab309429b8c1c82eb05d4a8e470f8e1e2b545394af98a62327256ac53d0a6632ba31bc637263a124491b4811902248da134c1ff04d12ae6127831295531eb43db92f89497292c29c8bd69503292c2998bd494ff06bc70d4a7ba052391481d90331e0e008c80f4a79815602ec0ed4a7182ee1f7a532c2f321a5285628c916c941b15dc76b49f581ba23ba230c46113ea117c22d8e3c93eb406c2328e4088c3390c81584612039262e1bb80ad11dd015e02b819892df4394aac495986f223924a5c33d0241251698789230406250e08089329283084c6f6493d849e18aca3d93c929191a5e33e8696912b112444a4933a4d250b414a492d859a0a52490c7410e071c0c189484586d6211248ed18105412446adc8dde921f19943349332826306a40708130921b06d4a39430b8c520b7432941c183820dd4185422b820e5022009c0130455241e0098e00920b004c6fe490380263a6247ec0131da50bfe00982fe91f7004c7f143bf80260efa137c01304dd23de0098942911f004c447400980260022479c0132785089e009822691e3004ca72439380260e4a16fc01305bd23be009951491db004c56a48e9802638ba1b8c01306e1239e009948491cb004c84b48e1802651aa46cc01325d5235e00992f4917b004c8b548b580264a82458c013250122ae0098f2290d7004c92a484f802649323f8c013117919560099090817f004c05f402f802600ba180c7c10f71070618081c119622384185886b0cda22c20e0c301196631741858655109e27743368a7303822dac082940f193a16645788213280644da32ac30118ba19541858cb316d61fc4a9b838115e24a445e8484d85b647323f8c66d1152327429888ab195d1e3e3c78f1a8cab21ac180c7f118ca0c0418588b50cda22a432a41c3838644da3f8c84d060219b418583450b3214f4ae48a350fe20b6c1c091cd1495041e08581071349231e0e08394909b0c04426866d061622c65c08ca2909b0c04185866d109a22a445888810c0f153c30348b18cda22a44558880879f0f3c4ed48ab8a9e408ca3e8a14909b0c2c336852f0a763324652854f294655c41c28599179e19a4678478f9e3a1a6c77f43018602236418088b10602328c455932106160d942978535198e33540b186750f1e0844669944107924d0a3c7d0b32a4e52bc25983ea86030c2c426878f11ae231c47388e5094e14f45408a7f09b615e41c08a4b060228d2473c3630a7a5724540957d1469239630e86ad0cb61c3c2a7895691af0d143c7c84d06160d943c788a90cba38e41c1850f0977004c25d48a98b3213ac108478f86160d94440854f1296058ca5190230f1e22a2440c52f0a763282426c84d0a7a29ea426c30b06ca14ec652852f1992153c1c2894b02c6528cab888a90d6e19a483f82c519e1205e2a79525141a149a408d0990bc9195629d8c5a868b14f4408430b902e0c2c4268655068a32cc440854d1962238442c8af1104a32dc1278b6b05e6084c9708739292122061a28cb30caa213440b830b110232c446b88e18a7229ca46bcc5d0cda3c9457882db11ae32dc5b582130e79235e7928af1089218748af92b5195a32d45b582f30426235c2528b8e91030d1462e881713ba22045398b6b115f07040828ef891032134185854f0caa42dc3148bcf068a317465988fb0cda3c94578888128ea32da440c0130a9e18e4447434586162134440854d11b219544268881104a0c2c2a68859102e14d46688af719a615e4127837717ae0be465e8345094e19f48da454d90961532440c881115e236629e853514f122be44088af0a6a318a46bc5770cf2507a457c881109a19543368f25115614d457b82db071e1d7471d8b7091030c2c40b88af1101231e29e8a749103220445ac53d14c92206440853d12dd220629e8881146922be1858817109a195445a88ae9187552c72f48b58a9e42dc314884b0cda3c9446184e3116a262a461cae116ae0bcc1098f1f1052319a45ac4e31572)) (q (ReplayFast.packedGroup 6 0x14f4254498596e61f9a3c6c78d18d614dc63c478d8a6a14ec63741c59a2a52d40e244e58f1a13c42728b8492ff307c2728c3892fb3bcc55e49738d1617d237ac5350a762c12363ca8d152a0fc453946bf957a14d456145e38a6e30ba2dbd4c9174d13d65a6853516a112e6aa081712a3912c65b88a34895314bc53543b3aa6210a218cc4a91da108262a7864e829318849b885b6802300444f485e28023178c34589c70bc600443458b1b198e050633b88b282071fa486d9454814b25cc26d8974808314e4aba40118282178c0528cc70cee1a3c3f787bd0fd2436c34582f11126248c101801110a6188c020895509ce4ab4a6789fe80831a2c7878973255a12e434c897c802319dc34787e921b6248c449804105e21f042bc9251251e08240a4853d0fba040c29f853307661afc00884b10eda13941e840a58282178c27484f50cee2e1454682f1014905062f18cc70bc6050433b868f0fd2436c491816f05e24c3c0a48e99098227f20a4c0410d1e1fa43e0857924a24a3c10487dd01ce0ecc37a91b28283178c3638cc70cee1a3c3f987630fce1d243f490db05e24c3c491814102920c6412183948d8f27442f1c5e30d8e27141898bed02123c4c60346c78bc619dc34687e921b626144bf86c7133525fe2f1898513ae26e44bf86770d1a1fa486d8a0112aa0c4a4dcc313140219dc34687f30ec61fa486d89450a7627ca4c2c6770d1a1fa486d85e3130a0c4c8908922930b261433b868d0fd2436c2f1831328aa3d5a4c2c5e306260dac96486770d1a1fa486d93cd0bc6180c68f46c7a8aa0c4a301c20f261d178e30185e313721a4c3f987630d8e51944c245e38d8e180c4b68b371596082c2f18109178d1b1e363896d93aa1a4a363c6c70c062922363ce9912da180c5208b450d8e2fd416e8675285d290634987e90f821ebc2bc86c71a664bec59e8203079214ec59d496d8c0625b474c8bcc92f72f2c29a8bc692db2cdc363c579041e34ca301c97b0c061b1c4b649d58fe61d8c88e496d92da14f44e7497b9482180c33b868d0fd2436c4bd910f1ec525ee53493cd1465180e30186770d1a1fcc3b187e70e921fa486d89d512f63a64a328b5913052d8e21284271fe6569c7f8497b93aa19dc34687e921b625ec4c4945513452d6633b930f17a250ba4eac9d514830b7433b942e93ab180c33b868d0fde1ef4345833f12f60b944ea94cf0d162adc5b182d91ff23ff42f4850e93ab19dc34687e921b60bc4a2f93cd15c925ee74c860280430a5401088448c07180c5ac897b0cee1a343f987630fd2436c4ea885305ba248c4638a409ebf25a429e89a896b32d64363c2dd0d8d2d6633b868d0fd21ebc42b8603041e3d92301c60305ba1b1c301c9d50cee1a343f487af25f60f2442b82030af21f0486d8f5f0c06083c5ac4f87854e4f6c15449d593aa31ea6f7d3a91bde273a7c0c9a91efb14ec4d34f7b935e14d44d44f6594663d8e29e8b5a9ebf3d7c575945516c13d7e42b8f59841e083455b4b5996b214ec5ad4ce399c614dc68c4f5793364f345894f3395ca31f46978c168bbf12842ef4d118a6a31ba4eac6770d1a1fa486d89d5279a2d8222ed2f108ba177a567cce30a623442115d57d159d041e083822b14693cae6ed884e971f034c5c74b3b8c062cea4e1c84b1385262e1ba898a8a9b0dd42a64f2786ce42d25dbc0c3176d23de01288f68c5b199431641c981a6072200fc58d003d014e0da80529e4700ac84e4e618b0a3982623c357240104de196813696a7311c3094a458bce291215dc2bb16a50efe03783be91ef006447b4dd58296375204fc1a3013d18b61e3862c8613187c1844f1b94163caa78cc0d71f7907260d181c88de7052c3794aff8c36530227bc4f715fd0c4633c83108c07211430192309e270c4c740879289ef5354a0884f716193c0e31085b09e033c0426d84f513953c064e484e918713bfe330890e9df719a4a44952493d70f341e589ea9df318f44774ef7951a14cc67f4ef59dea14f42978a509deb2f942998a4e9de71fcc3b1946498072fa429a8c029dd330ec2968c3c862f50e429a83169a2b52d468a4ee78a1a40da455c385070622aa768cf1918e93b362a792a52a2538e60eb949501de556270bc66b01e64b4266dc1631d5e489401480f1288925ee4fe853d12f52e3629d8e38951f2ea429a8b8c9387153c41442ed85260bb2270c9c309da13845f14a85950a2a3c29f853319b52a9e70b85350a7a2a9a70bcd170a722a5251bce17147214ec51b4e178a7a14fc5bc4a8f950a2a3c8ca4e158cea19dc5fa4dfd8cd2198c98b937c978344649878bc08bb719742ed47bf8afa1efa6fcce172ace38547934cf3a84a337e66f85311a19324e7688be897ef324c29a8c7a95132a246fe4be78ce62fda4e1c9c309ea2f9a616cc2d1bf233ca6fecdfd1525285e7668a169dc352b4a5443499dc20d22603cc070a6a2fb2770c5370a6a2f6a533d3f10a7a14ec5334a49949214f45e34ed39da62f9c29c8a4e951314f429d8a88949b29345ed853f149d293629e853b14992a96ad98aa51a292fde33a867717ed38be71782a09d7f197c75f4edd81ae0a9276dcaef0a622bd2716c435049e01d47164c3598a214dc61a4ed9a5860f9a76bc11700053b565f2853117b53b4e29e941a9da314bc5fe4ecb8e461ada75fc6650a9e) (q (ReplayFast.packedGroup 6 0x19bc21383d907c20d043ca84bb11ce55fc1608e649f6f17d41a090369abf357c5434e9b8e0225da737ca8700b6357c54380971eea25cc2138795150937ee66a8d329abf2a345424c87a02637ec4b74bf58a1e15ca2c5c1d706d2357a1ddc689292e0f9c1dd83b70b164c9c73885e4921f144c366420185fa0802134c6891c6a099c83b8269017a243a188c99b1946338422e831092df075c71c896e84530da41144a2386ee016a114c61b190d016e11483490452275c02d8a23201d17862c190070bc1293612690f09167109c2b6422984523a6402d42299f6e33a47db805b149a00445fa8677116608a426a90c2845339bc74d82289cdf3a9c7374fb797ea19dc45990110deb1bd47db501180b62934807ca4f002129363458a4d00b53fbe7378b00949b186c337907914992cae589853516552fd67708a230022016ca118a4f83ae544a511ca230d16016c30d866f20fa29367f78f749447186c02d866f20f108a65fa8b0080b7293402d8a370cee0bc434787e921b6288c114853f28be4b2c58042299446016c33b868f0fd2436c3378229149d288e33b868f0fd2436c51b82f100b62554337853b28be08a4511500d9bd218d434292b50b7e4c627d4c5e929353ace33b868f0fde1b249694bf58cee4b34a2a4bcda1ba4ff2366cfa104923fe202dc0111eea1a2c04b86cd17ea0f7402d85f496a70d8c12e8b52923b11245ff832704b600bc482852912ae03ec2e946cd8022186c48e84d50d9a4ab45428be70d1e1fcc3b18795223a07e2366c91d09aa1a2c366879526411b360088097201a0c24366491d8022025c80683090d162f3448e4309861201245d04bcd9eea025c2138fa8923b00447ba8583123a2f3475985e092e725cc7ba46cd9eea1a2c2fa861b0b061b32527ca39144a5154527500d80223dd43458fef86722fd47f74fa986722fd4a03491d8d163ea40084233a56e08cc48e50078b9242044ae4fef85ca4b127f5c53f14b93f8e878895d04c602f498c4fe18b8617447cb442d8b8617442164f978e2610ac0e0430b9eea186c1728ce11f2e19cc95b878d0616184a7b9c61b0b063dca7edd48b21c53f5e05180af05d657127eac06f00d6028c05795bc804b009401385929fa718d48784aed8712334253dd2df14f520462c4881095530b74576405b8b06186c342863500b6204242bcaa910ad3efe1ed81489f7b42ec05f4fbb876a4a1c8d64d459a8a52627dcc63b0c7202fa7dbcb0d0a6e2c02176c04705d91b3634286351d664ad484085e4886b19dc17c86cc860310d41804aed85b22bb202dd0f112ba17a4a99805a9eff18d42c48f7e9f5b17a45e64f7f87fe124c7a793c0858702cc2aa86850c6a16fc2c48f7f1d660e2c2fb85e5058634561fe8d1486034bc418094ce97db433c04b467b8cf62fe433c8c0e8cf719ec33e8d3c96372c6c78d8f0117da27a27d4c5f51ee93e5e04b952d16e53e5616c86529f1f0dec0b34f3f8c6a562c05982591e7d3dfe3428ddd0bb93dde553862b152d3dce49f85b49edf0494a024a07940e26d27b6cbcf0c813d8e24a86b69ccb39741dc91e09c1f383c73280029eaf15ac9524f3f8aaa0e2a799c1b502d527be2ac94e893b727bc4ed4e79a3e639e249fc3bd127d3c4ea1d852f0a7633b2787d4771f1d3c2e2bb85c09dab0f248594ed19e6631fa758ceb10a7a14cc5854ebd8712153c5208387249e20e21d9c3b308e13ace6ee80b29ceb550473a9062990b09347114c49990a136c2768c489a233444635470d833e03a40ab870d12b53ac6512852f144d0d4e2a7860906a539fe29a8c509c03306c29a8c169a8314ec61e4d179c0235042978d169ceb09340a88e229cdf14bc581404d809a01146fc4cab995604fc6f24de1836a0d7a4f2c13f1bc10f3e4ee83cf13c92a8e84381db0ae51d363a68406953723a423a49bd8a5e14f454d49bb937a14ec4dd4a999a4e2a8c62242f785ee0a8254aca951403344c2998a98895312a450049e3a0be278a6fcc61d08f134de0d48f3e9a673c2c29e852f12ed347e22392049a2b0ffc2c48f6e99ef0a7c154861f07892fee2fb8bfa99df0f2c1e68b0097f7144c5fd4ce787ca2f2a671cf77082a3dca66ace75028e050c72f4cab9d7a3acc7584c6f80560faa61ccf6d02863c424f1ccab093e33524edc9db093e278a42dc85b048a37e24f7c4a1093a27ba5fdd321206d2fd6a998deb21e12fb61278e6e97bb3f240a28ee297a33f0c20a8fc6979b42642e4895c97971c4c0e04b73a6ae3eec1248f7e96e33eb420a8fa896b30f941f94b4d9f3a10547cf4b3b8b56548a139cf791c4a09cc7d94b3784e2008a20bc4171cfd2c5e7eb84151fb52c16826841b20b52b3e2e68dde959700d401980028f9b032c0e543f38f9a0fcc9a54ac3a3c64a6c9ff4aa3849e2c5254ac53d154524264849030857f0afc32044d7952a330c65b84d719a52a5654a938709b234da54ad32d1a310ccea7583328f4301343d08df48f631ec458b45dfa8321a3a188c5df0622339a4c6c9930a622632546c3890d0e0e042a785bf1072125422888170056059a529cadd0a5e2b6a524ca49147a14bc51c4a498a7a14cc5c34a418d0e16fa500ca690a6631da4f9cca51a1a14cc54949d797ba3b524e8ca530a662fea4e3d11917792716a3393ac937333bc567499b99c614ec29a8cf68953) (ReplayFast.packedGroup 6 0x15544b7807f1315191630e86010aa6262c03f90e1292a38e4920461583ae021caac86250a3e11d2090c03d0406048430a874128f1185634987e921b600f410186150f5e38c230acee1024305d42ca81c3007a1a2c090460f805a4e92090c1d706d20cf4a7e82930241162e3458cdd0c1d12e6643858a88bb07c4a7941c3843600f20bac45d11f600444a58175038612e433b868f2afa224c10186150f7a1fa43d7861d06a6112485992b507924da429c8b28897319dc347957d11261fa410187af0c2a1ef430e844921664ad41e493691455070e0e18175129619dc47d801108ba1a3c26887e90ea21cc432284b92b611cc633b868f0fd21d44268810b06a629b425c85391879070e4a588fb002211740e18a9d02ea23ecabe80110bf2252c22e81c30c8a1574ad880d18cee1a3c3f387490fd21d44268831520c610d4a8e942f12b604f406887310e2e37ca322c8fb0951070e33b868f0fd21d441a98e7514c105d64a5867711f61a3c22e801102ea29243f487af0c3a0d4c22492b521660f249b48539175105d60ba894b0cee23ec34787f30ec611740088a33149218741a9844905fa4ad40e18ed50f2105d647d894b0022117432286770d1e1fa43a888ab0a662d3c5ae81752a8122ae33b868f0fd21d441a985391cea2d4230ac61d06c609745d0808501020eac03588e11bc222ac7dc84430c29252e77a88fb08ba00441a98ed2924f255453548fb86ea23ec4a594d3124e3b4a4a5ca3f124f55e4493464591f615e4322492788ba201c524854f260a0dec41c844111dd191659f8a31145e28e451d82f90c8923eeabc88fa86e3189496a90a70cb20dc247dc313147e11741a98a4885fb1124197866505f90dc612e8e6724e60dc2296c9d10a7214b452847bd8f7a2922474c2030e81229e1c486871f721adc2a98cd0905f436449341c394862b1c0e18ba8901317fc79f48039de62b021e7c9eb079d1ef6abe8eb08e032644504957d198d08062c682008c5b1624453458f892a18b21d5c58f1a3d0bfe1b3882e84c319bc13042fd9012200a17bc16f12d50ade0b7870083930bf417f414f99de1e4201ec37700b61b340a78375056e4a4c345803d05ee0e7417086b502de0e3428a87bd1c0625cc77c847b0be240ec7b49033034615845d581c8856f00f40a786cd06d21a2c96388e90c7a0cf441740c586d20eaa01ec6cd029e0dd401e82b72526252c062837b0c9e254447d897386ea0dec1b488ef00da01acab493a092a3187c7b0956f05bd252e02d86cd029e0dd401e82b7073a0dec34585f11b8233a44b7829920f123ee6f48ce8856f1a2c366803d129633a2062c36903a6471c03e9569033603bc809403d86ea0dec0a7805b0d9a0da434587bd1e4604ec47d82e1252600f4327855711de01b4924403da5260e74136816f0be22e6c4038f691b823e8c7e6903d1e0e0b7c83c82b7034211ec14482991fda3914033803d018a457247dc6cd06ea0de40a78369258e23a4342864f0aae23bc8e38f2700fa1a9c75b8cf691d32e6c345805b0be20cf470c43ab867a0eaa3dec61f238e429c95e865711f50bde35a860119d1053e0a7805b0d9a1ad430083ba829f0bdc674868b0d9a0bdc1ba80ad06f625bc3008553067a2f7c0a742f780b61b3417b862720f2195c2df83ba85ef016c3668a4f05ee0dd405683690d161ef470a868f0fd2436c9f18101067a23a435988fb03a633c406c83aa91d3243c0a888e8921f4fd435b48e98d1e1fa44a88c348ab706742ad46cd8d9a28da460cab3156a2b1c55f8abd05f215dc32247bd958a2dfc5d38b4505b23aca322c4db0c891b3602d95791511161e32687d121b6517a231c463019e393a289c2d905011176abc8a3688772c9c106820f24c50eee61682f7aaf23b820a7c58b06e2321a02dc14f0b020a9c21d8a230c464ab402d866f0d1611741dd82f706d6357a1ddc623255a160421d90b1201a4ad41dc88c10a120d04990902f13b638848a3863285ef525c3448f8700920eec1f382f705420edc03e82eb22e608dc2f244fd92fe136c9674311985e14f452d42a7829e0c4427e868b14460d040a782e50a26016c2c382a71abd161e345890e8a27186c04b900d0c6a144c9909006862317a4511868b05ca0d04185cfa304923ff2160c53119b10a9e34989c329da3bcc7538fee846723a467a414f84661a2c0a784fa846739bc185836b0c46288c02d845d0466025c21d8587054d08ce3458a23029e39bc185836b0582016c1198310854f0e1ca7982a7054201f4175445d8702016a188c3411dcd0c2e511814f0616025c188430b9446053c185831188ba0c444ca445d8d261fa43f787c10d92266c670845d1a222354a8f43119336338416c87428617016c0a7830b070226546248ee119c22f34a70430b8582160c51182e51eea109c0a7830b0d990b064b9814f0d164c8434987e90fde1f043de86c90621053e73782c11d32016c345814f07022c6a0a7ce6f1d320b0402d8a230d261fa43f787c10d920e0457194ed13723c4c339845d11aa2aec56c8b01029e2632571ca231cde3a6402d82c107021a4c3f487c12a2606fc9838ed10a7631cc60a8ae31a5e31c2119c623084e0d047d082451f9208cc720500786820b944804fb7819244a2732c50f1f6d0b067378a2300b61a2c7ba85f50d0e160c04b95ab1eea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33147948bd2990f193c6448685190d3226327861f03823ffc6108b6d0d1220441128c89040644643a2872906ee092c16e8c5e99133124662864f0b12016c5ff8c88997714bc65d47ab841e524439c90c10f56517c328827c993f327c29d8cac990f187cac5953310212616781805a8c9f193c62f83770c9e317c4c281c10d0a4f1433786b7092e0dd4488498597a62db411281c10a3a33144c28f288c9f0b741c688ff03821a1428e8cc50022321c579838119a2193caf38cbd0aa616fc1c48387197623942998a74997b32f429c8a750a6e08c464f4cd18c9e07041c6851d198a004493a83811842188c1958b6d05e6070428e8cc50b021a149e085dd0dd610041db9371040644649da90db09aa1d741ca9321037e15ca64cc4970c9d322665d852f1959321e6618b6d18e231ce1c08c2098e3082c637d4fb23265382624c51d038130f620a8b4295d70b745754b7196e2107c7d34aeb85b22baa61bcde915d930d6aa6856c984f085c10a802e96872b2c02f4b3d968614d459e45db9f3e09147e3432985920ca404c85cb063e176a605c069090a1ba2604c46516ef103436f876b0ee60ebc04e83d30b722dda5b0cf5916c2082c5754bfb8bce55da55dcdeb15752f7e587820b17152f366a5822f1801257e12794fb22464be2470cc090a6a2fba1d5c62127190dce33782fd0b064e4412e91f5075623844af90ab20d20dca460c3690ead17f646085fc922324442004bad9fd23bac2678fe485c705741714ba18fc251347234b7f88ca421404e4b518152029c1c5419588e6491c8c6819501112d3e2e4929a8fc311f422d87e086b30d6493d4b4580ce4b62245c6f90ede133c24595d306a92cfe01c805f2b1e032c7aa4b1ba916426a583c29d1a892c0616c82dd131120ce4198e270492091c9b54ae38296302c0a28e5095b30f0c74448339c4e13344194ad3885215b424b94c2958f15ac9d38524958b0b5c80046198c32426446e4abb9bba4ffa55ac0bd22c52ace00b8c6e9513410c22746a18d061a823f6cf3d082a3cea247ce3f082a390a246c48f091a409a38ec0c32b221c72089c7ed0226239c6134a6ba3c64a6c35b48ab8cc222aa375c49b0dd525960378f2d12c91cb62f3869e89f7135486184fa83db07b4159872c94b73db49ff4a519dba38ba521c53b1a4928e6337858323ea2472185c30b268528de341869e9463478ca9884050782148a517d53121d211c23dfcb83186e33ec5838cfd05e61efa515c53d1a4128a611a8904944718a450ec58317fd182e36492be8477160c11d86830cda48843ea92b70c163dcc04b8327292d27ae0f7860a84771a0c33680290c1643220b2c23b291605924edc3db07c6239a4e8d595085526e61e484769333349c29a8d58932b2c540858a2c931b18d43a9498b810203724bfcc7d0a6a325230ac615161a14f45144973841a083c35f496b841e083456047d58faa48824adc00323e609d47484957841a083c4c14951803a42fc09a4455a0861152480c52f1a95020e1ef808308ed23ee30e8449010611d2460c433231922ae33286692afd1ef630e835300fe112423a4701975a14d45c84645990214d464c463d8a6a26ba30ac5351331179664486148aaf31fc29a8c96810b02141ef935e888f35fc6c08e1d1ae9110ea8595ad017d0b0e037929e81a3031400881750b2a0344161825b06d63f5c30e93430462155c22184471fba1ea4043836b0c3a5084a7e87f129ee22aa2abc08327150c2e043836b24d21c040cb42c38d16031419f82e501a205d400885950436155c1858365058617c22abc59504360314008868b067e0b948af8d8f049236a20adc22103e24672068c0c5002205d42ca80d102b610b6224823082b7096c7ee808706d653f4893819900ae056c786888284b7021c1b5861d0042211414a9269032e096412d80ef05d611d4986847881a310b406280110c3a155c22492b5018a1a2c34987e90ea2165410d8339002205d42f88fa3164e14d411580d10bca2af230ad3cf18ed17963f987630fde1b245ad8b9d171108ae30e836527ee1912068d57d018a2ba400885f902ea05bc2ca822b0a6a2b4c0688ade845703140088adb1cea08aa2abcb1d2afa225a270c5e5084a17721b8c5572a2d04861378f62818b05d4090868b0b2a0dc4062837509c223ec286c62506ea42e483f808724d25564077901317fe1ad44ab44e188ba0e84270445da5de117414a44e186d2189404392692ab203bc3de40c582ea03142ca83710c2a1a2c19e83691086074c28690370be23be41d0890085cf0b9c69b8ec685cf06940d38f04818b05d4173868b018910ee2ab863d0c9d10b62ca84e128f210ec44942e782ea04841b4842d05ce01fc85d90e10e07066c380c0ef24810b9e1bc82e6885b0e741ba837b06e205d409083690d161654353861d245e01fc85d819b01de43945fd81192482006423983050a3e148434585950a1a1c04381842d0c9d1c0e460957d041a1c0a460cbe702ea04a4abc88c0929717c46e048fb86d2210c0e6833d17f622ac16f8443046122ae312808725de0a5412d821f07be11e23ded4fd023200647c347318892187403f84748c8b11247c946158d162874abe947882bb11240ae852686e305d409081d70c8a021c31295590c0206dc30a831b06e225ba322c1750c8a0844300854f0aa6) (ReplayFast.packedGroup 6 0x288c3294041907e0a8c0208a87147e55e43ab8aa4910b086c1728f98907f20fc552866d00822a1c442833522be28fc5368a97113b4ec416e9486910b227441f8aa512860dbc4428a3e9287185416c883f154a0834172821b1f152276336804120da2a1a41fc66d0082466454346478c421a0c3369397277616041f189db0cd6241c9449040808328fc02082dd1139010644e946d107e083c5528041150e2a743ec86470c5228747bb483f907e18541b18a61113a243688c90db12031d7488e483f80822a9c44e883f154a12b4480483f85ae20fa480ca87153a2354a468a23152d0106020889d86ee29b2442ca6105e618545438a9d042644643a287b325b6434c1e490b3152d01063558a9d150e01044428a96808322743558a9d0082185451f836314c20bcc54391f90d121aa493e8aa5277616041a695350bce47d4a2e831f042a5704483489d947e2a1c1519579154a4eec990896c910b112495a404184da221410d80410a6a28fc10582d704da0e3408b897905ca39ea020ca3f110a2a940208a911c761d743e88b9c808328fc105826d071a086c08b81df2b860102442c26d150e4eec40885e726420a8c34fcef30d251a765ad853516bd1a5e340869c820f041c4ee8a73020a2daa15dc6230cde1ab415d85132aee197c332862326e63dd4608866f06ce1a5c34f850f09ce40da34bcdd9224218ac15f8e11287e3ec41249016857f2aac15f8f828577144c08b862326e63a0c12482451d3a0aec747467b89b613c411a460780d23eea289c66f1e49111e337918e809b1a5c50d8513193e013462c8c870c0e111a289c04d18b20d945218cfb20de3494a51890085ff080c3b18942809b1a5c17f8bb5009a326c64f84f989f2040488d873f21b644443ae888523a913e6043836b24d206640df900285ff2ed40268c9b16660bfc6ad84f9284d129e86d875d28c90bfe64f804d19362ccc16d8bb5009a326c1c7875d0ea24754126824f1aba34942c1832712010136026837518b1013602692cb05fe111e6448d4a85ff349402684a70c3e0d9c1bb8963088e4e8c7c4833d05fd129e6ad83771aba34945da84a70cf615e444e87ad2761129e2538d3c888f14f45574119a8aa082c3a2873b0a25013634b8bb514360da45998963193e111c6ad8c0f0e8a1cfc39d91110232013430e9495217201cc03f8735049a24347dc927e82332ccc6ae8c8702323162607c4471ab60ddc9fd8c0e993f349429d8cfa9437286c6ab4c898a5e349250dc5351a491a5e557853d1a49111e5da83690cde457c6ae945911fe316208cc2f329e901360eb850d06d21d5c6ad915f0202075c2ae816f09f2013434b8601229e046401480ef043a111a34bcd25176a180450d8d3d1e3615042538696990f51641088d5a98e7032c8db43ef82120fba62fc85301a22602610d3bb277d2f4e2d583e4976332bc5b7810b14ed20ce4198b7288870d4c2a786250cb61aa432b85250b7e06d4165844301024c94a8980db05492db628f950081ff199433380fe96a73c5c34d8f14940f141c503939a93cb27944adc95b1cf12c5e00a802707cd105e20b8b168c6318c421c4b31873615c2579c49b0ae129d622f8e4493bf395410c4007800e11d2396c72d1762083c564472d97622cc2327c68b1f7e016a1a6c6810e590c2631185831a0e097404b8b53064e0c22164c5810bce1a04a2e834d017a0b2420093ae857f2ad415f423596da193c62f823506ee2f4a2d7c5af29c108d64ef823515e5277e3278c5f0c164b2c65f4955840600f211ac2351982251616c822f223e51523a7c2d718e1193e4a2864f198608d4660874f15e618ac2be958907022f4a4a2c74f15e6193c4a2493b870200423a7c60b197e188c3278cc3046a3304315866f05ba1d0c3238cc50fa21f643a790db0ec629d49b6817d1232446c610464f8c1632fc11a8cc10c9e3314339868f0fd2436c2fa8f750406224c4aa464f85ba193c49d8af3041652343e890db28aa255688c8c7317a524ee3a78a7512aa308449d89de92ab182c65f861b0fa719bc48c474f8c1608b465f464f8c1632fc30d866f0c5243c4126864f15e60b6c1c7875d0d5a1d441a791d518411c9e339942e8c9f182c65f93911842182c65f90f1049a1d3c8ea460b8b2a070211ac235038116be3058744846b16bc63982350bce33144aa87d30fd61a4c32786290cde2db42c38af30c461c9c88d84c11959255632786290c8e193c3148b6d046a179c662858715e60b749658c5e8e4f1d14364864705ba1c9a2c3cf950b0e4afa11ac235193d25166618c2111ff0b6463842358b5e1a242c0866f11fe3984adb83e328ba23c46568235120a32ea408c6890b023984adb83e328ba548491145af8b5e2bcc4a28811198a255462f8b6d05b2193c31a8cc318e20dd461049558d020e348d148118b5e2bcc3278629102125162d78af30c9e18a42f38cc51023550c7ca45af97a616bc2f38cc51e521fa486d881104064c3c5b6481197a616bc2f38cc51e521fcc3b187e921b6188c337805b16da32b44aa8a75128a1c9e8538c5e8b5f188c5e985810c9e55dc2d78c1104062db44498cc50d025274729464f989233145b68c8715e6193cabe8cbe8c9f2db46438af30c9e186c878824d19121a24408822504160b64a4894e30e4e1ce2644cb6d190e2bcc5e981031892)) (q (ReplayFast.packedGroup 6 0x199433386590cbe175c03680830fb50bd6020802106d246ec67c806f1f7215640ae42b99aaa14d4691427d988214d4629424b800e084c010826d0082092c67c896d0c3a13dc92f8998849709f41ba8041104a001c10985e305e638ec6f68f1f0e4a1f4467082d9257e1a042c48649049618a420d82252732328a13ec007042609b4020812904fa266c92f85e284fb0104003826d025209f41bb82b9000e084ca6982d90e7a094215cc00704260a8c60382b90a6a3554340945505b21d146f687b30e521b241e483cd0b36092c95f8cd30aea089431485eb09c210c215cc2a3000e084c020816f1a32515416c81190e8a37b43d986c90b3619242bd84a108c50a8e020800704da04a4621853518a909f622c8041000e09b40948213004214542dc92670f5a1ed43db8747043609f415182b9085a0dc486b8ec9060e0c34212842701ca0bd47ce8f9b25e2010c303442da8aa001a1b8c0071a5e0942151c00704260cd488c93fb04a109f6003821306ee4c3c6034251977614d45df402184a201041b4802123760902010cce90082008446081c484a333a400380410c3a18841288d43038a1d7c0e6c2d9041a1cf2003c1cd06ee001a0e6c27d085a010400382a306e21894286918f257a074c0e686591f722ffa151c00704fa10b422382a3048203140e2437184fa10b431280070082463c95e865b06e227bc1ba82df08b910d673f8c3e885b010413e82a309be001c35f95791182432a15cc5f30d490a8e15c827d000e19b402083692332432c5c082a3104a2cac35f82f312e63b3a15cc041178609f600386f505720d24020836904fa4b246168d2d12c6266a15cc04106d209f49648c2d1a5a266c1b785e325163b8213eccf907761fa486d827d0bc63b844aa911884fb0dbc0628349185a016c0a4c20311263b82003c1490702001c2f1827d000e0eec15c87e8877733e434786930cea162c5c685371a010c560cc824d27a90ae686d8cf91dc24464101805b077505260038ce90a2a1e3413e8cf9029201040b78011069217e433b868f0fd21f9c3a88749023a178c21a90632a820c54386951c823b058c406400784fa04740038535029219142b287010c2a13dc17982410aca01041078ecf085a349a08ec00704fa05242b28041010e047415c82030e8251e4349907113710ae62b28535057255e45ad42b980820a541668562823b01042f288970e8224b42b1400784fa05242b2800701a20104322850b11c21914120856500820dac115816324a61c046ac8b6502024b040df89230406436c14a875d2795001e13e81490aca001c08e8d59070213dc9458700823b346c12085650082021c115847709ee0f2415c87ad112a1c0469c804d05e6047215cc24126d22254026400784fa05241c080071836179463c85650082021c5af82b9192e111426284bf0d2911169c092fb0982208a15cc477112a0f243c88c94804355e444b400784fa05242b280072af213d2003c27d02921594020808706d6001c44b87410406250a003c27d02921a1c0208565094a0ae40038203282a2ea444a94791241001e1b889ef0c4a0dac4228295049a22f412d8021000e43841898b65088a0f243cc8bb3293d0ae617f87410406211414a890d0572354c12d83c4894b09f40a485652af21294020808728f22e2434987e90fe61ebc3b189b904064d0c3658932937316844dc89208acb01042898bf7172a159450d838118a22e9c0208513142e0bfe17986930d2a4ed417f87f2943715940208513172a2fdc0e280110456314427c8ba68acb01042898b9517ee071429a8565002208ac61f84f9171515960208513172a2fdc2b28295059a371450b8b948acb0104289853514362e2a2b1c5650ace158c89a45659ed615948624a1b840601042898b95070230fc1798a172769250e422890d049a0404499819927ae1d72486d11b0e7e4444179836b108a0a5412682cd06962f840a881bf16c9185667c824100820dac0b1925316ca04040df83910eba436c107830c8a1713dc27c870089ef311429a8c5682931bd413e8ae90a16432c31084df0d7e010458e896d054605241ee92dd0c2a19cc34787e921b64464101890c829309f458e86f5008225b426f8ae90a16432c35f82a305e613dc9da82030292243630a84df0dea2fb416e8743165505263378685112a160400895c1029209a41f189db0402241a285c4df2af21afa26fcb150a6a2cb213ec27d05ca2ba44a186bf05ba2434101897321961bd431095350c2a142c2f68a31144614d426f8b0915e20fc450d4a23961a2bdc58c8a3107e2136450dcff312f31a6c802450ba6b2379c285490d80821bd44b6890d054505860b084b52a4d25b6115812884fb01045e1804106d619b414b92c9133630b42bc878d05ba521c13e8ee092c7534c77045e38bc6350461945e38a6a178a4a1c04119d22f0c58e492d840624b241fc295168e4bba3afcc4b1dd11856594853516210a8e56d853515bd010651f80411da62a1c54e82f105462a947a694d3154e225454b42a380823b4c54e8a870cde188435682a314da0d9c1b0861514c2251447f8aa7152e18d450e42a38cde2a74543862100823b4c35682f105ba20fc151894314c20d8c3af861492872a1c31080411da6473473682032a6a2a9a130c32504c20f6c51c836c907f0b741c686770022) (ReplayFast.packedGroup 6 0x3d4422f919f02c24412216c7fb1d150eee15882ad059a4fbc7e782f51f8e02547e0803908b60ec48d083d30492215a1afc2f51f8e0304251845f08b638947e080d91f6a0ac41af43279f8e3f2c1938e2501b2035c7da83bb0c860d2c7e78fcd1f8a02543f08fc087773d447e3848105ea03043c183718002100c1b88e8a80031e1c3c186d5013e000402f434b9f8e190c7e792af1f990c9e7e38fcb09020bd406080ab00c60c9c77181a90dca1bbc3c1875909461164232845f1f823f1484085150a92132c9228fc8864f3f1c7e58481018202ac05480a3064e3d448bc8fb50696100c1b8d0f71e5d0d7e7e780951f990d2e17a8fc701821e0c2518643272a11947e780951f810d260198fb51f8e120417a80c10152117c7db84a304da09c43c192c51f66100c94a835b1e5d0c9e0318fc71f96120404f82f51f8e030405586d10f06128c2328fc1248a3f2401991de85eb3f1c055840b05ea3f2420c84131f8246fc7e143179d0e0be60778fc485eb2f4405582f5248a3f0217ac41b1f8d048e09190f885c70ee4244845107d23ecc2fc85ab24e23de215cce491f6503be0b781731e5e03bc6dd42a3975e3eca13ecf51014e07e2128ce8b028e453c743424b9ea2090688281f99d1607160a3815a82c33a2c0adc7fb1d0d048e0cf81a11e5e020e87b8ee280db3d4474581470e423a1a020c2dd039500866b986ac8027075c18540078082001c136806d0252020c27a800700420bc4a2f800700260104136806d0252020c2538e00810701b404181231fce001a091c15b004201b400382db157239a2036c00700da048c0e28a1d02c218a4271416180da048c0038895004205844a2815a838b01b409188950042004c00381c505f2092c0b08bf72072056a0e2c06d02462254003826d008225b4010830f03f210d406884f704fa13d2091c013000e17940e281230ebd0716010830f00da0104128824101a251640e242518cda2e02125c2db0d9e39d2010c021167a0084020806d000e09b418b896d04a20bcc151874f0416517c603874508921cec44a94910496093481c91e118050a8e010801312f5092e0108beb0a6a30120b0c01312fd05268738fdf096d048e7f388968107020c0b0815a8107004c2ab402180da001c0208149010619bc01087011702225c0ad84f52b820b6c0e68a8f127a0c4c50e862909560e3a010c0830cde01b400980070082048c5c080211c021d7c25695c1039a4afc0fc86290c5628741514021849601b400394e10e8a1b2415c802114390ae600980071fce1792125c013000e092c2f2874f1a85092e003826d00da004c17295c10c42073410594e10e8a1ca439d86c902c20ae416c92bf29c60a042de8073237a56ec26b900920a6424c7f941cd8bce191a091c0070416090412580130c8a509c0034083800e020c0e6812304822e5412582131059048e336804100da2e0413e84350246001c009942717ed09f6336804100da2e0400980070426499c3da87472232560c70041cd810616dc0ad80070246560c933408381062a3c38085b700da001c13680410cda22a444b815b12e613d444a89530625020e03680070082020c10981cd1a2e013433681f905e644646f6874507921cec13e90d3057109f68af847700e6062c642873483f30104036800704da345c4b6827c839b07341c0806d0026001c700875f112a0a8cac19580839b001c10991190e8a1cec17990d31bda38ec0368013039a225431685e5049a53620e6c7d10026001c136899905b24afc32488850c52106c2f58c48810701b4009800704da01045fb81c5039a25b444a84350e9e020a0a4c14903f2056c779800683f351e4349415b80261a720a4c06d08b2004c003826d008205bc10581490bca25b470091190e8e1fcc0fc86928293082c16b8ef30d1e4ff4326945f0e8a1ca439d94e304f20a047a180330e3901b6003806d04163b82036cee1000e004c3c68ce9008201b41a481491fce178a0a4c36505f6058c1af824d158901b60038013109a1e32009c01300da001c136815b018a0d246168149054d056e009800700da1a2c1b783bb0bc61fa486d94e11dc1048e003826d12e62c9c29a8bde804318a495f401382b60104010800704da25b403688c100260ddc40380c5086a300c041867705f2093c9d9843b06f21d443e08123069615640a88fbc839b353c29a8d1c80271874224873105c642e483d86110c2e473c009415b82b60104010800704da25b403682f506ee300c79487e921b607342db42f5800e55e41069415151d0736003957929c210d20adc8c1008101b6036870100da3b84020836923761884412815b00da001c18982f50a6a07345d342f5839a2e2a0adc06d00420104003826d1dc225b427a406d804201041b4800704da01b4337815b049646ec8cc861b0252178a125c00704da010467c896d09ed056e010806d000e056c67c81611332287431485ae82c323fc003415b808219bc1b480072376466430d88ff133501b60368b95008230b441280830042001c136896d11fe10d2041d0651aa101b602083690042092c8dd800704da33e44b684f700da29944cc406d80820084003826d06d2092c8dd8cf908921cc447d815b00820da4003821300da364c356406d808200841b491bb19f20584036806f05ea2ffc2eb80830f5101b60b083271c46))) (q (q (ReplayFast.packedGroup 6 0x3f1c053817301de3cbc7e280fb02d2145472340e9838e15748548515026e055c0748ee282b705bc0048fc11f8e09f490581c51c4905660d081371dc500260b08f511f8e02ac053827d05463b8c0d080091f9215a40ac8fc3076e100421181df0da21b5c36c87170f16465c17c8fc502b603be0bd80ee85f33f1c060806908fa0d7c3724159899a57e2006cdf11e5d00260b08f5105463b8c0d0827d000a3f1c06087c71f8611fc00680d900923ed417c86d5273e3ecc0fe815900d201947e28f2f01f600220acc1611ea21f1c7e1800d01b23ed41518ee303423f1c23f827d00920be436a8159013d0be600292c503be07cc93b42a3800a03dc8a6427d84fa058605480ab1f8e028c45a81611f6909d628a82748497001433386630cd202a46cc826d04e2092a13ace471f89092e1ae8fb283bf0bd4882815b9c4a03649f7400b88463f32002c00504963892002c00b1f92029c0ad82a31f820be405180ab000a02a40ef8f51116a3ed417a8fc7220a44e4368826d04ea09c43b28f791f66190c92b8fcf0bf218348d08fc485470be405180ab000a02a40ef8f51116a3ed417a82a3227209b413a82711ef23ecc0278e490b563f3218bc47d1f89056e5ee814b02b50a8e0058fc917ba052c1518e8685f311640028fc708be3f142328fc10772028c05580a903be3d4445a8fb5272a48b496242a3814e1fea0efc03300163f2400282f51f8e15a48f7814d0da61b5c36c86dd0e2e1e2c74a8f2f03be3f0417c845908be0a8a17cc2f51f8e0304053919f00f2128c743847d05f1077e0058fc900660bd48f786d90f161b4c36e8fc70ad20014053846523a61f848cf831681df03bc743417f9a523cba04dc60b07a5002e1258e2500163f0c00282f5015602a4051800d1ea222d404d8fcd258a077c0bf8fc083bf080c05180ab01523d4445a8fb51f8e00cc17a83af03be1b7c3b9876b04a345bc04e83d30c8619e4785926524cd077e05180ab015222d47da856b006603043e2807904da09c40b78fb303be0dd494a417f884e16ac0e0409b800a092c05180ab0152002c7e1800d1ea222d47da8459049638947e3800508be3f149078d990c863f3c97f85d2801b38947e3847f05ea03040df800d01361c543c3817f1f8209442518e9508b2117c171cf2f054755547e242518ace3f1a0bfc17f2415092e00281c581b23ed47e381618c86027e35a8fce813709447a8400b800a02ac6cc8fcd084a2b3c8f140059f8e02ac6cc8fcb000a157c7e4800b1f863f342128b4f080e3bfc84f400b9f8e3f2c24f800b1f8a029c05480ab1f8e15847a8884f1c4a036c7da809b04da09d41388f791f662ebc0b0409b814e02a40558fc70ac23d444278e250066036c7da855f1f92120417a80c10f8a1b7c3b99395258a0b4c3f2854522de0fe47e085b90b56109c2f9400b9f8e15847a880db1f6a029c05480ab109e389424082f5076a117c16c923d0dbe1b6c3b9876525e6150c21b40059f8e3f2c17a809b1f860014712809f1ea2036c7da803300163f141a482cf1f6d002e06d8fb500163f1c24082f5018207142518785258a1b743e2826d04e20a8a0e2c0db1f6a018c7e38481018202ac053845908ca07147e08fb307720ab422885f90496442c39990f92622069c77195f31e5d092e1dc92711ef248b49ca4241a28a3b8a0e2c45908ca12241dc8fc0813f3f1c24082f5018200343c38467094500360df82f5014e0902005cfc709020bd40608fcf00163ed406d8f51013e3f141da845f094600343c38785038a1df4318409f9f9e002c7da80db0496027a120c6d50481092e0058fb501b63d440d18fc709020bd406080ab0c5e2dfc7e081c50f0e1e8c251854b08b2145498c41c585ea029c3b986d523fa44140e28ee2813f3d440318fc705ea029c04f86d10495002e3218fc6800b026c7e18fcb1f8e03647da8005001605863218fce80173f141da80d71ea203647da8fc71f960bd4314816100163f020b0c0390fc2116c3c38785001a09243b5877d055a0f4c42b91a080173f141da80d71ea2068c06c8fb51f8e120417a80c1015602a40058fb3055a4e7c36287730b720fd43208fcd099247847e484270381002e02480d901524b1414592571c9216ac57f400581ae3d440d180d91f6a3f1c24082f50182001436886d90daa1dbc3c5939f064e128c3218fb3075a11642448fce800b035c7a881a301b23ed47e3848105ea03046cc81610946190c22c8fcd1f9e002c7d982ad273e00143b98326801712247a585c72085001606b8f5101b23ed417a80c10156002c00283af21f247bc7e0910b1f92012421382e2864f0bd47e380d91f6a190c7e784810182128c22c92ff01ae3d440d180ab014e36641fa87c9099e16e47718f4b1f6647dc3d2854b0a2a53bc227866b00561a1c09d416181ae3d447e3848105ea03043c1837101b23ed40558d9905620ab47e78fb30c1a058422886b12085058606c8fb5055a3ecc15883bb1f9d026e7e5832702c23f1404d8e2501b20d2c7da43bb81022ebc962409b9f960c9c0b08fc501360bd4060834b1f6a036c7a883bb1d0e051c0bd91dd22090eee0b08fc501363f1c24082f501820eec36886d903ca1e2c2518459210214542a543bb85ea029c216910482c33f1c24082f5014e0d7c3c387850daa1dac3be86dd07763ed406c80db1c4a) (ReplayFast.packedGroup 6 0xdac00c802d25920fb20c4c189076e002c8748de90801073e0618e87001206ec0d881b71dc63d4479781711be506260c48fc10aba3f1c00481b91f8a071603b90988373563c8ac87e0831f4264a9895df084a444a0c4c0c31d0e062477180e11f823f1c7e4841909861574004958f00f61b4c36b86d9086243cc3cf878b022214143f08fc52a6217a4abc89fc831315cc0d68fc11f8e15740048d992b1e01ec36c84310f161f847e295310b9a171400e41158926540498d84591c4a032425140c3822e001c2ae800902de030c712818d03123d44797819f022a3f047e380d3038e05ce38a86d52b1d04560618e25031a3d440c48f2f033e01940b780070aba00247e380d3038e1c5438c86d50f1604547e1847f236e2f44ab2816105a63de41768fb4822b030c712818d1ea20624797819f000e1574004816f1f8e034c0e387190f161c5436a8191000a0454ab28f79220e46ec0b082ed27de108c906416188b211ac18b84a2822b030c712818d02e6001a061c00702de157408a8fc102c23d447e381730067030c004910500661b5c7e587170f2d05fe7d98bb71f6905ce2b985710f8e2f420b0c1151f8205bc0038183039e075c79782410186018c7e38fcd02c2056c23f847d1f863f14211909882c33f1c06180090db61b4494291051f8a102c84c8bd082b7069400486f90e0e1b9487d928305560c3c8d4411582de0024089d20b1f8d03de88280c3241100ce06980090066441436986d70dba1c5c03c92851d2a116417140018346034c00487870f12000436a8717220a55943e68e2505a23de48868fb4813f302caa3862f013d01ee004958f0db21e2c3f090991f8900feac7845b07624d4c36940099f8e001407b80091ea201ec01f81da80f7002403d8f50807f044c07b803f00123d440e8811521de40fc7438017027e04d477141159b3200140048f51007e03dc08981d1053a462414c92c4822700247a8800501ee077403dc1ad1dc600fc09f807a81ef00fc0048f51000a0634743813f1dc606b407b81e3035a0ddc09c40fb9b3246e4024800501f503de01f80091ea2063c0028d990d5a03dc7e0804901f7441c237926b258903de01f80091ea20614797818d1d0e052c7e4856b1f96157407b8fc50a322e8207bc0091ea200fc6cc818f0d5a06340c2846d160e47ec96240e9892a028e3178fce80f746147434077884a3f32022c45f142900fe022803e80db109c7e6403f80123d4403692c500ee00fc7e08fb500f63f141dc9395009e109c2d5821b07d24c24977407b80ee05bc712803f1f823ed406492850dbe190c9f787731f9e109c2d580950be63f0c2dc916080ef00fc7e08fb50c863f3c7e6809517a201dc213807b1dc604fc74387a1014316ac962407b884e450c0838e8680ef3f245ee814b1d0e03b408a406d9f922f740a591451d0d00fe20d803f008b00248fd8f50807f38947da80450ed63ed4712803f008b119436f877f0f8a3964321826d04e23de47e78fb303e22ebc16282651f8a17e437f403f9f6a119401f80091ea21dcc9ca92c504920114743806d1f8645145ee84250c862d3c7e7406d875e0942022c0091ea236640a5813f1f923b8c0228fc3084a03dc8a3802b01f2427c2024045875e0f4c2ca8fdd228d01068a38ee2801306fc74581b9037e07e2002c0a3014e0014331807b1ea201dc71280a102de00240a3806d1d0e0114089400980ee389406c8fb500123f2c03d8f511f8e03040208fb301d20a2c96240418346158424091f70e2e0102074c005015207f41ab8262814301dc0748e2480ef00247e5807b1ea23f1c2b0848105ea030405084a30f0a1b7403b803300f101de07d8e8700f63d4403b80a702de05cc0bf40a19f8e11940508fc081f73f1c0048fcb00f63d442b0848105ea030401d817b026e3f040508b7d00f1028603b8fc70156116422f93191f8901ee0048fcb000a02ac05380a9109e036c7128fb501423a1c07d870b00f609b4138824b1f663cbc0d381fd04c605dc07191a680f703ec36f80a7015202ac4278e25006601dc7e380c1245248f403d8fc11f8a116498c40fb81423a1c05380a90156213c712800505ea1b54882813f01ee3b8a050c0a7015202ac4278e250066036c00286630cd20bd47e380a31b3203c405080fb03e6240c1d693ef043e08642ca85ab04da3f0423292290dc60f4a07dc0db2589028606d804b258901de00480050cd21454292807702de522400240779f8e00247e58481000a03040748e2501f63d4406d8fb502b603dc77180772ab6058479740778066018c87f86e101420b3c03b416181b63ed400282f52912092c0c187df027e3a1a07bc0f7228d056e0048fcb000a069c0d48f2f1dc60cb4937413788ca2df48e940fb80123f2c0d18fc70ac206fc00280c1014e03ec0e38e8b01ee04d207dc0091f96068c7e3856109022eaa077c1e50a9503a600281371f8e00247e580d71ea2158406c8fb505ea03040558ee31d1637cc38a87110daa122c59f81df1f86190c7e092130b923f3a004c00505ea03040b08f5102b200247e0827d167e1b4436b87070e2e03ec79780e901de38940b08f5101f63cbc0b88e87000a03c40ad918681f700247e082f502c209f459f86d10eca056c0028fc7014e03ec0b4921d04e903be0048fc105ea058413e8b3f0da21d940ad8f51000a)) (q (ReplayFast.packedGroup 6 0x1c60478f5101a600247e580e90ac2071a023c0c31d0e023c7a880831e5e05c40cf8065008e022c7e380710012001407782ab196503be23f80d30ace46da041c00d08da3664041818b0d59020e045800500e2011c0db80bf0a3e0e0c9814047801a3f1c0238fc1081a11fc0478f5101a611640618e8700123f2c07481a30ac2071c25181710f0e3cbc3b9808322dd022e0068fc7008e3f04206847f011e3d44069845901863a1c004849308823f2c07481a30ac2071c251816f02e21e0c797848b27723b8a006c08f1ea2011c7e080c31d0e00240028fc701a6003405d847b09263f2c07481a30ac2071c0b7817101163cbc00b958f02d21b4428a80ee801b03dc7e3808f1ea2030c74380e302223f0c840930b0a2a0032088cfc7011e3d442b380091f8e011c7e0958f0dae1c5c23f80f7011e3d44069807101863a1c00281cf017e0aac0888f2f0a3e2db4229802b00360f1c089411180ca067c0b88c7281ef023c7a88fc701a6030c74380091f96068c2b08dff01d3011c7e0800902e5038e0238fc10816103484c8fc2811f003c7e3808f038a3f0a049c51508ad023e00480471f82563c368876f0daa033c002809d011e3b8c03d81ad02723cbc0328093034e3f2c1c3826e812711fc03880050dd20aac07480be811f11fc00780410012011c7e0958f0da21be436a80cf000a0d547e5856b0dda09bc79782ab00ca0694374404181863a1c06f80e10081011e00780c31d0e00240238e2503fa3f0c7e38033019205ec0bb8f511e5e2f445a186d100f63b8c245815f1f9501ee07a9146808f003c036925c801f003c03d8fca801f030c743800f1e5e038c07b8e251f9200146cc808f08d611b47e38fc1008e021c06786f302e2462c7a84047818603dc712808f08d63f040028e87001e3cbc07184591f8e011c044816f02d63d442368d99242d011e0618e871f92130c02184190012011c7bc958f0da61da487983d5041e0442047c49301863a1c0078f2f01c603dc7128fc90012001408a8fc10266023c046816f003646cc6ea844f0de2024c28a91d88267030c74381151f82124c0078f2f01ee38947e48009000a09b4099801b008e113ca528f790a2a17e420e8df11ea209bc15582591f6607ac129872f0daa563c7e34133822a3f04907849301863a1c0078f2f01c603dc7128fc9001200146cc808b02de46cc378870702d63d440aa84531e46546c28a8157034a3b8c8f3813282d7030c7438fc9001e3cbc071819f1bae3f1a0aac36b1b320a5a08ac00f01ee389403880c3000a4acc02483b92a56490c4fd83ed04de06c47dc9164801f03dc7128071000a01ec7e584930a3e06dc05f800f02de48740b58029002e00ac0458089176611b412b83630caa0af48b28cc8801f3f1c7e480f71c4a01ec7e584930a3e4c6c7e0841901863a1c2618043036e001403880bf0012045477180e123661bc437b872b0ede1db49988fc32102577c22c83d1001e055498181851ea215a45c741558bf20aac1a1825f04aa3eca08ac07b1f96147c2498071000a03d40b6837f240d01ee7e38433019e01ea089d0e5011a3ee43ff410f82f600ca07bc0c31d0e0604019407b9f923f1403880c31d0e00d400480051f8e107c2af848100be1b4436b86d90ede1be43bd879f0f16440c2518ee308b2044c0878fc1081e3f0c9f3908100f654c42fc8515086216e42e480f71f9e02fc15595288227157c7e280c31d0e00242488fc309921304280410f9f923f1c2af841f090200240618e87006a017c36c878b0946116436886f922063b8c36b879f00e2001498c851501ee02fc15584031e5e03d408783e5292e42644798fc300b61324281410f9f923f1c20f80c31d0e002401a805f0da207942af848100163f0c264854681ef030c74381ad036600347a8403ba96e1492019c03327de00cc7da8113022a013c00485ab00761f7c1368271057100ee5018bd08067044c087826d0066102c5e883b722ce1002019c10f04da044c0618e870066038c7978fc70076002407b845908be3f141dc8b6d1f9607cc90a8f50822b4b140aa810f81863a1c01980e11dc6038c79780df022601cc00487df08162f441db8401228e459c55a88d106d6066a019c1131f8e030c743803b001200cc7e4810f0772045407b87df08b209b40bf8155009e45dc1f385ab085d05fe0618e87007600247e3811300663f2408781150fbe09b407b845927ce055402791770b4a05fc7da8271227e3eca0bfc61b000a54320aac26d00e60014962929904e5045620981e91f85043e0198fc91f8e030c743803b00123f1422f841f01ed00ce0898fc701863a1c01d800900663f1422f80f708162f443e38fcd012a06249ff85088067044c7e380c901863a1c01d8073001207f47e18bd1187a03dc3ef86d10da6116413686f90e0e43cc08780331ea2127c08a8fcb06aa3b8c8a390f7005245f407c8f2f034e0554292834303f2513a08ac0c30012032403981fd1f8630f436c878b08fe0ee4038856b022a1bb40bf40339f8e030c743811303e600cc7e5855d0dda14bc8808f2e82ff14540bf8f2e83fb108484c41f9a6823f8a0f9c0c31d0e05ec2b0803282ff030c743817701c61b4436987070dba05fc0ab41138012044c7e0417f81863a1c0bb8005034e3f2c24988d710d605fa041c4cf0105077e1ad82671ce2) (q (ReplayFast.packedGroup 6 0x3dec4d4854d014b14bc4d640a38cfe26a4003852f0b7e26b204fc5810c363f4c3a9956f20ea555c94a92111dfd026e33a89aa812b004434385bf011f26b4046c52f1351022e4d19375130502261b58087062a2112041c6730bbe170203dc623272e54d4522804f22ad01b6450874b2711011e31582dd0f9d00ee937953d0075010621190e8806f0b9410d8037008e0b640204047806e011c036821b05ca1d0455b82dd008100de5b082dd006d01c62ae8006806f00dc023820f00f500de023806d05ca020c038840b00da011c33a88b90ca6120c34787e905ca0d044ab8ffd0be2109c21285b91fe23fcc01b8597075e0fdc3b8820f041a081443286bb023e12bc77887dd21ee03ac79b407185ca17dc03840838682255c2748ff880f7083455f404785ca2bac023807b04360d047c58f5b00ee05140a58ef1228a3a5a03dc04715d6086c17283411f16053403bc997041626c2023caeb05ca011c2f8807186823ff2023caeb00da1a4c3f98763008e2d841ca82e50b720d047fe8ff90bee109c2128ff11fe63fdc3b3847f1c662d8c0a381431d2e1fd4778404795d6086c023406d9552086c396804785ca01061a08f8a807f00cc3f84035870e46c2019c2cb0b7d002e11f8685262d00264789316800b01ac03792b9024e21fa000c00d000a00040058fc0800300cc7e4800d0816030c743803500023f1400484c3007e3f1a019c00d00ee0012006cfc700023f140068fc107620024067841b08b6182c3fe400d800a0edc200945b21d23264002cbd11f8e033c0008fc5000a3f0c97987790db2020a002c041006600347a8800f035a366409c88ab01863f240068f51035a00047438009000a076c09c90f706de435c7978529130202944ec81531e010106019800d1ea2003c0008fc501863a1c0048005228e01ec07c91331e5e3f2c29585191d3500ce0068f51001e06b40008fc501863a1c004816f006a00cc020807b02723cbc023856b1f963f1c5e881a70a32033c99b4047801a3d44002837703c500ce0078fc31f9213247e58033002e4532019cfc9001a3d4400781ad006604e435084e6806705bc0068f51001e06b46cc8135006610a40158e251e32485c23783ec801f3b8c7e180011f8a030c7438009006a003c5e8804725e5003e0078ee31f86133c2668fcb1f922f440068f510ad606c40618e87006a00047e28fc3076a12140048fc7019e017c368876f0eca551c8d684390c561454a5c8fce801f3b8c0078fc6808f1dd43bc90a30db20434096400f88b200047e2800d1ea2001422f845b1c4a3f040248f0925661b9c0b78f2f019e06940618e8701c23f0c0068f5100023f1400786fb0dfa1c246058157055614647e581b1109e126c7e782b1056a3ed41438fb2801f030c74380e100023f147e18485001a3d44034800906aa3f2c0d88bd1006a017c07d815b0da100360068fc70ac2034c0008fc5090e068c03480c31d0e0024007817d236d003e0238fc1001e01b47718071011233347e782b101163ed2044cbd10daa3f1c069808381863a1c004933a80e301c471280471f820124035800d1f8e158406981a30a8200040618e870012001438a81c7039605bc0b882d501123cbc7da8287052603d49dc82332646148a036c2ab001a3f1c2b080d303460024002806d1f6a022c7e780830dfa1c548a9408381863a1c07080471f82003c00680090105022e15580711c4a011c7e08049000a366415a8fb325520a1c237839905d101b67e3864300da3f3a041c355199a3f0a036c0c31d0e03840238fc1001a3f1c2b080d30346002416a8fcd0396025438a8fc30dfa0d52007c00d1f8e15840008fc50012003c0dc8fc0801f003c0058fc2801f102c0388e25001a3f1c2b080d3034600047e28009000a0ed40238fc100da3f2426484c70eea1dcc38b8787001e4722023c0011f8a00347e38561001206e2007c16f02c2490a006c00d1f923f2c0008fc501863a1c00480051f8e01c406985691c4a01ac32a8fcf006a06e420f91ef1f821b4436c864300921cac3c58fb502c2023495482ed04da3ecc7bc81eb025d00367e5800d17a200240618e871f9600d4065805f0da200347e180711c4a003c77181a1037a020a007cfcb008e01c4712804900d6003c11a800d1f8600047e28485076a00240618e87006a032c02f86d10ede0fdc33c84d500d200146cc81bb0106067c0ac8f2f01ea49bc32a83311f9e0ef42dd802f03ce1ae407280e70f363d72041c06b00023f1424283b50ede0fdc03480050dca0aac05f849b014501c6061810f1d0d011e0008fc5001a3f0c24283b5001e3f04023807107ee01a47e380d308b6048c2dc80c31d0e010c0008fc5055618bc7e7849b0c8217e40e08595263d01c600780011f8a00347e183b50ee2011e0618e87008600047e28fc70ed2116c04d400f80da003c0368fc100023f14004855d03723f1a007cfc1081600047e2800d1f860ed424280091f8e034c22d958f246a1b4436a876f0eca391c21c85150c563f3c24d855b013d003603b818923c63f1c3e38fc10a120d3420d81c08003030c743808f1ea200040878e248003023c7a8800f1f96068c7e3800f00e205bc0068fc7011e3d440078fcb0ac21204069845901c60004251400f808e3f0c0478f51001e030c7439099031e102c21295311e5e37c428a91132159) (ReplayFast.packedGroup 6 0x413c75a8f110262411205ec54f0a4e148c343803314820e0406980bd20ee20fc0ef40bd896600dc41f9595053d02d601d800d1482153c1c0838901a6076c41c80db01ae02d405e860d0c0a44ec356866f006d02f61c08ebc816b153c1c0838910723bec52086870f2a034c42586a906da2b648218ebd1e960a7c30487bd0cd6143c25a88fd13a100ee006868700661e54520854f07020e24069884b0cda141c561803b0c1218e47dc87bd007e21ac4278efb107219ac7a58605096a46ec05a95c724b62f2a05ac69b24424ac414f836c8077003434380331482153c1c08ebd0c82075424a8527030e0614b0091bb0a9e290434380330c8212541c4879507023af47c281350a0e034c01d8a37064602d45e1875704363e0a05acac319ce3a6405a85ad1f0502d63898235107601e46f28cab099e2c0480a40799952307457788ff16d100ee8dd854f14821a1c0198641092a148c33483890f2a0e0475e8f85026a11ec2838ac301a61a6c91080c7264e4ac414f803b0c4e169c1f98461183a2bbc62d8ca7127a32a201dc54f0a4619a40b785070cda13542ae851508b21d5c23981c123d22424247803100f21b6c3b281e50a9606a43c791ad1df90036006803b01a6153c0d780b5015202ac06081d50ada035c5a893eb027602f42838ac314b607041a983e50be61c4a05ec0d30a9e157428a833b01f616fc330865f0a465494a98926d020e1ffc00880bc820f034c01b40bd81de26040318ea51d263a5c72b8ea91d423ab424180bc81f7034c3208883006d02f615681a90e0902d60d780d31096153c05a8227059612541c5902303b502d60d7800d0076034c2a785bf0cc2197c291952524da041c05e81db01f604cc05a92ef053e183c22841338a9e034c9ff8036820f153c2df86612a4a034c4258107017d00ee069884b156a21aa006c0d3001a036c90f92c906c64a4a006c0d30a9e00342938523035619848d880330b7e49b40b191e114f21902006c0d30a9e00340d785bf0cc25494083803b01f70614795403b8a9e00349ff856d01a616fc330952524da43c4287833b002249bca9880fb1d3200ea083c0bd14f2058c53f40fb81a6153c00693ff0676031c2b685bf0cc2549493690f1002249bca98866f0aba143c205803b02de058c0c386ad14fe02f41639183085616a455485db1fe238cc8058136807729e44c080ef23063a947498e971cae3aa47508b371d3d003633781bf01a6212c2a78629092a3d2c16587f10c8217e41a98583089a181420486ad007604cc05380c10ada035c0a0867f0a0e46c492d835112321a6c173800d02b2041c4b380fb0f0237bc51941418076153c06083530bf218a4069884b067605045f3805b1af600040ae815b01ce2d420aece571d5206a40ac415b9f2a259a0acc0031d4a3a4c74b8ea9090209c40f6414181a60cec0a08157930205565548e968283160c14f89eb000226042ea41339096089a069c84b02aa544c21d80bb015602f4069854f06ee0dd40eb8839024215b43308ac7073e0e84014823d1fbe4b12069c54f06ea0d9c96480d3149e04cc0a0852302ae02ec22581672a2600a400b86e7074253cc7ee829e82af212c0aac8ed2a2505061ba8443231d04ce25a8f8e81a70d9c2a795250a4e243c32d84b320de12544f38450814b0e7c8454095811a26c4045c08b1f0223047af408b9f02025404540a3829a52f204ac0071346028c4d989a9012a034c4d0409585ba39b44cf80950149034e7c0808d136251647af40a3811a028c4d8400d866e2e6c006408b936e331c4d4808b1362116409981410a7a25a2051c9a90c7a26a47be85e72866203c3108e612a6a0b240e680a4811f179c34b408d800e022c4db866d13523d7c29d852f134e26b4454867f018602342a7808f02ba46c2046c313011626dc4d1866d011a26cc31580d3237618944c1893d134222a47af408d9346022c05189b681170234038808a811b03447c0408b935e203c045808d135a229c3de8f8081171a2c1bb808a829b141c00340e3a866001a04dc3870702239204aca410c522182047c80f114e02ac05487f12a26023a045c9b7012a18a404d83130af2038c347808b07921fa43f787c10d9217f494b89a6812b01c404a89ae82831a2c289898305b23dac4d284a1135e1a4c3f786c9257e18a428790c3200d04ce4d3862127760f744d9867302661a343f786c91e1e0c4c07481410a26260c95f862926de43c20a0c9a707ba04cc9dd89b30c423c3c1898325135a14cc4b4413389aa04be1ee93bb0c420eca093cde90cfe4edc76f866d0b0214740938811025e526c72990b1063e24fa097cfdf21ce12dc200832928b904b62c093730226396a093c67f276e3b7c31193970646394a091c0191bed047e33f850e822b041c6ec83f113ed044ea5385b082233ac452481411de9043e14892c8821b16142da40fb891e1fb40bb938480ef255c03b40f78e5a3e8a07ac1d903a20de46f480be81df260476b409f8cde18d41bc80b30d0a027a075c68b17da016a074d2ab00b5039e2c1832f042a085c181844d005d0396310866f0a2641e400882fb2891038e947831281a73d7c35486ab1e4a4c544c189a1049e255c42b40cb845e0002051c9a90cda028c314863501960c4c4d292fd0af21ebc97287d1134e52344c18f251ebd032ea198f7a8187))))) (q (q (q (ReplayFast.packedGroup 6 0x17c40468f97079202b47558397068102b64c08dd90f22214a046c6a90d560dac83c8036804b05ec012808d03021ab48af85f10c4a254401b818f015a15ac45d819984363c1c7b48fa31d5604f403b40ad8d6e15c4982837706ea02b4113418f8aa60ddc3008187867a317c7554181804a17c46e088bb068105ee0d788be811b15b42a985f11369009620580030aba19b407793b70a0e42f49cd91bb15b2457c84385530c4a25440c3866b004a4f1c21483bd08de0f7c0bd81fb03fe023419b818103130e1c25d408d8792086c86183750119061e8dd8625043619b4283908722be25449cd8ad9217a102c001855d0cca522caf394eb08520f24237893f01fa0664a2294f3030202361d0818316e620cc4298ae3139602344ab8dec8303189410d868b26f206044f289670305060610d8b0100ee06047c8405996e6389c41984ff0f3a1dbc9798058830739dc74241819c4e2dcc4198485076a0fd43ba879f15c6140a0bfc5c923b64ffa0bec2d9294105ee33685ed237619ac1f6861d0b2505ce34091ae82db0dac14b416b939214bc0ac89cc818f16042f38379214a01ec2d980c711ee08e20b0c1611786059e0018d3282c3255c0ab81610b420f344c7416192ae1ed43a39119130e1d8c1ba911d1311055e4ee80070a5e055a0afd0c10fd64bdc183415d80f654d20adc581018d0566001800682af000c4f0415590a6102c1e583cd079e2a0c0828b78828317b40a041518cb63bfa014d5ab0051039611580e4828350cc50340c981924a1209bc003202504ce2c68c62826316045fd4123836a0d62083c6ab1c2d03ee2f0911281e3013c59d40ef8a0e422a073c5e7293503862f3812680f7179c1648e6100f6439a069c51306e5031e34085e71ca616ca060cfb921e102f634787e90fde1cdc05ac6c9013f41841fd948c81330dd404f405187b24b72021c243010500fe8fc891c807703c433385131d8500ce1378f4f0dd500a60738308802f3b0420d8eb4801b0f2c107937b0c05000e021879509aa034c04c9513037e4c1c0018def1ec9000e00180d300a200343ca80172a4a143c9dd8037001a034c1a0803e802f0264069854f000602cc008879509aa1a4c3f490db0f5e010c42580512a2606fc98383891bd2082431f884f186e00cc1c088391df600ec342852102ce48cc99292750052005c05a862508860a7c23c866b0b86174410183c90aea230c186859d172d02d6110895b143e14f4572409980a2010c01d800d00060824314863f0a9e02cc3ca8de901a6212c05a9525036a02fc0199513109e260404c80c1158e0db41118029002e1d5c11080bd12b60382060c0d3001a000c104854f00a2549429180431df600ec1c0835106761d5c6b892a31fc10266021800d00a22604069803b01320e042cc833b1ae1026602880b50006082431f884b2a4a06d46f48043001a260405f80331df600ec22185c30132573a05ac00d0f2a02d4060850f007f014432d8599096a000c34280d310960214a898ecd228e00fa060c0b5008600ec0068003041218fc6f480d3109603041c280bf0066055a060c043001a034c028854f0006082431480b306da1d5c05e8981018e0304070c53d1629031e29e8b908183031c06082131455031e29e8c4481830bcc777873f222253d429e8d26817b298c5378a4715622ab451682db0426257a05ac00d01a60d02028c0511096000c6f482090c7e153c0598817036a02fc01980d300862a34008926d007600343ca855d2a26213c4c0833b01de143c7518e931d2e3a942058acb04e23eda028c0031bd2153c05988170d0a010c54680d3036a46c41a8801124da3afc77d803b001a502c4c091a51ae1010e4e18002807f28a4208403b8006270c08b400d800637a4342884b2a2600fc08b80030d0a08246f4854f016619b43ca8507109618fc00680bf0066544c427803f1df600ec54681cd0086189423c91e922e2048a021c03b0006212c3428de92a2600fc2a780b3151a0734006838110723bec104863f109e19b4069822306da086c10092a31fc20144482403b80061e5406982090a0e212c6f4863f001a02fc01995130d0a00fc77d866d1bbe0cdc3368edf069a172c2e181c109660fcca1092c48067036ca89400d835e1542001d5131096153c001800d03aa060ca9285270cc200cc090803e801b045c001c00d07020e244258687008600fc77d8033109e21ac001803b01a602f491993a7005202d205ec54f07020e2441c8efb14821a1c06995250b1e196c25a801d068202d491087d503ee0a7c1b686ad1d7a186c2f840b586820cca021c00d000600ec52086290f2a153c1c0868701a6125431c8a790a4e148c7c2850f02a2061433488b308e60d042f887d508c23a6415387be8047032409b400380760034520854f0d0e212c05a803f03aa11ec24a86390932149c0c381852c02153c291865b0d5a149c0a890f7148218a41c080d300063a643ab82230086008c1a081548087016c2d6834114f5008e069854f0f7e008c29d8a991902342416d8bac8047267456481091629000e3ca850f0816153c29390f7061e157428a80bd08e6189c13680c100063aec82890551c96010c7db4003818e000c72f8ec500463b02063c04301f6031c78e8f211f6e3812063c0e1018d03ee82c8e4d1f6e4172063c4cf22f64e4c2a340c1a08e) (ReplayFast.packedGroup 6 0x16540e2888d122a228c014403f81a600fc0ed40e583ca039410181eb038e07a20f5c73700d2018c033887105ae09da0f2c73700d2018c0f281eb25d221c20f5c1e50e6e01a403192e903d321bc432852f10ee1d440e288a30a7a21a4115883c81cb1d44032805b038e03920f2c73700d2018c033887d10f5076629d81e5000d07160e287e900ca01a41c6801107020742034c06503b21a3c034837703cf019433b8675116d077e451889083b71d440cb81df1146076a0efc7511196228c0cb41db8a5e233a0ecc7e90ea201a403281db018a0764965889f11460dd446941d980ca03143f4875103b221ec43381df00b603964328871114614f42978869107a039443b41df8fd2436c101930f10c907460ef87511146232c0038751114614bc0e841df912214bc0ac889a83b70ddc03441d98fd2071e39b806300ce24ba034c1d90fd21d440e3838100d10766032868f0cea238a0e3c887115a019426888df021220620e2c065015a1a4a0cbc89b0a5e2242032c15900ca065c299853d1249065e42e852f10a900a64648029122d01960328007032e000c4a64197838e01960328006830b188c9cb4069918a228c443406580ca01a403381c506d646ec0cb828f03b63cd40ec818483b754dc3368f250395065e33695371e4a065c2bf81cb800651fa0cbc06300d2065c1b591bb051a387c14482491c6d065e1b5953723760a34144806500c6072c70581971c0e076c99382431c11076e0ea825704de076a0e5d5370cda3c940e581632802076e0ec856c839754dc00181ca83b3141c0f541cba77a4f6487241c5839607120c2c1850ae5073e0c68572839b082ca2341c5839a0d940e281d9112107160e2852f0006226a0e2c1cf021214bc0e281d18006233a0e7c06300ce2064405881511461d5439d887c839b19b48dd827b039a076429d81cf101620743ab915f03a1073e08481c510d223243ab81ce83b3019403388711196082c86641d183b6073e0318067021209fc0e288d2839b46ec336806300ce07340df81cf0a7607643ab88a911d6074443d41d980c6019c46d886f03a321f41039136839f46ec13d81e710e1073613d81cf10e207344898531124a058c0ef92251256186c79141cf868609ec03180670a7614bc0e8886f103a073c084861b04fe245a0e8c75722be22a466d89468397001c0e5866d033e141c0ec81e903d621c4432880b021214bc0e288690a7621bc45481d083d754dc336822d1e4a07ac47c89311256244c92883cb0f8507ae03480670a7623d448b9261123507a600381cb03d207640f688590a7607aa0f6c53d107907ae29e885083d3001c0e581d910e2215429f885912250766031806703b2224441081e910aa041413f81c51256232c1b087570a7e244a0f4c1d911220da48dd81e7839a244c0f2c531000624920efc06500c6019c109827f219a040475788ca839b18743ab8931039a24aa0ecc66d0a7a076413d90791081076629e81d9100a0da48dd853b103a18743ab81db906e073441841d98a7a09b40318067021209fc084852f038a14ec0e8884910c621441b0875683a30da40eb91bb03a2234c48b89470c3a336a0e8c1d706d208a43ab81cf9192336c48a41cd80c6019c92891230e69072e0038003129a071e2978934838b258445141bb8d1600da0dcc595006d06de74b813f1de106c65b88245082d06b68a482a88357184c9538616835335c435641a7981248a20d1c1ef1819067e0528006831f063c8ed40a5814a15ca0cdc967041a214a0c3d191030d0666336867f15b1063e24b91e50bd61f5a0c4c117224e3c947ef4187aa7a15ba09ec05d012904e62d485f2825f16242e490810c21035e7ee912681ab14f452a40ad800e000c4ec80ad0a6214bc06b8cf300b60354101867516f2224c3478bdb0fd2436c88c8381185d035e05684d50d16282409784e6815b27a400380ad097e14bc1a3928e815b02b4abc942281ab0b0467f40ad815a035433a868f0fd21ebcac0899081ab2e14abe8b08815b02b4792934307924a3c33a8b852b2e4e02056c159015a030e4de8ef6815b05642748d32804b009432b86870cfe0cf405688bf0272030c0c38f250331030e012867f0be102b6012867f0be2009433f86870cae02b42a9856b136902b60c386011e4a00da012c40b08b2000c2ae80250cba030c35b939b0ae2048c8fd80ad059617c47a08ffd206640ec0b280d50902000425182af08061e0a061c0250aa6035c2b989b50be203bc06181d90311030e012855301ae15cc4da85f101de05ec3338003116204f40618473109e0de40c4c31d066d06065718b7281870094333855302f6000c45880d70ae626d409e92050be203bc7e883d707be484c0c086ab0c4a030c42190fc8187086c32e8667003a239c19b90c307422dcc0c1883315c6448442989bf29a6030a0c0c65d0d5a520c1d288e7066d04f6a98826f085211a499a87ca81af05ec012865d0cce007417785070ad617c40568eab1e0e06647b4813d061602546ec8f4d10a502b618e833c804b00943558003015a03bc28390bd037e0e941d983370792060406b8dd910a64da43da8763072212a20c0c6ab2906062206bc0ad01de009485e83a5066e1aac28383b307be4e6c354817b00060e9c0ed8ddb01ae059418d86b507020db42c8821f030502b601286a915b2)) (q (ReplayFast.packedGroup 6 0x4de474c810f0ae20c6c11d803b12ee3ccc42d413d8cfe468c19b85e7173602244e080cb142503960cf8013081601a40448a11140a031c5098ac307e20ddc50989c1173608bc000869b1fb1022602e801280d31654072806900260f34044813d041e532a09ec2dd00d1022603482dd00d2004c044948725fa0c4ca9b853d14790226044838d03d6004c1e6948712d61682044cb8701122c2a034c59500d20534072896b00260f342d087b50e8e04f4009819f09aa25ac1f7899328aa0ddc4e0414d80d2165410d896b002619b42058c7716ba0b940f583cd1f1a12a41f288a9029901a60098595081601a404a8b8716ba0ddc1e6819f1682456c42c8b9307ca3dba034c595002601a410781b900260f34107819f09aa0fbc9a3837502d506e64e984f307dd05369a38c1881130b6c71d91ca810b067c9a84025822e0092039c53d144d004e0398013010a02240034101a61e271a044c071068e02340448e9901460a6c10183470201048634787e921b64464ad741018d1e1fa486d911914be14fc61840a38cde03a40e2805b0cce197c2c28ba3298a3b2a044cc2305e61a3c86f87e90202436c3a883070406016c0448bb0811b188c3e9408580e6004c0428071000e55e40464099815202ac472408d811a0264675853b1a1902666268c8b1a1a34ac29e84db05fe2a7a046c94906c633cc31286ad0cae34341c1853d153e0c2c11887f103aa0482042c00706ea01c49658377068e03140348c9d1421004e03980850146001c4948013152902160518ccf00e603340a6861f129e02647ee860f152a24a40468085010e087c3d481ad0616320c895414d952a096c49440cd814601cc0388d4d0132351c44e8c908133188c337907d152901ce03880a3013201cc0668ccf029a06e4026838103a106e69dd8928829b028c01b40cd81320334038807301460534105889307022f520a6c03703d6053402d90e703720d1c3d38563288506e602d82030d1e1fa439b8279049a397449d414d84164eec449871f26ea0e045e4411d849a50d2066c09915ea2b9c0668b1f03d604749dd87271641047658185370f4e50ba066c099014606e2039c0a300e2047401b80cd029a016c07481eb277601cc5918743164101ce1058073039905360668b25189e324416d820b18de35342c183ab1251033610180cd164a313c648911905b61d14637873b0d92027c6a640cd8406033456e91190e8e1fcc57381eb029a1a3a066c0cd039b306416d85630f4e4dd2066c20305b201ce88c87450d921cec637828100e61924a9780cd191e31b430d8800819b446486d875d0e8e1fcc89b85670199047657a8c61023a308a0a6c5630f4d04767f38070813301c40518099199e0dd4611811d14ee14f4657411d85e607044608ca100b6080c18387470a6e1fcc066c7a70d1d0266066809906ee0dd40a681cd118204720e6c03d0406224c4e2414d868e1a3c08887e91182436c01e82032232224c5de411d823a082c449852c823b2b4451384d102162c2a04cc377164a0b640e8804d013235346388375189d03360668b251a8e0b643d5824d1c761c94a71822506ee30045e694d31a9a18d468a88dc819b03344b58740819b2c7c105889306ee2ff2038c0a300e102960038809002101c6a118071174a02945ae87a70d1e1fcc3b19417014a2e940668a3d0f4e1a3c5ae830b100503365ae82dd0a721e9c34787f30ec6231c04a40a5974a508c0528a3d0a7a2e1a052c8c1173e0ddc06240a383b2029405181ed16b9028e05182dd071a2e1c06685eb03d214ec5bd8bc31491033633f81e6814b076433f80a5071a0534066811d1a1a17b48d140cd829a0b74066838d0cfe19b429a80a31a7e4edc69584dd13e633cc79282e50436073458f414d85ba16541078069290e1684003853b0a7a4ec49f483c92866141c6768aa11a9200940e78df8819b0534a5e81731422284c16e80cc814b076405281ed829a067a052c1d913a6001ca198507014a05046468c771916042450641d983da0e340f9833703b107ce0f68b6f195e27840848b6f070244748a58c2283db070463080c719960ddc63081c117aa2dbc4a292cb15e907665ea81c1069a076466541eb85b20b7457341e99432521c5ae41e7a76e001a0f2c3652375077e912811683b71a1433f804d0d0e0ce40eccb9b0195074660089451649071e10180ea838b0eac02d41979f5e10547d5411d800e1a0c9db85ed01cb2e1c034cd0d01ca30ec179820f2232001c3a287470f661fcc2cd864b0d1e344c08e806881cb343407295791a250396686820f00d203945f282f1000e0476a198f1f1a1d0396107836f18ee001ca198d0f13f2499c77281471ece1ed2034ccaf00ba27e2033ca091a7501964a2804c80c70564a40406186262e0c5238ba516aa38b4564403f8d5611bc3819568805300a44808068805307441c0802900ca079c34740298ea2071403081d901ca00a448981df11960bf401f80d3125500fe01481d901ca1fcc3b1889100ca23a401f402983b203943f9876321b60714032806300ce14bc01481c7040604740ac8947032e076c29e830d04ba034442e810106fa021c9779269211238aa08ec52f0ea2071448a888d114614f4464811d10a1071e0ac803f838a01a441781da805314bc0728751038a018433785830052144c8fa803e8053) (ReplayFast.packedGroup 6 0x2b92006c007011a31740488c7b178e2d6c17880a515ca434c3d5800d18fe09343168c6a814b024463d880918fe2d6ca698bc68123179c34091a2811b0244640808d0bda5072048c08d002203a41018bc711262d6a046c08d190231ec5e386770d1e1f9c003800316b60c64178957d0d862b942bb80a518f9023604680e318f9023663d806b978e4f445ad405d80ba273a021cf4d18f616e464085f527fa1fa486d8307040626147ba857518fe18ac021874280c32d6c93c8c1680bb017462e402fa51253aa002c3810009007e0468005800a007c03387e921b6024401780ad09fa08a488c820300b6096c105875a805f018400291d100c218842c0801f00ce1fa486d806b2232080c2da89db01220014289800707c6193c408866f0d1200bc7d6898c805f1a2433582690402241c01780fd105230dc39192ec80d701840488513000e01ac0018a5280d701ac105801e80d7007c04880610a26019c03580c315b501ae03387e921b601aa061cef31182305a030c0c3003e019c3f490db00b6080c88c8061185d030e00f80670fd2436c02d8203223200142c0866f0d1214ec2988307183e233461d82ef093a19ac25984b5184e475c56d4091803e019c3f490db0122016c1019119062214ec7f54091803e024431080c3019e18842c082030b6a276c1f1866f00ce1fcc3b180c901be082c51290a7223a29a206fc5330d12019c3f4875121b6446c0bc810524b20934100890713f1033e101866f041621cc8538fd4818714f429780070186000c42f40c380ce1fa400f853d000e033c179852f0ea2030c0018de90eae30dc1b6808112724c4a061c6210b02024410185b507c619bc00f89db00ce1fa43a880f901be030a07cc6210b02024410185b513b6007c17983e3000a19bc03387e90ea24b2c06f8eb12aa229da06fc689120e080412691d4819f14bc29e815914bd03260ac95b08123056400f80670fd2436c88c95b0800b00140488581038a17a49dd801f0d12032417d927506de439c7ef84b7019e037c857816314cd037e3378aff077e502a067c01f000a16040e293bb0bd20244064836f06ca299a064c0670fd2436c1019119019e3c0406440cfa232305c29d8c148193019c3f490db040644647ef8307224e05ac32693e1040644640b5830d05ee001c52e836903ae351487b8cd4800b001434592cb06810246002838d1025007e00383770006019c3f98763003e292474c911d156d019e067869301221a3c33a868b0192139c9dd80668193033c34980ad019237a4001868f012219d43388d030c6a19bc4ae80fb06562a22067c68f0d2619cc50540c98d1e1a4c3398675019234d42768d04819302443498a170d2602b431a85890d1e19c43458fd326421fe407493bb0bd207c408e40918b2a1a4c056868f0ce619d434595791732024434786750d2602b41bb88990d1600dca3c88a70712000c1a380990a6628ea048c3770bfe00da035d11900c30c34084816a80a34c3c080852f177500a6101858702be18a439c810e803f001c0018cc70d263bcc5ad80098a5e2d72002c5e927761604337868901be007c0999503005200241a68fa9255a283cabb83d90d5638d400288d911ce23c407e80f3020e12d4a228eab0122115403094f9132900262c085e9003e540c0149029026603240044029803e17a40288f74803f00a400485e90b0219bc34485b9061e0ff42ec80012192007c30d95ab1eea044c61388f1227e40cc0968aff1fda033c28d852105663d0c81d90a11e81007e2f480090bb2160403584212a72007a035c5e901be00249dd93e7205a40cc34485810cde176486486a301f223f40358a75123d03e62f480090bb2007e9f7837705c9002606f85e90b021a242ee8eed003e08dc07c83fd0b0217a42ee93bb0cde186cad5895d02260024482908081f317a481983fd0b0217749dd93e70256108407c412b8bd240b49dd85812a72407c71a845b1e5a0d3467e40f98b0217a42ee866f0d4610c41f089650012236407c80f30c66018a06fc13d029a16040e285e90266540c8148051019310ac2f485ad2066032481684951841032623f840b0b72551c1da87710eea1df436e90a3065617a42c0866f0d1249d406f88d9127e01ac28a8e45086e48f403a80c881bf0c3c06f80f901fa03cc7838f411d56069409f812a80a317a42c09503046e04cc9dd840b0cde1a2430d95ab21aa18dc08980510392002446c890701f203f4079844f03563c1c7a08eab15fe450409f826d14e239120a6c5e9027a18a42c0866f0d121764000814d015a186cad581c92afd053634987ef0d9243aa09ec5810bd24eec20585950d1240f42ee8eed003e0ffc1fe90330906047481b84212a72435480f8e3508a200e479695db2059047633784d5015a10c430d95ab12ba0f840e489072101043e08e90f081cb154c458408b8d360fca034c3c5291609aa01dc0690076004c02e8a108077039409e80e101ca04f4009840b158600ec04489d31056281450983f101160b9455a886b1d320e044bb8f33021e053434d8117056e3aea0a6c9771ee23d140b881171d71043e0098089021e2812045c01305ba2814045810f89b227e2045c979201100ee009805d0cfe039409e866d070e05941c0801308162b0c04589f913a62814509816b05ba0fc47f3853b1fe6264c4f6912b22fe))) (q (q (ReplayFast.packedGroup 6 0x1ac00180d11926013402884db0cae1a1c003806500d619c4342800301a2022c9c187f30ec61f9c3a487e90ea244bc05984eb18ca22248638b2e81670144026800700d61a1c00180d11949022e03080030a5e322a035c04d00a2001c001808b0166013403286870ce2195c061806b02da05d43668203259a2f02061c0b3009a014400380030d0e030c679853b0a5e084c58140b3809a001c00186870166016c10180c3a25e275a059c04d000e0144001808b89e2022a026c67f000e000c494804d00ca001c32f875701660f741d58df922d245042b886af24fd02ce003804d00ca19fc34386850cae018c08f818717da0cf40c48632809b19fc00380031252031433f8685009a030c0e0908300ca014430e8a2f0a1e02ca061c051000e000c06140c58cfe001c001928d0d0a01343438bf9106a34ea061c40b011502ce26c905680cb1a1c0088064811714bc009401180c20042032c0070cfe1a14026868700ca02cc061808b16922b245f8804716cd022e003867f00064a34342804d00a21a1c045857d0ce20bc43ee87b9299d030e343867f0f262cd45f881da816719fc00380031251019600380030cfe0144032809f8a5e2e92032c007000619fc028868700ca022e2978c0080cb19fc342806480a319fc3438685016601440268b9117de251458a4051800e022c00186870cae0184008861b013e014498a8a8480a3022c04f805b04061a1c03080110166001c02180030ce21a3c3f487ef0e6e436c3648050813f02cc030800701161a1c021801100061a1433886570d1e1fa43f7873721b61b2406184eb038e014604f911900a1030e003808b00c219fc33880b30d0e010c00880030176080c051868f0fe61d8c7589137037e2fd205dc68f0fd21fbc39b86c9013e224c77a409f813e2af2059c0070116000c34386850cfe3a6405980610022010c0758339150a1d5c14d82910bea2fca059c00701163a64001867f1401022e00380030cfe1a1c342808b009a4a345c88bef106a3482045c0070006022c66f868700c219c405986910fd2022c008800700061a1432b8175017605b40e080c31c76508a061c14f162102ce34380610022195c059817502da02ec3ad957d09c902ee04580070d0e018400881750cae05b400186710816004c34787e921b614c4a11946913ad02ce0458007000633ca045c68701a22824343806101a200445c58be9008619c4348912f1d021fa43f987510ec6022c61f806b17bd022e2698889152613e4587406b8cbe1ac43ff40459fb608f2005c375001500ce04587128017067c05d803306ee2f3c1cf800b047e26ec06589ff0a7627c2005c39f1dbe0ddc949839b179e00cc0d7800b047e201c02288ef28fa01ac2f680ef22b60774000866d0d5a189c0598247036d02ce5e7867f0cda32c40c6922b27a6149c847890319ed01ae0198377073e3b7c5e7823f25260e6c9628139237501169ff8bcf0066002c0558640806700cc9ff839f1dbe22941a685c916b20702019c0bb033d002e022868506f2162405983770c6a0dd41cf8033015601ac33688a5001624449f2400b9e9e483c00540338d0a18d41ba8e6b016616241bc803311dd01ae0228635073e39ac07a806100d6074c545406b8c6a0dd473580b300c223bc7bf851113c64c84817404580d6011406180c500c237044f3821b01ed0316022806b0be1030e45d804586ea0ddc061819f00d64d241d08045074a1a6c7c1863b035e18e4427821b0c1e3f7430f81ad2b2a0c140cc8f96808b06bc06188071f72074c31d83a1269218e4427806b1dbe17cca55915b08164b14000821b1fba0d9c30f8a51274e3d2c35a82471fee3fec7198ff51e6e3fcc77884cf0089030e0cf93ff017715ac003406b8c3619bc8dc406180c24b2c1bb806102b201ac4608110814b19dc33980d5292501ae003815906ea01ac05580bb09722a12035c37506ee201c030800700b601ac337815911da2c6c542836913bd020e7ef8b1b02924b5a035c0a500d6020a052c0070d661802041c159150901ae03088c102b21a1c0884061800e01840ac884700d60dec300855306ea2562035c061108e05640e1837b06f20dd44b7860100fe3a32030c15906ee03144f9405d85c223ba006c00d00ba3204035806118fa020c00f8c7a81072d6c02e9579190101760308c7d01c60172035c08300d631ec572806118fa0b6410688850bd60172041c06b18f62b94640957d16b501ae0308c7d001a01ac0028c8080d72b940308c7d001a0b649a28b5b18fe31c4035406181062d6c3158c7f00c231ec2dc800d0702305c0528c8100ce1fa486d81c72231020e0528c810ce6029464080830ca215f463f800d00ce1fa486d8b5b00c231ec2dc93ed01d502960308c7b011b001c0a0805c8107020c329800d00ce1fa486d8b5b04864464035c381182d0186006838100c100360468c7b001a01ac63e408d811a31740528c6b093a003463e8bc7173608bc0218c81001a31f40468c5d18ea2b0c3dd40a5801a31f40528ae5178e25145ad40a58a2629a43108043190219b40068c7d011a31745e380071736000c356822f18ee0d8c5178c75182e3ccc1f881531e61010e5e38b5b05e202340068c7d0d16010a006c00d19022f1c33b808d0d1e1f9c3a487e90ea2436c0088b5b05e2523c1128619049a475460b85ff28be) (ReplayFast.packedGroup 6 0xf2014c66d00ae19b402d80290085016e002806280af0e741a040299b0e1aa43538029028e06cc0d480ed03bd010e6c386a90d4e00a40a387fb035100f60eb84fb2b4100863368021057a0bac45d8dc0804319b433780a70156036c06c805b05c2015c01080630e5a360402181470ff635aa010c66f0d4e00f423c8d9300ee1aa43538d89028e050c01091431af9016e33683411b81015e33792bb05be086a021c66f028e050c6b480d71ae900a66bc81431b0d007e021801f196a010c0308006803f015c014801f02ba070202bc0070086015c02d8cb500c3000c2978cca80b7007c1a681c080af007c19a800702ae016c02180571216319c0e080030702332c61488af14fa3a6457d82e511fe335c29888a7194e01fc0ea80dc80af070400f800700a3179c0018126808f06bc2fd40438052007c02181c1259646ec1b495c9008e25141bb80568087010c0ac81c11d321c3a021c04302b20142021c04300b705646124047946a12c4299800300e1010e02381c10086016c1c08c1280b700a447f94e118d21d142c1873b0d9250d473992be80870e04021820b03824afc46a86291fce2b145268c2a8087082c3e887d921b61d8c021913680a3014400940478052007c3368047159a2ce45e281c104161ab402b8365177223fca708bd90e8a1cec05a40579496000c54040478052007c336867f03821ab40be8057128a21b457080471cda2bf4141834504c2288202bc01f0cda00a435681c10cfe222c5ab80471cda0c4c5a58365068a28d41308533002501462978af080870c340a3815680530704310804300a2007c35581c10c424b2430d80290d160d1402b8003019a220457c405797ae04a447f8ad480a3070431086ab25922bbc76d853700062bda014c0510052187c3128ca90a7632da014c05106ee00a40e0861b17b22bf44a282f128aa335c39f874902ae007c11a807b024a19f4a1e815a80530144014831280a301441a185f906ee007c0e092cb0c4201e402b8b39000e000c063801306022dd202bc01f0382015c47f8acd00b6031c57d405b8afa1ec41808af70006004a02bc1c1003e18a4315851d15f623fc5ba405186ee1aac0e092c90c4201441ba8bb916962b5c60e8a5900ea0462028c6210d564b242fc805102522b52028c6210006004c1ba85311839010e5b4853b16d500a630d81c0803f001465c80070a5e000c66740118d362d3c9c2400d822e3e6c0aa8e7c800b001c002801f06d6210c0088043015a00a403080510aa615c40df852f260e0032028c005003e0dac421800300220e2404d4011803e0014008816d00c2202474c868b067e252a014c003002600a400f800506d6210c02180ad08163a64001838100a20dac55983e52482021c02b4051803e00141b5884300060e2404c8c370816007c0028e990d1617bc2878b0480870e041c480030132229a014c0030026102c030801f000a3a643458011101205b42f795d4800b000c030800500520d1c34780510086000c035405180062f247798ad08087000c03083470d1e1fcc3b18103223a2b9a014c0290a5e0014030804313aa1a3a014c0050cea19dc2978be2800b0e04028802900ca019c3f490db0006018402d911b05e6027c051801316462c2c27884bd0b3e001459040a380c2019c02880650052016c04f82f30a5e2c4c05180051621028e03387e90f821a6428b92f0813f1fa486d94e080b7000c5298ef3001a14bc60c402980ca014403387e921b6007c001868b0116016c10180292232294a045d5ab114e02a403f84bb237a143a039c88f0ae2125490b847480cb019c001806100ca14bc035c80316b901964be800c80a301840dd401f80ca018400f805100d61d5c1c0836c80d7000c4f9801f00ca019c3f48003149238ec758406582ea000c4f9805100221d5c030801f06da01cc032806a80e70d3c316406b803e000c03083470d1e1fa486d806b01163bcc039408b9792249c5ae406b8006007c03080431de62c2a032c01101d602940088061003e000c101852f0176010a028c0031509007e001801f15090136706846103c225c200fc01f25aa013445380610006019c3f987630d1601440df8065072210fa032d30709510146254838f059a262a00fc0ad00c2000c026868b00a2007c5428e6500060a6c051405180062a14032804d0c4a520c028802480cb0134312948300a20e24030868b001201ac04580ab00c9022e31280030c8202fc87a86b680d71a2c03080a900cb143c55140519bd218940018c3701021f8a026c04d02ea000c4f9404d80063bd40308011101203ac101800311262922004c00700060134a11804d00a2001c00480030cfe027a004c007009a01440018687001203442978b9e801319c433f868500c2001c0288065009a000c5f680091d322922004c009040614bc05e8ac0809b0194028800700061a1c342867f0ce2197c32b804d00d6457c04580b309d6030c062820317d9031634687e921b614bc08040c389aa19ec2b983dd075645a46fc40b381160194035861d009a014434280b309aa19ec1ee83b28167001c001804d00c202cc758869f095102ce003808b00ca01ac96a804d00a2000c34286711d32034c07582030a5e0482045c657000e01ac026805100061a1c0458f2502ea3292045c00700d60134001868701a2340c0268687000e)) (q (ReplayFast.packedGroup 6 0xcc1f29497216249040988e99238604d4007954f1bb23dd415f862b2241003e00f869b169a091400740538052005406d8572802b00a415e8015033e0baa00ac029002a02c42a98052802b141c00f82bd00ba0054013840100d20f9c019406980ea0baa02ec2bd017e01748984053979e4ffc02980bf044e22fa029d3ff23f62bca023c289050a00f2014c0030cfe00a414f805300aa4e6c2b693ff179e007c03d881b093201a42b887f706ea011c1f2803280f700a414f80531162235c45f40558aaa0392029c0532116067c05580a9058600a414f80030cfe12ec19b80b300aa188c30f807b2866007c1d1806b05f601a203dd3590cfe17cc623809a80ab014c16180a9097600a4059908b033e0cdc02a829f0cfe01ec95b80810852026c744832127a606040b34081803e1d341d1405580a600a414a8625016611e2029c02900060204283801f00520a7c0018013016a15ac0ea93ff00a6025402a8edf169e24243f685192056105481040558d36015205ac02901b9025630681ca80ab01547c1408193161fdc21e407d8a6225c203dd433003e37a49ac80030cfe0e8c2e4812f0b8a173c0a88c470075017e04a850702c2214a014c0b5058619fc03e807b00521894040807502f6017c2b88553017e030c1c391a281871a6c5768abb258901ee16180b500fa141c0bd80c30ae2154c03d804907ca525c31181312a0e53ac04bc69b258901ee00f867f006601ec1c38383013101ee00f8033158619fc0358097017647fc03d40bb8d36173c96240978cfe025c2e495d71f05025e05d80970c81030e00591c080fb141c74c807d17860f9405ec507003e19fc0bd80bb1bd230dc05f837907060cdc04c83f28177007c2f98a6b0e2502d62b685530aaa02d44278572816b067c8458387066d02ce2b6800326b202cc00f81730bda15740128c35016a45f48a640b5853e4adc00f84230d16045c5b9883300b22b8c0c1897502163e02059c0850702021420583890ada154c14f88b1015246fc84580b31e8e1ad419193e48167102c2b68553053e46fc95b81b0815b064c55986bc814b4ffc2a981bd0c3643c44588b51069e46ea018c0030061011600180128003000402240838002020a051c0011db101ce000807280d30004034409f800204b204ec0011635026e0008ad281330004488408b80020592044c001127d021e000915e80f700046fe401d8002007203cc001115101d6000918e80e30004275406b8002377a033c00125850196000957a80c7000490c4061800203ca02fc0012311015e00083c280970004951404380020a7201ec0010d5900ee000866a804b50cc0124039800241e40eb803e806314bc009402180023c92009c007007600144948007000200e462780311e4a2c949468d311a262e94009803d1802010c6a3808b0041010e1e68940807b000401c8c4f00623c945928ba50cfa00f464883691182457c6a38d0b1a9900f616d8e631cd24a441c78d4d049a351c3b084ef21e100e60008031115251646a34031811234ca014c0010b31008647f8d4c803312648e24001806200a401e805700721a9c01086a90cde086c6648019054a183c7ee866d2b46091c6d08da3000217dc02180d7068235b40a3839f1b05010e2058da30b72010c6cd958f0da21dbc04e8d9d0b92190c6d240438cde280cac995951b3a367c043916102361de40258d6c807300c435380210d5219bc01e80570436332400c82a50c1e3f7401485b90cda36c46d38d971b52568c6da85f7081600e46d5919b084e564caca8db31b5e021c021916102361de46b7804b8db24cea01cc5b9004219b401c804b1b5a02743bb86c1067a0c3c7a1404b881619bc7ee85b9004219b42e484251b6e36cc241804300be1b4438d8b451e860674187813b067235dc1cf81a11b09010e010866f0296035c6b74031804219bc3368043043607c48a0826d247200c4027804b00c236c46b18dab1ade48a4232841b1b6a2ddc00f91391b5a052c2128db280c3010c0f892390096013c018866f043609b48a08029007a19b41238da11ac2366c6b68da32452119420d85f716ee44e46ce814b0c8617242128dd0808700f402b4029807a0084337866d0be200a201ec0210cde19b403085f1256e36d402180210cde1aa435381ef00790186033806100c619bc10d80650b96010a032c66f04360192033c0630b9e17646e786431ba5018603180611b92372c2e586431b99018603180670b9656a400f842b00c2010a033c26d00c616e4337806700d601c46e3809d0ee21b7491482491ace068c6ca40718c86018a035c66d1b7a0c8c19e406780c2019603282491b21019632182491b29018e01086a90d4e36d46d885cf1b5a018c03282a100aa36a2032c0211b6a173c6d68db100c63634337866d000a1cb2031c0210cde19b403091750346086c6d580311ac609b40d34061809e45d202bc02100c2015c6c64061804209241228d9680af091c6c540438492364a01eccc9043500a66da82471b45008e307840080430084acc802900460e8406d9150804700a4010803d02de036c33691310682078c8b98dc300463594ace8d8f048a449400040238cda0d04205866f004636fc0218063012a1f7cabe8a08804715742058425084e15ac2468dbd004636e2021c6a90d4e05140a58d79228a06a201ec66d0752) (q (ReplayFast.packedGroup 6 0x2e002821128b2002a009c003007a4c0403f86268023001c002800328dd003e31083db021900361b4808680170564009852f1a41000600c8507003e0004019800d0032002c283801523b600b400d83c1001e3b7c33f821900ca3e0a007c0190016141c8ed801b005a478c00680150d36179c2e7821d25890036000800b0032141c00f8033001a009c8ed400d857a002c2aa8553017e036400080190ad6141c00f80150066478c8ed802d0056006c9e980230326003400b821901cd003600c800b0a0e000400f803323b64f4c8f18011002a1a6c2f3929d0436066c0064001802a004400092b30152003a000c001002200642838a572162002c2b580230325003e00c80110a0e0f94a4b8001162e002c52b856b0aa6155400a80030cfe02fc00782e501ba0124031802504320072012c00300a50076a75812329661aac04b8e1a801f006400885070002295c33f949506ee0dd402480a2800300640058507002242c48a683e50f8e15ac00a8003000202a400e802521ce003a012d2e71c79007605492e707ca47b406e82e5001f19fc063808b001e009476f40018032141c0088b170016154c2aa80bf0032002c2b580110a0e005485880030f8e45342a980af00520de435583e50cfe0db41bf8a45000200745e9800e8053004400c800b0a0e42c48a683e50ad6000c01e85a70039004600c800b0ad6154c283801523a2004405482bd005200e43e38879007611d431089f5003e0e1c19b802e807700e40148011002a012c1c1837906d900e601480110032141c005856b0aa6000c054801f07063ccc01c8117003e065400d8401006500a600880a90032141c8e880290076188405e403b80520064283801f08e200e684c8032805319fc00c800b002202a428391d10ad6154c01c803f007a079401480490322062c01d83eb15da019a01dc0110152006428391d10016154c00a87c7057a000c576867f22b62914000803b066e020c962403b81fe0e4a014c019001615ac01f81e500720044054850723a2000c33f847506360ee431d88a70082029405640118032141c8e8800b0ad6154c2aa80030cfe02fc008807f005200fc0f2847506360ee40208193015a49ec75b8583007501066fa92410b060182014c07f08e6384c87093d30c3a1c8a008c0190a0e474400585550aa602fc008802900321a6c00585530a0e007c00a821b005e478c922909908e6036405d402f8436045c5a6819b270900a60088019022e002c283801f002a086c00b87c72a9e066c0cb40178436045c00b819b1f5e106c7d2401d822e37ea008c6210022007476f83e3002a000c33f809f0116009404e8218804b3e0c1ce82e4803b006400587c70a0e000c33f85e70b56168c00e808b001d004631080190016141c00f939723c600ca005c019004a456c9ff867f0a0e007c00a8029001642346f183e50ae2485401791a3066e4a945a78011169a01dc0cd81b700f22baa017c0290032141c00583e50ae2474407a839f103d002e0178b310eae002c2b8402f800619fc012802f000200a400a91a3066e0b94050402f8032141c0638090805300649ff8507003e00a434d8b4f07e500a600c802527fe19fc283801f23460dd40198499013100969ff80190a0e007c0148033004a0c8c00c869b00822f3c00a81f50ae242247c1402580822f3c9ff80030cfe3b7c01280430b4600ba021c0410cce00642838f49156600ba020c0190a0e19fc9ff8377179e0054001802f00823b7c07882e5004a4b12020c69b063a00ec044814921623c0c559402f8032141c00f93ff006600a633f8b4f28b63b7c18e8056803302140149359003201041db842302fd00962e5808a803315cc00a908b26b200a4023819f05ca445c1918019106617b4205802f27fe154c1c383890006004c345855d109e013425d8025186a010a026c06f104e02dc43a4047a1160c8c00c81b1003d00be35a856c8053422c0cf83370cfe00a4023802f14d5011e014819f21160cdc0b9831d0331010e2978058805f37a418e806a8047000c0da81372a3205a200cd359002a086c2d58043005100560178023002a4d64021860f031e00649ff4043811e0504561402f804600a400a804f00464d642d5821f000619fc04e4029874610a400f40238a0e00a45618de9237e061400a850700522b0c6f4802280530054001867f013a141c00f8013005215ac021804d0d562cc41b1836b05223d5c79981170066011c2d580512a9e00bc297808d05ba38a441d8f3902ee1b1a026c0150086000c33f809d0a0e007c964804c80530054014836b008653f2014c01500860054001867f013a141c00f80290066011c063805381c20242014c015000619fc04e8507003e00a4026c033008f0f940278ab30c4a2a6a014c117002a000c33f809d0a0e007c26a826d29d600cc2d585a51dbe338caa78dd9003a335408a90ed16a648ec725401d8cfe456c1c4801c802b09b4001867f00520af400a80a70156036c06c80530a0e013401086251ea611e4023803d2626561c045805d0576160c00e800e80bb045c283801f0be62accaa7813519aa017a026c0530a0e00a400a80d901b602ac053805d158646fc84c840123d604c401593d32092141c00f800302d201a434d804c80d3000c009801702aa30e4707807c80bb014c283801f0052005406c82e1014e) (ReplayFast.packedGroup 3 0x18001000d000e003800300620072001c00700360114001852f0042007c0058005118200340eb83690c020dec0094005808a14bc00d8003004200dc00d80210016007c0048621001e1adc0028072801f006c010800b003e016c007850f097602a42aa8017002a007c02a80c1002201b41c38018801f15542a98621004201141ee8ba321c2003c02a80bf012618ec87840138026008a005c0710015006e003801b0089003e873800e803714c4297801a8047154c4774005817200d2001c0070006001454a401f800a24da00ec0051a11006e0028ce4803300145f74017800a2c5200ac0051889)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33057 : (runProg 6 (evenMask 217) (s33057,get4 s33057 0) p33057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h95 h104 h106 h107 h120 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3955,(R Z7707 u104 104),(R u1 Z4 1)⟩,⟨Z859,(R (R Z4864 u76 76) u106 106),Z859,Z859⟩,⟨(R Z1813 u107 107),Z5486,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6911,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R Z4255 u90 90),Z289,Z289⟩,⟨(R (R Z1102 u30 30) u54 54),Z5000,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R Z5615 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7090 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4482,Z440,Z440⟩,⟨(R u121 Z1279 121),(R Z5258 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,(R (R Z5754 u106 106) u107 107),Z2264,Z2264⟩,⟨Z3430,(R (R Z7252 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u46 Z670 46),(R Z4749 u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5369 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u121 Z2535 121),Z6294,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7498,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4011 u76 76) u106 106),(R Z7748 u28 28),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z4925,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,(R Z5523 u107 107),Z1846,Z1846⟩,⟨(R u126 Z2815 126),Z6955,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4298 u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1124,Z5031,Z1124,Z1124⟩,⟨(R u56 Z2047 56),Z5655,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3120 u128 128),(R Z7130 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z499,(R (R Z4554 u106 106) u107 107),Z499,Z499⟩,⟨Z1370,Z5287,Z1370,Z1370⟩,⟨Z2339,(R Z5777 u106 106),Z2339,Z2339⟩,⟨Z3503,(R (R Z7285 u52 52) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4785 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1640 95),(R Z5392 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6430 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3750,(R Z7527 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4059 u90 90),(R Z7798 u104 104),(R u1 Z43 1)⟩,⟨Z969,(R Z4946 u90 90),Z969,Z969⟩,⟨Z1899,(R Z5546 u106 106),Z1899,Z1899⟩,⟨(R Z2874 u120 120),(R Z6995 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z334,Z4356,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5200 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2149 46),(R Z5675 u107 107),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3326,(R (R Z7165 u52 52) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z550,(R Z4602 u107 107),Z550,Z550⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5319 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z5818,Z2401,Z2401⟩,⟨Z3564,(R (R Z7360 u28 28) u52 52),Z3564,Z3564⟩⟩,⟨⟨Z770,(R Z4805 u76 76),Z770,Z770⟩,⟨(R u65 Z1700 65),Z5425,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),(R (R Z6562 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,⟨Z1067,Z4972,Z1067,Z1067⟩,⟨Z1931,Z5590,Z1931,Z1931⟩,⟨(R u121 Z2956 121),Z7052,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z5235,Z1222,Z1222⟩,⟨Z2248,(R Z5712 u106 106),Z2248,Z2248⟩,⟨Z3376,Z7216,Z3376,Z3376⟩⟩,⟨⟨Z632,Z4703,Z632,Z632⟩,⟨(R u126 Z1530 126),(R Z5346 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2463,Z6050,Z2463,Z2463⟩,⟨Z3617,(R Z7442 u52 52),Z3617,Z3617⟩⟩,⟨⟨Z808,(R Z4841 u76 76),Z808,Z808⟩,⟨Z1754,Z5460,Z1754,Z1754⟩,⟨Z2663,Z6890,Z2663,Z2663⟩,⟨Z3840,(R Z7628 u52 52),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3982 u76 76),(R Z7716 u52 52),(R u1 Z13 1)⟩,⟨Z873,(R (R Z4870 u76 76) u107 107),Z873,Z873⟩,⟨(R Z1817 u107 107),Z5492,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2757,Z6919,Z2757,Z2757⟩⟩,⟨⟨Z294,(R Z4266 u90 90),Z294,Z294⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨(R u7 Z1993 7),Z5625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z7100,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z456,Z4494,Z456,Z456⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5268 u106 106) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z5759 u106 106) u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3443,(R Z7256 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4771 u76 76),Z683,Z683⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5375 u90 90) u106 106),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u121 Z2544 121),(R Z6342 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3692,(R Z7510 u52 52),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4018 u76 76),(R (R Z7752 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R u20 Z921 20),Z4930,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5527,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2825,(R Z6969 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R Z4307 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,Z5038,Z1128,Z1128⟩,⟨(R u57 Z2089 57),Z5659,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7134 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z509,(R Z4566 u106 106),Z509,Z509⟩,⟨Z1376,Z5293,Z1376,Z1376⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5789 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3512,(R Z7297 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1649,(R Z5398 u90 90),Z1649,Z1649⟩,⟨Z2599,(R Z6494 u28 28),Z2599,Z2599⟩,⟨Z3757,Z7548,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4067,(R Z7808 u104 104),(R u65 Z68 65)⟩,⟨(R u20 (R u4 Z982 4) 20),Z4953,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1905,(R Z5552 u107 107),Z1905,Z1905⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7017 u104 104),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4379,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5206 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z5681,Z2194,Z2194⟩,⟨Z3335,Z7189,Z3335,Z3335⟩⟩,⟨⟨Z559,Z4628,Z559,Z559⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5325 u90 90),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2423,Z5828,Z2423,Z2423⟩,⟨Z3572,Z7400,Z3572,Z3572⟩⟩,⟨⟨Z782,(R (R Z4816 u76 76) u106 106),Z782,Z782⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨Z2645,(R Z6634 u104 104),Z2645,Z2645⟩,⟨Z3818,(R Z7593 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4199,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R Z4981 u106 106),Z1074,Z1074⟩,⟨Z1956,Z5594,Z1956,Z1956⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4446,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),Z5240,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2252,Z5725,Z2252,Z2252⟩,⟨Z3385,(R Z7225 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z647,(R (R Z4735 u76 76) u90 90),Z647,Z647⟩,⟨(R u126 Z1542 126),(R Z5352 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2472,Z6102,Z2472,Z2472⟩,⟨Z3633,(R (R Z7451 u28 28) u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R Z4847 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z5467 u106 106),Z1761,Z1761⟩,⟨Z2695,Z6895,Z2695,Z2695⟩,⟨Z3859,Z7640,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z3990 u76 76),(R (R Z7725 u52 52) u104 104),(R (R u1 Z18 1) u3 3)⟩,⟨Z881,(R Z4877 u76 76),Z881,Z881⟩,⟨(R u4 Z1822 4),Z5504,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2766 u125 125),Z6925,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z298,(R (R Z4275 u90 90) u106 106),Z298,Z298⟩,⟨Z1113,(R Z5014 u106 106),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z5630,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7107,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z464,(R Z4514 u106 106),Z464,Z464⟩,⟨Z1355,(R Z5272 u106 106),Z1355,Z1355⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5764 u106 106),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3469,(R Z7270 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z695,(R (R Z4775 u76 76) u107 107),Z695,Z695⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5380 u90 90) u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6382 u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3712,Z7516,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R Z4027 u76 76),(R (R Z7760 u28 28) u104 104),Z35⟩,⟨(R Z943 u3 3),(R Z4938 u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1870 u68 68) u104 104),Z5534,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2838,(R Z6980 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R Z4330 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2105,(R Z5665 u106 106),Z2105,Z2105⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7146,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4575 u106 106),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u95 Z1386 95),Z5301,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5794 u107 107),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3522,Z7325,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4793 u76 76) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z5406 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,(R Z6514 u104 104),Z2608,Z2608⟩,⟨Z3778,(R Z7566 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4079,(R Z7821 u52 52),(R Z87 u68 68)⟩,⟨Z1044,Z4958,Z1044,Z1044⟩,⟨Z1920,Z5566,Z1920,Z1920⟩,⟨(R u57 Z2946 57),Z7040,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4394,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),Z5214,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2212,Z5687,Z2212,Z2212⟩,⟨Z3351,Z7198,Z3351,Z3351⟩⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨(R u95 Z1476 95),(R Z5333 u90 90),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2431,Z5839,Z2431,Z2431⟩,⟨Z3591,(R Z7413 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z794,(R (R Z4829 u76 76) u107 107),Z794,Z794⟩,⟨Z1734,(R Z5444 u106 106),Z1734,Z1734⟩,⟨Z2651,Z6698,Z2651,Z2651⟩,⟨Z3827,Z7605,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4215 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R (R Z1971 u104 104) u110 110),Z5603,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3018,Z7074,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z4454,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5248 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z5730,Z2256,Z2256⟩,⟨Z3412,(R Z7238 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z653,(R Z4740 u76 76),Z653,Z653⟩,⟨(R u95 Z1581 95),(R Z5356 u90 90),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6130 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3644,Z7470,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z843 65),(R Z4854 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5473 u107 107),Z1773,Z1773⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6899 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3863,(R Z7689 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3999 u76 76),(R Z7741 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4887 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,Z5513,Z1829,Z1829⟩,⟨(R Z2771 u125 125),Z6938,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4280 u90 90) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1118,(R Z5019 u106 106),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5636,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,(R Z7123 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4535,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1365 u28 28),(R Z5278 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z5770 u106 106),Z2310,Z2310⟩,⟨Z3475,(R Z7278 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z703 u110 110),(R Z4779 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u95 Z1634 95),(R (R Z5385 u90 90) u107 107),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6410 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3718,(R Z7520 u52 52),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4042 u76 76),(R Z7765 u28 28),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u84 84),(R (R Z4942 u90 90) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,(R (R Z5542 u106 106) u107 107),Z1894,Z1894⟩,⟨(R u127 Z2865 127),Z6988,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4342,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5196 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,(R Z5670 u106 106),Z2140,Z2140⟩,⟨Z3317,Z7154,Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4590 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5315 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5800 u107 107),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3530,(R Z7351 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4800 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1692 65),Z5419,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6538 u28 28),Z2613,Z2613⟩,⟨Z3786,Z7582,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),(R Z4086 u107 107),(R Z7840 u52 52),(R u20 (R u4 Z155 4) 20)⟩,⟨Z1053,Z4967,Z1053,Z1053⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z7047,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4426,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5224,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2244,(R (R Z5708 u106 106) u107 107),Z2244,Z2244⟩,⟨Z3359,Z7204,Z3359,Z3359⟩⟩,⟨⟨Z625,Z4658,Z625,Z625⟩,⟨(R u95 Z1485 95),(R Z5341 u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u127 Z2443 127),Z5848,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3613,(R Z7421 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z804,(R Z4836 u76 76),Z804,Z804⟩,⟨Z1741,Z5450,Z1741,Z1741⟩,⟨Z2658,Z6886,Z2658,Z2658⟩,⟨Z3832,(R Z7616 u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z269,Z4226,Z269,Z269⟩,⟨(R (R Z1098 u30 30) u54 54),Z4995,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5610 u106 106),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z3032 57),Z7083,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4475 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5252,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,Z5736,Z2260,Z2260⟩,⟨Z3422,(R Z7246 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u46 Z659 46),(R Z4744 u76 76),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5363 u90 90) u106 106),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u57 Z2512 57),(R Z6194 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,(R Z7491 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4860 u76 76) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u3 3),(R Z5479 u107 107),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2719,Z6906,Z2719,Z2719⟩,⟨Z3875,(R Z7693 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u76 76),(R Z7713 u104 104),(R u1 Z5 1)⟩,⟨Z864,(R (R Z4866 u76 76) u106 106),Z864,Z864⟩,⟨Z1814,Z5488,Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6912 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4259 u90 90),Z291,Z291⟩,⟨Z1103,(R Z5002 u106 106),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R Z5617 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R Z7093 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,Z4484,Z446,Z446⟩,⟨(R u121 Z1280 121),Z5260,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,(R (R Z5755 u106 106) u107 107),Z2267,Z2267⟩,⟨Z3433,(R Z7253 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z679,(R (R Z4768 u76 76) u90 90),Z679,Z679⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5371 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u121 Z2538 121),Z6298,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,(R Z7499 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4012 u76 76) u106 106),(R (R Z7749 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4926,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1847,Z5524,Z1847,Z1847⟩,⟨(R u126 Z2816 126),(R Z6957 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4299 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z5034,Z1125,Z1125⟩,⟨Z2052,Z5656,Z2052,Z2052⟩,⟨Z3121,(R Z7131 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z500,(R (R Z4556 u106 106) u107 107),Z500,Z500⟩,⟨(R u95 Z1372 95),Z5288,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5779 u106 106),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3505,Z7289,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4786 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,(R Z5393 u90 90),Z1643,Z1643⟩,⟨Z2589,(R Z6442 u52 52),Z2589,Z2589⟩,⟨Z3753,(R (R Z7529 u28 28) u52 52),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4060 u90 90),Z7799,(R u1 Z44 1)⟩,⟨(R u20 Z971 20),(R Z4947 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1900,(R Z5547 u106 106),Z1900,Z1900⟩,⟨(R u56 Z2888 56),(R (R Z6996 u28 28) u104 104),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4370,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5201 u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2151,(R Z5676 u107 107),Z2151,Z2151⟩,⟨Z3327,Z7169,Z3327,Z3327⟩⟩,⟨⟨(R u4 Z551 4),(R Z4603 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,(R Z5320 u90 90),Z1447,Z1447⟩,⟨Z2402,Z5819,Z2402,Z2402⟩,⟨Z3566,(R Z7378 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z774,(R Z4806 u76 76),Z774,Z774⟩,⟨(R u65 Z1701 65),Z5427,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,(R Z6566 u28 28),Z2640,Z2640⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4099,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z4977,Z1070,Z1070⟩,⟨(R u46 Z1935 46),Z5591,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2957 121),Z7054,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4435 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z5236,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2249,(R Z5713 u106 106),Z2249,Z2249⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z635,Z4704,Z635,Z635⟩,⟨(R u126 Z1535 126),(R Z5347 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2465 46),Z6058,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3619,(R Z7446 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z809 u76 76),(R Z4842 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1757,(R (R Z5464 u106 106) u107 107),Z1757,Z1757⟩,⟨Z2664,(R Z6891 u28 28),Z2664,Z2664⟩,⟨Z3841,(R Z7632 u52 52),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3983 u76 76),Z7717,(R u1 Z14 1)⟩,⟨(R u20 Z875 20),(R (R Z4871 u76 76) u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,⟨Z2758,Z6921,Z2758,Z2758⟩⟩,⟨⟨Z295,(R Z4268 u90 90),Z295,Z295⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R Z7102 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5269 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5761 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3445,Z7265,Z3445,Z3445⟩⟩,⟨⟨Z686,(R Z4772 u76 76),Z686,Z686⟩,⟨(R u95 Z1600 95),(R (R Z5376 u90 90) u106 106),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u121 Z2547 121),Z6350,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4020 u76 76),(R (R Z7754 u28 28) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),Z4932,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5528,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u56 Z2826 56),(R Z6972 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4318,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z5661,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3208 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z514 u3 3),(R Z4567 u106 106),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u95 Z1378 95),Z5294,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2347 u125 125),(R Z5790 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,Z7299,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),(R Z5399 u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2602,Z6502,Z2602,Z2602⟩,⟨Z3763,(R Z7550 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R (R Z7810 u52 52) u104 104),(R u65 Z69 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z4954,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1911,Z5559,Z1911,Z1911⟩,⟨(R u57 Z2939 57),(R Z7020 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4383 u106 106),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5209,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2196,Z5682,Z2196,Z2196⟩,⟨Z3337,Z7191,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z561 4),Z4631,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5328 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2425 u63 63),Z5830,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3574,Z7404,Z3574,Z3574⟩⟩,⟨⟨Z783,(R (R Z4817 u76 76) u107 107),Z783,Z783⟩,⟨Z1724,Z5436,Z1724,Z1724⟩,⟨Z2646,(R Z6646 u52 52),Z2646,Z2646⟩,⟨Z3823,(R Z7594 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4206,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z4983,Z1075,Z1075⟩,⟨Z1957,(R Z5598 u106 106),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u125 125),Z7068,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z404 1),Z4447,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5241,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2253,Z5726,Z2253,Z2253⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨Z649,(R Z4737 u76 76),Z649,Z649⟩,⟨(R u126 Z1546 126),(R (R Z5353 u90 90) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2487,Z6114,Z2487,Z2487⟩,⟨Z3635,Z7461,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4849 u76 76) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),(R Z5468 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R Z6896 u104 104),Z2700,Z2700⟩,⟨Z3860,(R Z7641 u52 52),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3994 u76 76),Z7727,(R u65 Z19 65)⟩,⟨Z882,(R Z4878 u76 76),Z882,Z882⟩,⟨Z1823,Z5509,Z1823,Z1823⟩,⟨(R Z2767 u125 125),Z6932,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4276 u90 90) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z5015 u106 106),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7108 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4515 u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5273 u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5766 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3470,(R Z7273 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z700 u110 110),(R Z4776 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5382 u90 90) u107 107),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2556,(R Z6394 u52 52),Z2556,Z2556⟩,⟨Z3713,(R Z7517 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4030 u76 76),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z954,(R Z4939 u90 90),Z954,Z954⟩,⟨Z1871,Z5535,Z1871,Z1871⟩,⟨(R Z2851 u63 63),(R Z6982 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4332 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R Z5193 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5666 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R Z7147 u104 104),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4582 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,Z5305,Z1391,Z1391⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5796 u107 107),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3524,Z7332,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4794 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R Z5408 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2610,Z6518,Z2610,Z2610⟩,⟨Z3780,(R Z7568 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4082 u106 106),(R Z7823 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z4959,Z1046,Z1046⟩,⟨Z1921,Z5567,Z1921,Z1921⟩,⟨(R u57 Z2947 57),Z7041,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4399,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5215,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2213,Z5689,Z2213,Z2213⟩,⟨Z3352,(R Z7200 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z609,Z4651,Z609,Z609⟩,⟨Z1478,(R Z5336 u90 90),Z1478,Z1478⟩,⟨(R u127 Z2435 127),Z5841,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3593,Z7416,Z3593,Z3593⟩⟩,⟨⟨Z798,(R Z4830 u76 76),Z798,Z798⟩,⟨Z1735,(R Z5445 u107 107),Z1735,Z1735⟩,⟨Z2652,(R Z6710 u52 52),Z2652,Z2652⟩,⟨Z3828,(R Z7607 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z247,(R Z4216 u106 106),Z247,Z247⟩,⟨Z1082,(R Z4992 u106 106),Z1082,Z1082⟩,⟨(R (R Z1972 u104 104) u110 110),Z5604,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u57 Z3020 57),Z7078,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4462,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5249 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z5732,Z2257,Z2257⟩,⟨Z3413,Z7241,Z3413,Z3413⟩⟩,⟨⟨Z654,(R (R Z4741 u76 76) u106 106),Z654,Z654⟩,⟨(R u95 Z1582 95),(R Z5357 u90 90),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6162 u52 52),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3645,(R Z7472 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z845 65),(R Z4855 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,(R Z5474 u107 107),Z1779,Z1779⟩,⟨(R (R Z2715 u84 84) u120 120),Z6900,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3864,(R Z7690 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4002 u76 76),(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4896 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u4 Z1831 4),Z5514,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 Z2803 126),Z6939,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4283 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1119,(R Z5021 u107 107),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z5645,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3117,Z7124,Z3117,Z3117⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4539,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5283 u107 107),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2332,(R Z5772 u106 106),Z2332,Z2332⟩,⟨Z3498,Z7279,Z3498,Z3498⟩⟩,⟨⟨(R Z704 u110 110),(R Z4780 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u95 Z1635 95),(R (R Z5386 u90 90) u107 107),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6418,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3722,(R Z7523 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R (R Z7766 u28 28) u52 52),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z4943 u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1895,(R Z5543 u106 106),Z1895,Z1895⟩,⟨(R u127 Z2866 127),(R Z6990 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5197 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2141 46),(R Z5672 u107 107),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3319,(R Z7156 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R Z545 u107 107),(R Z4592 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5316 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5805 u107 107),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3531,(R Z7355 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R Z4802 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5421 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2625,(R Z6542 u28 28),Z2625,Z2625⟩,⟨Z3787,Z7584,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R Z4088 u107 107),(R (R Z7844 u52 52) u104 104),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1056,Z4968,Z1056,Z1056⟩,⟨Z1925,Z5587,Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z7048 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4427,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1197 56),(R Z5225 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2245,(R Z5709 u106 106),Z2245,Z2245⟩,⟨Z3372,(R Z7205 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z628,Z4666,Z628,Z628⟩,⟨(R u95 Z1487 95),(R (R Z5342 u90 90) u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2449 u107 107),Z5855,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3614,(R Z7434 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z805 u76 76),(R Z4838 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1744,(R Z5454 u106 106),Z1744,Z1744⟩,⟨Z2660,Z6887,Z2660,Z2660⟩,⟨Z3833,(R Z7623 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z270,Z4231,Z270,Z270⟩,⟨(R Z1099 u54 54),Z4996,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1977,(R Z5611 u106 106),Z1977,Z1977⟩,⟨(R u57 Z3033 57),Z7084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4476 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5253,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,Z5745,Z2261,Z2261⟩,⟨Z3424,(R Z7249 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z663,(R Z4745 u76 76),Z663,Z663⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5365 u90 90),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u57 Z2515 57),Z6206,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4861 u76 76) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u3 3),Z5481,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2735,(R Z6907 u28 28),Z2735,Z2735⟩,⟨Z3881,(R Z7694 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3975 u76 76),Z7714,(R u1 Z7 1)⟩,⟨(R u20 Z868 20),(R (R Z4868 u76 76) u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1815 u107 107),Z5489,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2748,(R Z6915 u52 52),Z2748,Z2748⟩⟩,⟨⟨Z292,(R Z4262 u90 90),Z292,Z292⟩,⟨Z1104,Z5004,Z1104,Z1104⟩,⟨(R u7 Z1990 7),(R Z5618 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7096,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z452,Z4486,Z452,Z452⟩,⟨(R Z1282 u90 90),Z5261,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2268,(R (R Z5756 u106 106) u107 107),Z2268,Z2268⟩,⟨Z3437,(R Z7254 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z680,(R Z4769 u76 76),Z680,Z680⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u121 Z2541 121),Z6306,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,Z7501,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4014 u76 76) u107 107),(R Z7750 u28 28),(R u65 Z29 65)⟩,⟨Z917,(R Z4927 u106 106),Z917,Z917⟩,⟨Z1852,Z5525,Z1852,Z1852⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4300 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z5036,Z1126,Z1126⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R Z3123 u128 128),(R (R Z7132 u28 28) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z503,(R Z4559 u106 106),Z503,Z503⟩,⟨(R u95 Z1373 95),Z5290,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5781 u106 106),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3509,Z7293,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4787 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z5395 u90 90),Z1644,Z1644⟩,⟨Z2596,Z6446,Z2596,Z2596⟩,⟨Z3754,(R Z7544 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4062,(R Z7801 u52 52),(R u65 Z66 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4948 u90 90),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1902,(R Z5549 u106 106),Z1902,Z1902⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6999 u28 28) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5202 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2154 46),(R Z5678 u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3328,(R Z7170 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u4 Z555 4),(R Z4614 u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5321 u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2408,Z5821,Z2408,Z2408⟩,⟨Z3568,Z7379,Z3568,Z3568⟩⟩,⟨⟨Z777,(R Z4809 u76 76),Z777,Z777⟩,⟨(R u65 Z1703 65),Z5431,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2642,(R Z6610 u104 104),Z2642,Z2642⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z4979,Z1072,Z1072⟩,⟨Z1937,Z5592,Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z7055,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4438,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5237 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2250,(R Z5715 u106 106),Z2250,Z2250⟩,⟨Z3382,(R Z7222 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z644,Z4716,Z644,Z644⟩,⟨(R u126 Z1536 126),(R Z5348 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u46 Z2467 46),(R Z6062 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3620,(R Z7449 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z810 u76 76),(R Z4843 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5465 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2665,Z6893,Z2665,Z2665⟩,⟨Z3854,Z7636,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3986 u76 76) u90 90),(R Z7721 u52 52),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R (R Z4872 u76 76) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,Z5499,Z1819,Z1819⟩,⟨Z2761,(R Z6922 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z296,(R Z4271 u90 90),Z296,Z296⟩,⟨Z1109,(R (R Z5012 u106 106) u107 107),Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z5627,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7103,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4498,Z460,Z460⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5270 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5762 u106 106),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3446,Z7266,Z3446,Z3446⟩⟩,⟨⟨Z689,(R Z4773 u76 76),Z689,Z689⟩,⟨Z1606,(R (R Z5377 u90 90) u106 106),Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z6358,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3703,Z7514,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4022 u76 76),(R (R Z7757 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u20 Z924 20),Z4935,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1868 u68 68),Z5530,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 Z2831 56),Z6976,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4319,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z5045,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R (R Z5663 u106 106) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7136 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4570 u106 106),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u95 Z1379 95),Z5296,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5791 u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3519,Z7300,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4791 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z5401 u90 90),Z1659,Z1659⟩,⟨Z2605,Z6506,Z2605,Z2605⟩,⟨Z3775,(R Z7557 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R Z7813 u52 52),(R u65 Z70 65)⟩,⟨Z1023,Z4955,Z1023,Z1023⟩,⟨Z1914,Z5560,Z1914,Z1914⟩,⟨(R u57 Z2941 57),(R Z7034 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4384 u106 106),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z2198,Z5683,Z2198,Z2198⟩,⟨Z3339,(R Z7192 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z564 4),Z4643,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5330 u90 90) u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2429,Z5833,Z2429,Z2429⟩,⟨Z3579,Z7407,Z3579,Z3579⟩⟩,⟨⟨Z787,(R Z4818 u76 76),Z787,Z787⟩,⟨Z1726,Z5437,Z1726,Z1726⟩,⟨Z2647,Z6650,Z2647,Z2647⟩,⟨Z3824,(R (R Z7595 u28 28) u52 52),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4208,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z4984,Z1076,Z1076⟩,⟨Z1960,Z5600,Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7069,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4450,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5245,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2254,Z5727,Z2254,Z2254⟩,⟨Z3388,Z7231,Z3388,Z3388⟩⟩,⟨⟨Z651,(R Z4738 u76 76),Z651,Z651⟩,⟨(R Z1547 u90 90),(R (R Z5354 u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6118,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3641,(R Z7466 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z823 1),(R Z4851 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),(R Z5469 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2706,Z6897,Z2706,Z2706⟩,⟨Z3861,(R (R Z7650 u28 28) u52 52),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3995 u76 76),(R Z7730 u52 52),(R u65 Z20 65)⟩,⟨Z897,(R Z4881 u76 76),Z897,Z897⟩,⟨(R u4 Z1825 4),Z5510,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2769 u125 125),Z6933,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4278 u90 90) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1115,(R Z5016 u106 106),Z1115,Z1115⟩,⟨(R u71 Z2019 71),Z5633,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,Z7114,Z3105,Z3105⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4523,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5275 u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2295,(R Z5768 u106 106),Z2295,Z2295⟩,⟨Z3471,Z7274,Z3471,Z3471⟩⟩,⟨⟨(R Z701 u110 110),(R Z4777 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5383 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6398,Z2560,Z2560⟩,⟨Z3715,Z7518,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4034 u76 76),(R Z7763 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z958,(R Z4940 u90 90),Z958,Z958⟩,⟨Z1879,Z5536,Z1879,Z1879⟩,⟨(R u127 Z2862 127),Z6985,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4334 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R Z5194 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5667 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7150 u52 52),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4583 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1427,Z5308,Z1427,Z1427⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5797 u107 107),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3527,Z7337,Z3527,Z3527⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4795 u76 76) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u1 Z1672 1),(R Z5410 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6526 u52 52),Z2611,Z2611⟩,⟨Z3783,(R Z7578 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u106 106),(R (R Z7825 u52 52) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,Z4961,Z1049,Z1049⟩,⟨Z1922,Z5568,Z1922,Z1922⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7042,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4403,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1191 56),Z5218,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2242,Z5691,Z2242,Z2242⟩,⟨Z3353,Z7202,Z3353,Z3353⟩⟩,⟨⟨Z620,Z4654,Z620,Z620⟩,⟨Z1481,(R Z5338 u90 90),Z1481,Z1481⟩,⟨(R u127 Z2437 127),Z5843,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3594,(R Z7418 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z799,(R Z4832 u76 76),Z799,Z799⟩,⟨Z1738,Z5446,Z1738,Z1738⟩,⟨Z2656,Z6884,Z2656,Z2656⟩,⟨Z3829,(R Z7613 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z267,(R Z4220 u107 107),Z267,Z267⟩,⟨Z1088,(R Z4993 u107 107),Z1088,Z1088⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5608 u106 106) u107 107),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u57 Z3021 57),(R Z7080 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4471,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5250,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,Z5733,Z2258,Z2258⟩,⟨Z3417,Z7244,Z3417,Z3417⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4742 u76 76) u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5358 u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2507,Z6178,Z2507,Z2507⟩,⟨Z3647,(R Z7479 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z847 65),(R Z4857 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u3 3),(R Z5475 u107 107),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6903,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3866,(R Z7691 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4007 u76 76),(R (R Z7743 u28 28) u104 104),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z4921 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u4 Z1833 4),Z5521,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u126 Z2806 126),Z6952,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4286 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5029,Z1121,Z1121⟩,⟨(R u56 Z2042 56),(R Z5653 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3118 u128 128),(R Z7126 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z4546,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u95 Z1368 95),Z5285,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2334,(R Z5774 u106 106),Z2334,Z2334⟩,⟨Z3500,(R Z7281 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z705,(R Z4782 u76 76),Z705,Z705⟩,⟨(R u95 Z1637 95),(R Z5390 u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6422,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3725,(R Z7524 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4055,(R (R Z7768 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R Z4944 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R Z5544 u106 106),Z1897,Z1897⟩,⟨(R u127 Z2868 127),(R Z6993 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4351,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5198 u90 90) u106 106),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u46 Z2143 46),(R Z5673 u107 107),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3321,(R Z7158 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z547,(R Z4594 u107 107),Z547,Z547⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5317 u90 90) u106 106),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5809 u107 107),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3534,(R (R Z7357 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4803 u76 76) u106 106),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1695 65),Z5423,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R (R Z6550 u28 28) u104 104),Z2632,Z2632⟩,⟨Z3789,(R Z7586 u52 52),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z4091,(R (R Z7846 u52 52) u104 104),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1058,(R Z4969 u106 106),Z1058,Z1058⟩,⟨(R u46 Z1926 46),(R Z5588 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2953 121),Z7049,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4430 u106 106),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5227,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2246,(R Z5710 u106 106),Z2246,Z2246⟩,⟨Z3373,(R Z7210 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z629,Z4675,Z629,Z629⟩,⟨Z1490,(R Z5344 u90 90),Z1490,Z1490⟩,⟨Z2454,Z5864,Z2454,Z2454⟩,⟨Z3615,Z7437,Z3615,Z3615⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4839 u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,Z5456,Z1750,Z1750⟩,⟨Z2661,Z6888,Z2661,Z2661⟩,⟨Z3835,(R (R Z7625 u52 52) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z287,Z4235,Z287,Z287⟩,⟨(R (R Z1100 u30 30) u54 54),Z4997,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5612 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z7085 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4478 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5254,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,Z5748,Z2262,Z2262⟩,⟨Z3425,(R Z7250 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z665 46),(R Z4746 u76 76),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u95 Z1590 95),(R Z5366 u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u57 Z2518 57),(R Z6226 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7495,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4862 u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1794,Z5482,Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),Z6909,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3915,(R (R Z7695 u28 28) u52 52),Z3915,Z3915⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),Z7715,(R u1 Z12 1)⟩,⟨Z869,(R (R Z4869 u76 76) u107 107),Z869,Z869⟩,⟨(R Z1816 u107 107),Z5490,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2755,Z6918,Z2755,Z2755⟩⟩,⟨⟨Z293,(R Z4263 u90 90),Z293,Z293⟩,⟨Z1105,Z5005,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5623 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7097 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z453,Z4490,Z453,Z453⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5266,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2285,(R (R Z5757 u106 106) u107 107),Z2285,Z2285⟩,⟨Z3441,(R (R Z7255 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z681,(R Z4770 u76 76),Z681,Z681⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5374 u90 90) u106 106),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u121 Z2542 121),(R Z6310 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,Z7508,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4016 u76 76) u107 107),(R Z7751 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z919 20),Z4929,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1858,Z5526,Z1858,Z1858⟩,⟨(R Z2821 u120 120),Z6964,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4306 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z5037,Z1127,Z1127⟩,⟨(R u57 Z2086 57),Z5658,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),(R Z7133 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z506,(R Z4562 u106 106),Z506,Z506⟩,⟨Z1375,Z5292,Z1375,Z1375⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5784 u106 106),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3510,Z7294,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4788 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1646,(R Z5397 u90 90),Z1646,Z1646⟩,⟨Z2598,Z6450,Z2598,Z2598⟩,⟨Z3756,(R Z7547 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R Z7806 u52 52),(R u65 Z67 65)⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4950 u90 90),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1903,(R Z5551 u107 107),Z1903,Z1903⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7009,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4376,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5203 u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2160 u58 58),Z5680,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3333,(R Z7178 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u4 Z557 4),Z4627,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5323 u90 90),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2422 u63 63),Z5826,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3570,Z7398,Z3570,Z3570⟩⟩,⟨⟨Z780,(R Z4811 u76 76),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z5433 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2644,Z6626,Z2644,Z2644⟩,⟨Z3809,(R (R Z7592 u28 28) u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4195,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,Z4980,Z1073,Z1073⟩,⟨(R u46 Z1939 46),Z5593,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2962 121),(R Z7058 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4442,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5239,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2251,(R Z5718 u107 107),Z2251,Z2251⟩,⟨Z3384,Z7223,Z3384,Z3384⟩⟩,⟨⟨Z646,(R Z4734 u76 76),Z646,Z646⟩,⟨(R u126 Z1541 126),(R Z5350 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2469 46),Z6098,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3632,(R Z7450 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z811,(R Z4845 u76 76),Z811,Z811⟩,⟨(R Z1760 u106 106),(R Z5466 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2694,Z6894,Z2694,Z2694⟩,⟨Z3858,Z7639,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3988 u76 76) u90 90),(R Z7723 u104 104),(R u1 Z17 1)⟩,⟨(R u20 Z879 20),(R (R Z4874 u76 76) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,Z5501,Z1820,Z1820⟩,⟨Z2764,Z6924,Z2764,Z2764⟩⟩,⟨⟨Z297,(R (R Z4274 u90 90) u106 106),Z297,Z297⟩,⟨Z1112,(R Z5013 u106 106),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z5628,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7105 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z462,Z4506,Z462,Z462⟩,⟨Z1341,(R Z5271 u106 106),Z1341,Z1341⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5763 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3449,(R Z7267 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z692,(R (R Z4774 u76 76) u106 106),Z692,Z692⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5378 u90 90) u106 106),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6362 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3708,Z7515,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4026 u76 76),(R (R Z7759 u28 28) u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z926 20),(R Z4937 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5532 u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u56 Z2832 56),Z6978,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4322,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5049,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R Z5664 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3254 127),Z7145,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z518 u3 3),(R Z4571 u106 106),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u95 Z1385 95),Z5298,(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5792 u107 107),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3521,(R Z7322 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4792 u76 76) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1663 1),(R Z5404 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6510,Z2607,Z2607⟩,⟨Z3776,(R (R Z7559 u52 52) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R Z7815 u52 52),(R u65 Z71 65)⟩,⟨Z1032,(R Z4956 u106 106),Z1032,Z1032⟩,⟨Z1919,Z5564,Z1919,Z1919⟩,⟨(R u57 Z2945 57),Z7038,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4391,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u20 Z1183 20),(R Z5212 u106 106),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨Z3341,(R Z7197 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z569 u28 28),Z4644,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u95 Z1475 95),(R Z5332 u90 90),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u127 Z2430 127),Z5838,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3589,Z7412,Z3589,Z3589⟩⟩,⟨⟨Z788,(R (R Z4828 u76 76) u106 106),Z788,Z788⟩,⟨Z1729,Z5439,Z1729,Z1729⟩,⟨Z2649,(R (R Z6682 u52 52) u104 104),Z2649,Z2649⟩,⟨Z3826,(R Z7596 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4211,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z4989,Z1077,Z1077⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7072 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4451,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2255,Z5728,Z2255,Z2255⟩,⟨Z3390,Z7234,Z3390,Z3390⟩⟩,⟨⟨Z652,(R Z4739 u76 76),Z652,Z652⟩,⟨(R u95 Z1580 95),(R Z5355 u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6126,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3642,(R Z7469 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z840 65),(R Z4852 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5471 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2713 u120 120),Z6898,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3862,(R Z7668 u104 104),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u76 76),(R Z7732 u52 52),(R u65 Z21 65)⟩,⟨Z909,(R Z4883 u76 76),Z909,Z909⟩,⟨(R u4 Z1827 4),(R Z5511 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2770 u125 125),(R Z6936 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4279 u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1116,(R Z5017 u106 106),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5634,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,(R Z7118 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4531,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5277 u107 107),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2300 46),(R Z5769 u106 106),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3472,(R Z7276 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z702 u110 110),(R Z4778 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u95 Z1633 95),(R (R Z5384 u90 90) u107 107),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2570,Z6406,Z2570,Z2570⟩,⟨Z3716,Z7519,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4035 u76 76),(R (R Z7764 u28 28) u52 52),(R u4 (R u1 Z38 1) 4)⟩,⟨Z961,(R Z4941 u90 90),Z961,Z961⟩,⟨Z1893,Z5540,Z1893,Z1893⟩,⟨Z2863,Z6986,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),(R Z4335 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R Z5195 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5668 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7153 u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4584 u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5314 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5798 u107 107),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3528,(R Z7343 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4797 u76 76) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5413 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2612,Z6530,Z2612,Z2612⟩,⟨Z3784,Z7581,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u106 106),(R Z7828 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z4962,Z1051,Z1051⟩,⟨Z1923,Z5570,Z1923,Z1923⟩,⟨(R u121 Z2949 121),(R Z7043 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4422,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u20 Z1193 20),Z5223,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2243,Z5698,Z2243,Z2243⟩,⟨Z3355,Z7203,Z3355,Z3355⟩⟩,⟨⟨Z621,Z4655,Z621,Z621⟩,⟨(R u95 Z1484 95),(R Z5340 u90 90),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u127 Z2441 127),Z5845,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3596,Z7419,Z3596,Z3596⟩⟩,⟨⟨Z800,(R Z4834 u76 76),Z800,Z800⟩,⟨Z1739,Z5447,Z1739,Z1739⟩,⟨Z2657,Z6885,Z2657,Z2657⟩,⟨Z3830,Z7614,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z268,Z4223,Z268,Z268⟩,⟨(R Z1097 u30 30),Z4994,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1975 u110 110),(R Z5609 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),Z7082,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4474 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z5251,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,Z5734,Z2259,Z2259⟩,⟨Z3420,Z7245,Z3420,Z3420⟩⟩,⟨⟨Z657,(R Z4743 u76 76),Z657,Z657⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5359 u90 90),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u57 Z2509 57),Z6190,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,(R (R Z7481 u52 52) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u3 3),(R Z5476 u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6905,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3868,(R (R Z7692 u28 28) u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4010 u76 76) u106 106),(R (R Z7746 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4924,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u4 Z1836 4),(R Z5522 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u126 Z2807 126),Z6953,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4291 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,Z5030,Z1123,Z1123⟩,⟨(R u56 Z2044 56),(R Z5654 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u128 128),(R Z7129 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z497,Z4548,Z497,Z497⟩,⟨Z1369,Z5286,Z1369,Z1369⟩,⟨Z2336,(R Z5775 u106 106),Z2336,Z2336⟩,⟨Z3501,(R Z7283 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4784 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1638 95),(R Z5391 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6426,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3729,(R (R Z7526 u28 28) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u90 90),Z7797,(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z4945 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,(R Z5545 u106 106),Z1898,Z1898⟩,⟨(R u127 Z2869 127),(R Z6994 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4354,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z5199 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2147 46),(R Z5674 u107 107),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3323,Z7159,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z548 4),(R Z4598 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5318 u90 90) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5817,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3563,(R Z7359 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z758,(R (R Z4804 u76 76) u107 107),Z758,Z758⟩,⟨(R u65 Z1698 65),Z5424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),(R Z6554 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,Z7587,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4092,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1064,Z4971,Z1064,Z1064⟩,⟨Z1928,(R Z5589 u107 107),Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R Z7051 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4431 u106 106),Z387,Z387⟩,⟨Z1210,Z5228,Z1210,Z1210⟩,⟨Z2247,(R Z5711 u106 106),Z2247,Z2247⟩,⟨Z3375,Z7211,Z3375,Z3375⟩⟩,⟨⟨Z631,Z4695,Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5345 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2459,Z6030,Z2459,Z2459⟩,⟨Z3616,Z7440,Z3616,Z3616⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4840 u76 76) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1751,Z5457,Z1751,Z1751⟩,⟨Z2662,Z6889,Z2662,Z2662⟩,⟨Z3839,Z7627,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z288,Z4248,Z288,Z288⟩,⟨(R (R Z1101 u30 30) u54 54),Z4998,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5613 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7088,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z436,(R Z4480 u107 107),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5256,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2263,(R (R Z5753 u106 106) u107 107),Z2263,Z2263⟩,⟨Z3427,(R Z7251 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u46 Z667 46),(R Z4747 u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u95 Z1591 95),(R Z5367 u90 90),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u57 Z2524 57),Z6238,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3665,Z7497,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4863 u76 76) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5484,Z1797,Z1797⟩,⟨(R (R Z2741 u54 54) u61 61),Z6910,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3947,Z7705,Z3947,Z3947⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33057 ok33057)
