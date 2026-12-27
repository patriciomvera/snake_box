import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s32531 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10470088732) (lf 15570763856) (lf 57349)) (node (lf 819750800901554310) (lf 8486340029205837201436) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 8486511192379956658252) (lf 6375989323) (lf 6375989323)) (node (lf 16040902830) (lf 108856349327368) (lf 16040902830) (lf 16040902830))) (node (node (lf 80999653353768227677749252) (lf 102258876825611) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 954857684640202796) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882121) (lf 137999446966280) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153058410315055288) (lf 765688907835981836) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7748434236364146507923) (lf 123152416636939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840811) (lf 1116992771199598646) (lf 3959840811) (lf 3959840811)) (node (lf 6510338079) (lf 1130494776672829472) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 13422477384) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 981901273039798336) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219110) (lf 1071978764957499486) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359067) (lf 999889283538616356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335429) (lf 13691314252) (lf 8781623065464292442182) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 8043699236229295472668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223433) (lf 9150566961834990714964) (lf 6510223433) (lf 6510223433)) (node (lf 974931) (lf 127558247759880) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 5771886603) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 8265060173910305767468) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 8191246158425383026700) (lf 974959) (lf 974959))) (node (node (lf 10256777031044682629126) (lf 136349911810076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532539) (lf 1008906379203444790) (lf 532539) (lf 532539)) (node (lf 53332690018337) (lf 1130525563267301412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 828759098794573850) (lf 3391789) (lf 3391789))) (node (node (lf 14966579351) (lf 123159530176596) (lf 14966579351) (lf 14966579351)) (node (lf 15571026121) (lf 1026943867054456896) (lf 15571026121) (lf 15571026121)) (node (lf 9076870068535266394278) (lf 127553281097736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506533) (lf 999900283486847014) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483101701) (lf 1138794) (lf 2483101701) (lf 2483101701)) (node (lf 33538393350181) (lf 85769021210652) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933972369477) (lf 1117015860944044118) (lf 48933972369477) (lf 48933972369477)) (node (lf 991349) (lf 1044916486805815308) (lf 991349) (lf 991349))) (node (node (lf 1695903) (lf 112159246434380) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 8265123224305089069100) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029675210) (lf 1130500273425743892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 6272613642368306118676) (lf 3211529) (lf 3211529))) (node (node (lf 102814874558611) (lf 112162400469046) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 8265060181606887161914) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909216) (lf 138000118448170) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162439) (lf 747685504442744864) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 15033253984) (lf 2886000675) (lf 2886000675)) (node (lf 981897982156300426) (lf 8043735289215570313288) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164705535475786) (lf 127554086502408) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457393) (lf 1044953872214982698) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 94562295316487) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 7822239236948668891180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 9150621011627589025888) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 116555346771979) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669463) (lf 837769592020877366) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 137998776270870) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 1071984264596013076) (lf 3178773) (lf 3178773))) (node (node (lf 33537319477261) (lf 125356808634426) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630279) (lf 9150593969139103825978) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382426180) (lf 138003608223812) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178833) (lf 6272640672762163413028) (lf 3178833) (lf 3178833))) (node (node (lf 6778363941) (lf 8412490002516081475612) (lf 6778363941) (lf 6778363941)) (node (lf 100344827939107644646129676) (lf 1117002666804592712) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 93463052107784) (lf 15906676941) (lf 15906676941)) (node (lf 3375485) (lf 127555160637488) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548869) (lf 11543085067) (lf 108857020432452) (lf 548869)) (node (lf 8486322024707295297670) (lf 954848888547180572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 1026932872340865100) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 15569813512) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 102260353220619) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1026915279751872556) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 138000520839176) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 8781415867995595816972) (lf 2056379) (lf 2056379))) (node (node (lf 1243039678052057092) (lf 100066027552796) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 137451504287898) (lf 8043699250522946633782) (lf 137451504287898) (lf 137451504287898)) (node (lf 6376054815) (lf 1130512368859136032) (lf 6376054815) (lf 6376054815)) (node (lf 3244321) (lf 828753601236353050) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 116555346772032) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726957799) (lf 693631310173929480) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490139) (lf 1071984265669754916) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 704523) (lf 1071984268219891786) (lf 1335431)) (node (lf 102815948431523) (lf 918820093004709916) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 9150593983432754987092) (lf 5839167571) (lf 5839167571)) (node (lf 13651122103079349665842) (lf 5903624713299868942348) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1187979) (lf 123151745286155) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 954857684774584364) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130496974353940492) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 1044946173620207628) (lf 17249018081) (lf 17249018081))) (node (node (lf 86871553228934) (lf 112161729380396) (lf 86871553228934) (lf 86871553228934)) (node (lf 483375) (lf 918836583665762362) (lf 483375) (lf 483375)) (node (lf 12986944728738600517712) (lf 101166210785318) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309885) (lf 891797393983979546) (lf 3309885) (lf 3309885))) (node (node (lf 10625612834976808796176) (lf 14630469718) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829040083011) (lf 125351439925312) (lf 58829040083011) (lf 58829040083011)) (node (lf 9076870067985174806694) (lf 82468740972552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 91264834371622) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630618117) (lf 819740897712504843) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 981870487788011548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 8486511200076538052698) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 6272568601973985820684) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 1008918473160097803) (lf 1140957193) (lf 1140957193)) (node (lf 12349489300) (lf 9150566939844758159404) (lf 12349489300) (lf 12349489300)) (node (lf 1810525) (lf 137998642053140) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1044926382947483668) (lf 3178765) (lf 3178765))) (node (node (lf 6862900449933387776138) (lf 123157516910646) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161633475) (lf 8043735281518988918842) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 101166881873968) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 1044931881311010848) (lf 3293511) (lf 3293511))) (node (node (lf 6644129827) (lf 15435907174) (lf 6644129827) (lf 6644129827)) (node (lf 44535388921925) (lf 9150539933640156676168) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164155175485482) (lf 90165322481672) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424627) (lf 127555698294832) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 900814492802809900) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 819749697295401004) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 1117019159479009382) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307144792) (lf 1044923083875680268) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1812127763) (lf 125351037157387) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685277862) (lf 8486340043499488362550) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305045) (lf 1130493676758532122) (lf 15101305045) (lf 15101305045)) (node (lf 3326229) (lf 6493992586751244533782) (lf 3326229) (lf 3326229))) (node (node (lf 85837127663780156267462668) (lf 13422362688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 954873077803057216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474425509) (lf 1130525565549002822) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 1044926384021225508) (lf 3342673) (lf 3342673))) (node (node (lf 15369281699) (lf 819740898383806492) (lf 15369281699) (lf 15369281699)) (node (lf 129757137707210) (lf 8486457149184428113996) (lf 129757137707210) (lf 129757137707210)) (node (lf 1957999) (lf 891809487940616200) (lf 1957999) (lf 1957999)) (node (lf 3473789) (lf 1044957171152568368) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548875) (lf 12214951990) (lf 118753162035268) (lf 548875)) (node (lf 3288637449) (lf 1026906483658850332) (lf 3288637449) (lf 3288637449)) (node (lf 14966972615) (lf 981901273039814740) (lf 14966972615) (lf 14966972615)) (node (lf 202317522370608) (lf 127556636950536) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 112711552966797) (lf 1035930177937129530) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477615) (lf 7527172396562072010796) (lf 4362477615) (lf 4362477615)) (node (lf 123709622493385) (lf 138001997414408) (lf 123709622493385) (lf 123709622493385)) (node (lf 1711431637323710524) (lf 1044931879968833548) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295408787) (lf 112160655638556) (lf 14295408787) (lf 14295408787)) (node (lf 4094124077) (lf 8412670160794827784246) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708908190) (lf 1130525562998865952) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 765696603612069914) (lf 3260711) (lf 3260711))) (node (node (lf 253975) (lf 13690912844) (lf 253975) (lf 253975)) (node (lf 48933703852041) (lf 125351037157440) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805324288167) (lf 891789696731021320) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408225) (lf 7969786164642314584102) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597579) (lf 15033491552) (lf 127558247759952) (lf 1597579)) (node (lf 837764100167843978) (lf 8265096193911231774748) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151123) (lf 1117009263874359380) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 9329000512) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 8486457131592242069548) (lf 1466531) (lf 1466531)) (node (lf 12765570287955624935450) (lf 1130514566540247052) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195139) (lf 8781650055176219508748) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 4362575905) (lf 1008908577555349562) (lf 4362575905) (lf 4362575905)) (node (lf 141302345490649) (lf 1130514568285077542) (lf 141302345490649) (lf 141302345490649)) (node (lf 3350935) (lf 1044953871141240858) (lf 3350935) (lf 3350935))) (node (node (lf 123705863938193) (lf 868438) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 7822338331533634011208) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835899593) (lf 909811792090447880) (lf 136904835899593) (lf 136904835899593)) (node (lf 3441003) (lf 972868784883367974) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 900805696709787676) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1008892085552283676) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237843) (lf 1026940568922259546) (lf 121510599237843) (lf 121510599237843)) (node (lf 974935) (lf 6051225687487578062860) (lf 974935) (lf 974935))) (node (node (lf 2214731785) (lf 116554004594695) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1026915280154820652) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1130488178931875862) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 81369229721620) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539877081226) (lf 136351656640566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530236715075) (lf 9150539925943575281722) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504023779) (lf 138000521101360) (lf 15504023779) (lf 15504023779)) (node (lf 3162443) (lf 972865486348386336) (lf 3162443) (lf 3162443))) (node (node (lf 15235063971) (lf 6862963500321660567580) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 109958277021768) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 101166210138120) (lf 7315742797) (lf 7315742797)) (node (lf 3408249) (lf 972874282441408560) (lf 3408249) (lf 3408249)))) (node (node (node (lf 352267) (lf 837769590141796363) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 837764094462738476) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 137999850315814) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456441) (lf 747674508521160716) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 918834384642506806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832803997) (lf 137999044608026) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 747680006079299606) (lf 3326231) (lf 3326231))) (node (node (lf 121506572230805) (lf 14630469696) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486189767) (lf 109958276907072) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062977070778040484) (lf 999910175803162698) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473749) (lf 7969786163542802956324) (lf 3473749) (lf 3473749))) (node (node (lf 15369281669) (lf 8486322014807327686684) (lf 15369281669) (lf 15369281669)) (node (lf 1062970472097464460) (lf 1008918473160179788) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 127555160375304) (lf 7449927727) (lf 7449927727)) (node (lf 3383707) (lf 12348686404) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105984) (lf 127557845057604) (lf 77978150488493595035746308)) (node (lf 162730942431240) (lf 7822320292945868685340) (lf 162730942431240) (lf 162730942431240)) (node (lf 6510223439) (lf 1117009263874195540) (lf 6510223439) (lf 6510223439)) (node (lf 974965) (lf 130849266335752) (lf 974965) (lf 974965))) (node (node (lf 7527046286980976582794) (lf 109955995140107) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532529) (lf 8265042159511796252716) (lf 532529) (lf 532529)) (node (lf 123159866671304) (lf 138003608223752) (lf 123159866671304) (lf 123159866671304)) (node (lf 2105581) (lf 909804095509397516) (lf 2105581) (lf 2105581))) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 4094009373) (lf 8412697182392592056374) (lf 4094009373) (lf 4094009373)) (node (lf 122610177917086) (lf 1130500274499485732) (lf 122610177917086) (lf 122610177917086)) (node (lf 3195179) (lf 7969759136447480545306) (lf 3195179) (lf 3195179))) (node (node (lf 10805829783) (lf 13691076684) (lf 10805829783) (lf 10805829783)) (node (lf 127557845983430) (lf 1026940568519524416) (lf 127557845983430) (lf 127557845983430)) (node (lf 135805726941383) (lf 81368424022024) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375461) (lf 891813892429758502) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350187) (lf 9150539909450900865052) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569923) (lf 1117012562409111638) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 7453151215494289850380) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 981894679258415176) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 1008900880974135340) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 1130534357749841932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 675621313334919188) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 136350985551916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1116994970222854202) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 1130534359494672422) (lf 141302345441441) (lf 141302345441441)) (node (lf 3547567) (lf 6493992592248802672672) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132496) (lf 14630600794) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410282221763) (lf 8486421118188385828936) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080077512) (lf 87965493886984) (lf 136355080077512) (lf 136355080077512)) (node (lf 3285391) (lf 1071984265803972646) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 1026906483658555403) (lf 73735) (lf 73735)) (node (lf 130304007577765) (lf 1035913683316555804) (lf 130304007577765) (lf 130304007577765)) (node (lf 990910679573217428) (lf 1117012562409242714) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986667575) (lf 828747003226963980) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 1026937269984591879) (lf 5436088337) (lf 5436088337)) (node (lf 65424633159703) (lf 837769590544482358) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 1130496975025029142) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 972858889278717972) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477275) (lf 116560715481146) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 8486484160886587736122) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1130534360165761072) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 8191327234213792120864) (lf 3375437) (lf 3375437))) (node (node (lf 12013887651) (lf 7822194192156302082076) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140365) (lf 1008916274808094792) (lf 51132727140365) (lf 51132727140365)) (node (lf 892973) (lf 972868784883023880) (lf 892973) (lf 892973)) (node (lf 3506553) (lf 1044943977012838448) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1400971) (lf 954863182198259723) (lf 1400971) (lf 1400971)) (node (lf 385063) (lf 8486340038001930223660) (lf 385063) (lf 385063)) (node (lf 48934106603593) (lf 137998104625160) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956054201) (lf 828755799320117260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12013723795) (lf 119853881704459) (lf 12013723795) (lf 12013723795)) (node (lf 4094124083) (lf 1008906378532094006) (lf 4094124083) (lf 4094124083)) (node (lf 6510338139) (lf 1130525562596212762) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 127553415708694) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084564) (lf 868416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1035941177416278150) (lf 1026932871938015296) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892455) (lf 16846225488) (lf 1892455) (lf 1892455)) (node (lf 3424599) (lf 127554355232804) (lf 3424599) (lf 3424599))) (node (node (lf 6912663591) (lf 7822257242551085383708) (lf 6912663591) (lf 6912663591)) (node (lf 5436465223) (lf 8412697194487219961932) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833871) (lf 12348686344) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506559) (lf 127556637884486) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 999917876880851032) (lf 90117)) (node (lf 1035923583015338118) (lf 837755299711893532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1008918473831350348) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 111055641018376) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 102263910039610) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 94563771875372) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 137999715434504) (lf 53332287332425) (lf 53332287332425)) (node (lf 1121531562716496056) (lf 7969759128750899150860) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 1220629) (lf 1220629)) (node (lf 3959775259) (lf 7527172402059630149686) (lf 3959775259) (lf 3959775259)) (node (lf 6376087639) (lf 1130496975696117792) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 6272613645666841002010) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 119860189937736) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1008922871206674496) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777123) (lf 1130534363252768862) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391835) (lf 127554355331108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597573) (lf 14228185172) (lf 1071984267951456326) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 8265060165114212745244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6510223377) (lf 8412724220483030745172) (lf 6510223377) (lf 6510223377)) (node (lf 974899) (lf 130857453862920) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 119852807749643) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 8412634126500250615852) (lf 97318457409680) (lf 97318457409680)) (node (lf 52233044189259) (lf 1130491476795719692) (lf 52233044189259) (lf 52233044189259)) (node (lf 974943) (lf 8781541968785162420236) (lf 974943) (lf 974943))) (node (node (lf 10256777044239291965446) (lf 102266124582956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362526767) (lf 8486529194683838267446) (lf 4362526767) (lf 4362526767)) (node (lf 53332689952801) (lf 1130534359360454692) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 909828290133966874) (lf 3440941) (lf 3440941))) (node (node (lf 999887088878043286) (lf 125358553464916) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1663051) (lf 123152416636992) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 792716001010696200) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539301) (lf 127555698212902) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8265123215508996046876) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076869) (lf 125351439925334) (lf 51133264076869) (lf 51133264076869)) (node (lf 958565) (lf 8781316788803793485836) (lf 958565) (lf 958565))) (node (node (lf 1695919) (lf 112155958018059) (lf 1695919) (lf 1695919)) (node (lf 12013838485) (lf 8412697176895033917484) (lf 12013838485) (lf 12013838485)) (node (lf 9224371956933029675162) (lf 1130512368053829652) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 720657309608706068) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 8412634134196832010298) (lf 13624729795) (lf 13624729795)) (node (lf 1153045214430691488) (lf 1130525563669954602) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3211591) (lf 8191102054232423186464) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 136354475212896) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 8265096218100487585864) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355938164705535475754) (lf 101166075904008) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3482023) (lf 101166881472560) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 94562295316491) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 8043600165833586163756) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 1117015860944126048) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264583256) (lf 8191048000041778364428) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 119855827861590) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 8043618185729653817398) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 1130525562327777302) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 5903651740395191353366) (lf 3195157) (lf 3195157))) (node (node (lf 51129505521677) (lf 126456320278586) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 1026922976736215098) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604257418382426148) (lf 138004682096708) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211601) (lf 828753601907441700) (lf 3211601) (lf 3211601))) (node (node (lf 10773348923200854310916) (lf 8486276978811053899804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114897932) (lf 8043735291414593568844) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906676909) (lf 891806189405683720) (lf 15906676909) (lf 15906676909)) (node (lf 3391869) (lf 1071953475720052784) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286727) (lf 11543863340) (lf 972886377069330500) (lf 286727)) (node (lf 3288653861) (lf 85767678853148) (lf 3288653861) (lf 3288653861)) (node (lf 13893198023) (lf 9150611993433217990732) (lf 13893198023) (lf 13893198023)) (node (lf 7449747505) (lf 108857020432392) (lf 7449747505) (lf 7449747505))) (node (node (lf 95118293049477) (lf 981886982408585274) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1035922479140831276) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565960) (lf 16845832200) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 893021) (lf 792710504794947596) (lf 893021) (lf 893021))) (node (node (lf 1243039678521843716) (lf 102265050841116) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 137451504222362) (lf 8265060179407863906358) (lf 137451504222362) (lf 137451504222362)) (node (lf 123710025195727) (lf 1130514567882424352) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277089) (lf 8191102050933888303130) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 13422641224) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 1117009263874179136) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407277777095) (lf 765688905285599240) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178845) (lf 828755801064947750) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597575) (lf 14630469639) (lf 999917870841004112) (lf 1597575)) (node (lf 6862972516324592599178) (lf 9150503880653881835548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107603027) (lf 1026937270387376212) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 1187975) (lf 125351036977159) (lf 1187975) (lf 1187975)) (node (lf 3691405347) (lf 8043735273822407524396) (lf 3691405347) (lf 3691405347)) (node (lf 50033349713947) (lf 792710508083281932) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249009888) (lf 8781559983183671934988) (lf 17249009888) (lf 17249009888))) (node (node (lf 100065692762246) (lf 116559775957036) (lf 100065692762246) (lf 100065692762246)) (node (lf 483359) (lf 954865381221597242) (lf 483359) (lf 483359)) (node (lf 12986944728738600517664) (lf 138001058676774) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244351) (lf 8191246166121964421146) (lf 3244351) (lf 3244351))) (node (node (lf 10625756950164884652048) (lf 15033172054) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 58829979623499) (lf 1117018059967332416) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 972859988789870600) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457383) (lf 972868784883269670) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 837755296490422283) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 9150566931048665137180) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974708232082422267924) (lf 1008926170412744794) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121147479) (lf 7305586270103599759372) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 1008918476045942860) (lf 2214731789) (lf 2214731789)) (node (lf 101167016476820) (lf 8412724198492798189612) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510321755) (lf 999880488989212692) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 1044931880505704468) (lf 3195149) (lf 3195149))) (node (node (lf 8043492070650799079562) (lf 125356540198966) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235375299) (lf 8265096210403906191418) (lf 15235375299) (lf 15235375299)) (node (lf 6778806339) (lf 1130512369932877872) (lf 6778806339) (lf 6778806339)) (node (lf 3342663) (lf 999900283084193824) (lf 3342663) (lf 3342663))) (node (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140427) (lf 981894675970048072) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941613) (lf 972867685371379720) (lf 1941613) (lf 1941613)) (node (lf 3506547) (lf 1071957878195994672) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 837764092986343468) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 16845283336) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956300009) (lf 7453223273088327909388) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3422773267) (lf 126450683002891) (lf 3422773267) (lf 3422773267)) (node (lf 1107986675685277846) (lf 837769593363054646) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305037) (lf 1130494776270176282) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 738672806824542230) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 13690830912) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768226848774) (lf 109956934729792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307497681061) (lf 138004280164422) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375445) (lf 1044928583044513828) (lf 3375445) (lf 3375445))) (node (node (lf 11611185285) (lf 7822239228152575868956) (lf 11611185285) (lf 11611185285)) (node (lf 120960038027404) (lf 954875278302806092) (lf 120960038027404) (lf 120960038027404)) (node (lf 7449960551) (lf 96762392346632) (lf 7449960551) (lf 7449960551)) (node (lf 3506557) (lf 1071984266475061296) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 12482723847) (lf 122052099571780) (lf 286739)) (node (lf 162730942447652) (lf 1035913683047809052) (lf 162730942447652) (lf 162730942447652)) (node (lf 16040714439) (lf 1008922871206690900) (lf 16040714439) (lf 16040714439)) (node (lf 1657385143260282928) (lf 111056043720712) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 6346382602072256233604) (lf 102261695397895) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 7822320301741961707564) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930389) (lf 138002265882632) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105595) (lf 101164465553420) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 116558702215196) (lf 10537312389) (lf 10537312389)) (node (lf 4094124061) (lf 1026920777310191670) (lf 4094124061) (lf 4094124061)) (node (lf 123160269373598) (lf 1130534359092019232) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309863) (lf 7305676349792728727578) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 119860458373196) (lf 6375596055) (lf 6375596055)) (node (lf 12101460473106039095364) (lf 7114244160) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108608413863) (lf 909804095508938760) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 1044931881713664038) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335443) (lf 15033171979) (lf 130857453862992) (lf 1335443)) (node (lf 837765199679471754) (lf 8412670146501176623132) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698586323) (lf 1026940568519524438) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419))) (node (node (lf 1302667) (lf 918844280247222283) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 954857686116761644) (lf 1466515) (lf 1466515)) (node (lf 12765561280206010400794) (lf 137998105182220) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 1071984264059142156) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 125355869110316) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362477601) (lf 1026922976333267002) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179297) (lf 137999850012710) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408193) (lf 8781623041275036631066) (lf 3408193) (lf 3408193))) (node (node (lf 88521290514576) (lf 16643981398) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 738678302235164680) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457387) (lf 127554489548838) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074183301) (lf 918820090991050763) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 9150593952646429409308) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307530389) (lf 9150612001129799385178) (lf 119311307530389) (lf 119311307530389)) (node (lf 974903) (lf 6125012663782550487052) (lf 974903) (lf 974903))) (node (node (lf 3288473609) (lf 116557292945492) (lf 3288473609) (lf 3288473609)) (node (lf 3691405351) (lf 9150611975841031946284) (lf 3691405351) (lf 3691405351)) (node (lf 6510321749) (lf 1130491477466808342) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 891794095449096212) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 12482773050) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 981886979388653626) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 999895882152001584) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 127554086797344) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 774704902110019612) (lf 11476983971) (lf 11476983971)) (node (lf 51132727140421) (lf 8265123239698251857992) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742765) (lf 91264028819464) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 127555160539184) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 837769595577647158) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8043618180232095678508) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 138001997799494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 7969741114352389636108) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013707411) (lf 1026940568519524359) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 954863182198341686) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 1130512368456482842) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 8781442895090918227990) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 15033172032) (lf 88521223348365) (lf 88521223348365)) (node (lf 927851487757353094) (lf 954875276826345536) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 127558718603428) (lf 1130525565817438282) (lf 127558718603428) (lf 127558718603428)) (node (lf 3490133) (lf 1044931881579446308) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 819740901202378780) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137707148) (lf 1026932871938097228) (lf 129757137707148) (lf 129757137707148)) (node (lf 909391) (lf 1071953475719790600) (lf 909391) (lf 909391)) (node (lf 3408255) (lf 15570763844) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 524299) (lf 130857453862980) (lf 1106053)) (node (lf 1400875) (lf 8265042150715703230492) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 8265123246295321624660) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 999917870841004040) (lf 958563) (lf 958563))) (node (node (lf 7527046286980775231620) (lf 112155286831115) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 401425) (lf 900814490588217388) (lf 401425) (lf 401425)) (node (lf 136354476007636) (lf 16846225416) (lf 136354476007636) (lf 136354476007636)) (node (lf 2105565) (lf 127552744620044) (lf 2105565) (lf 2105565))) (node (node (lf 954848892909928580) (lf 125354795368476) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11658630518499585654812) (lf 981884781439172662) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 8191120065332397817882) (lf 3260715) (lf 3260715))) (node (node (lf 14966595743) (lf 136353133035596) (lf 14966595743) (lf 14966595743)) (node (lf 14497161414) (lf 1035947767908483136) (lf 14497161414) (lf 14497161414)) (node (lf 131407143297191) (lf 891794094777597960) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391845) (lf 909828290939273254) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 981870486714236956) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1026943867054456918) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 666609716033650700) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 1008916276754251848) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 1026915279752052780) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 1130491477332590612) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 6125012668180596998164) (lf 3482023) (lf 3482023))) (node (node (lf 85232590957989897477251082) (lf 102266795671606) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4765294659) (lf 8486403096093294919738) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942040) (lf 1130500274902138922) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195205) (lf 1044925284241145888) (lf 3195205) (lf 3195205))) (node (node (lf 123156108116112) (lf 136354072559706) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410416439491) (lf 918844282260521032) (lf 120410416439491) (lf 120410416439491)) (node (lf 59930564976683) (lf 891800691847462920) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375473) (lf 828759099868315690) (lf 3375473) (lf 3375473)))) (node (node (node (lf 188423) (lf 1026906486276390940) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 6863008545114027376684) (lf 130304007577741) (lf 130304007577741)) (node (lf 118761551708308) (lf 1026943867457142880) (lf 118761551708308) (lf 118761551708308)) (node (lf 16712130791) (lf 693631312992616460) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 1026937269984591883) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 7379535399074901999670) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 1130500273559961622) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 999880487445594132) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 12482953274) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 981886980462428218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 138004682702958) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391821) (lf 1044953871543894048) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 774704903586414620) (lf 15235113123) (lf 15235113123)) (node (lf 51132458639373) (lf 9150593976835685220424) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 999890383049900040) (lf 7315693645) (lf 7315693645)) (node (lf 3539321) (lf 8781541988576371720240) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1663115) (lf 981884780365135883) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 837764095804915756) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882133) (lf 137998641561608) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904835801273) (lf 765688907030675468) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 4094124075) (lf 1026920777310011446) (lf 4094124075) (lf 4094124075)) (node (lf 6510338135) (lf 138004279803930) (lf 6510338135) (lf 6510338135)) (node (lf 3293467) (lf 127553415806998) (lf 3293467) (lf 3293467))) (node (node (lf 990879889489084556) (lf 16643981376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1035941177349128326) (lf 112157300195392) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 65428391780423) (lf 138004682096720) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490135) (lf 891802891542118436) (lf 3490135) (lf 3490135))) (node (node (lf 88859811120685952352403462) (lf 8043618171436002656284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 981896876067078220) (lf 6376005711) (lf 6376005711)) (node (lf 7449960527) (lf 118759604551688) (lf 7449960527) (lf 7449960527)) (node (lf 3539327) (lf 111063023091786) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 10470121500) (lf 127557845844056) (lf 155653)) (node (lf 1035927981061849222) (lf 900805692213428252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 9150593979034708475980) (lf 6375989319) (lf 6375989319)) (node (lf 16040706222) (lf 5369266184) (lf 16040706222) (lf 16040706222))) (node (node (lf 81000834017446539126980612) (lf 900822189384204346) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 981879282807078956) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 137999849668616) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058409375531192) (lf 8191120057635816423436) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1243008891726479364) (lf 125351439925259) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 102816351084699) (lf 8043681236124437119030) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087583) (lf 1130500274231050272) (lf 6376087583) (lf 6376087583)) (node (lf 3178785) (lf 6272631660065350516762) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 1026937269984591936) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608643271) (lf 138004683096174) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 8781623046772594769956) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 704519) (lf 999910174259544138) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 8412634117704157593628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553310987325458780586000) (lf 8486511196778003169364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 119856096297024) (lf 647215) (lf 647215)) (node (lf 11879694480) (lf 918828889097732140) (lf 11879694480) (lf 11879694480)) (node (lf 51133398212635) (lf 1130493675819008012) (lf 51133398212635) (lf 51133398212635)) (node (lf 909407) (lf 7969903243938975268876) (lf 909407) (lf 909407))) (node (node (lf 84023517546408279781031942) (lf 11543248940) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532535) (lf 1026920777712959542) (lf 532535) (lf 532535)) (node (lf 53332555735073) (lf 1130496976098770982) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457325) (lf 101165405175834) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 14227947604) (lf 1318945) (lf 1318945)) (node (lf 58829174317131) (lf 1117015860944044096) (lf 58829174317131) (lf 58829174317131)) (node (lf 9076843046387410583718) (lf 82467935666184) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359079) (lf 1071957877524906022) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 8412697168098940895260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 136347495776342) (lf 48933972254741) (lf 48933972254741)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 7600842271574581133446) (lf 981896874993221643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416491669) (lf 8486484153190006341676) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956933029609626) (lf 1130514567077117972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260681) (lf 828753600833699860) (lf 3260681) (lf 3260681))) (node (node (lf 120409073885339) (lf 12214517814) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161600707) (lf 8486421110491804434490) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 138004279935018) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 1044926383752790048) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 15301689444) (lf 6644097059) (lf 6644097059)) (node (lf 981897982089117834) (lf 8412670170690432434248) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164705535279146) (lf 90164517175304) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3359091) (lf 101166881570864) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 94567328645164) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 8264961094718503436332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1035953265735155812) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161204) (lf 8781343810401557757964) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1543675923) (lf 123151745466379) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 8264979114614571089974) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853197) (lf 1130534358420930582) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 6272586621870053474326) (lf 3227925) (lf 3227925))) (node (node (lf 85837127663781805736280084) (lf 12483117114) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687899719) (lf 1035930175990972474) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 1130514570432561222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 7305658340891777351716) (lf 3244369) (lf 3244369))) (node (node (lf 11611185315) (lf 774704904928591900) (lf 11611185315) (lf 11611185315)) (node (lf 121509793849485) (lf 8265096220299510841420) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 101166881308680) (lf 15906480301) (lf 15906480301)) (node (lf 3416479) (lf 1044953872617635888) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 12214919222) (lf 127556636950596) (lf 155659)) (node (lf 2617548809) (lf 981870486714056732) (lf 2617548809) (lf 2617548809)) (node (lf 14966972619) (lf 1035940071595622476) (lf 14966972619) (lf 14966972619)) (node (lf 7315529777) (lf 972886377069330440) (lf 7315529777) (lf 7315529777))) (node (node (lf 112710479093893) (lf 981886979388424203) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 94565114052652) (lf 4362477615) (lf 4362477615)) (node (lf 12691900407449987498056) (lf 16844881928) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 892989) (lf 7305703363693911605260) (lf 892989) (lf 892989))) (node (node (lf 10537312403) (lf 10469507100) (lf 10537312403) (lf 10537312403)) (node (lf 1126002723126591642) (lf 8043735279319965663286) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025195679) (lf 137999447359520) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 6494019610548032061466) (lf 3227941) (lf 3227941))) (node (node (lf 253979) (lf 136352864600136) (lf 253979) (lf 253979)) (node (lf 44535120437257) (lf 119852807929920) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407277777063) (lf 792710503452475400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 14630838362) (lf 127557845057616) (lf 1204363)) (node (lf 783720904639398026) (lf 954848888681562140) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933395) (lf 9150611997831264501844) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 125351036977163) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 8265096202707324796972) (lf 1499315) (lf 1499315)) (node (lf 12765570287955625001034) (lf 1130500272888872972) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3162371) (lf 1044953870201716748) (lf 3162371) (lf 3162371))) (node (node (lf 100066162565254) (lf 11543429164) (lf 100066162565254) (lf 100066162565254)) (node (lf 11732417493144888000542) (lf 102260353269818) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 12986944727638820388896) (lf 137999849914406) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 7969903251635556663322) (lf 3277119) (lf 3277119))) (node (node (lf 10625756967207516225552) (lf 15301640278) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979639883) (lf 126450951569472) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 127553415331848) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359083) (lf 891803991053746214) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 85766202163211) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 8412724189696705167388) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 9150593986731289870426) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 7453160222693544607756) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 112157300195339) (lf 3288473613) (lf 3288473613)) (node (lf 11946721428) (lf 1008900881645305900) (lf 11946721428) (lf 11946721428)) (node (lf 6241869909) (lf 1130525562193559572) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 101165002522644) (lf 3244301) (lf 3244301))) (node (node (lf 8043618172539944263818) (lf 126456051843126) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1017928978064261315) (lf 8412670162993851039802) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 6778806307) (lf 1130514568956166192) (lf 6778806307) (lf 6778806307)) (node (lf 3457353) (lf 127555698163744) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 16643981418) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1008916274136924232) (lf 44535388921869) (lf 44535388921869)) (node (lf 893035) (lf 999889283538255880) (lf 893035) (lf 893035)) (node (lf 3252619) (lf 891809487940780080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 94565113888779) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 7527109346167288709164) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907479) (lf 137998105485324) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303956299961) (lf 1044925282898968588) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5570256915) (lf 7114244107) (lf 5570256915) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 9150422830154240180278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 1130496975293464602) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 6494001593950499291158) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 14227767360) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821735768159698950) (lf 981894675969933376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 1130534361642156102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391829) (lf 828759099465662500) (lf 3391829) (lf 3391829))) (node (node (lf 15369347237) (lf 8043600157037493141532) (lf 15369347237) (lf 15369347237)) (node (lf 129756131049612) (lf 9150539935839179931724) (lf 129756131049612) (lf 129756131049612)) (node (lf 909419) (lf 972874282441244680) (lf 909419) (lf 909419)) (node (lf 3539325) (lf 108863999754308) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548883) (lf 12483354682) (lf 15569911876) (lf 548883)) (node (lf 162730271342600) (lf 85769021030428) (lf 162730271342600) (lf 162730271342600)) (node (lf 16040845519) (lf 1026937269984608340) (lf 16040845519) (lf 16040845519)) (node (lf 202317522141232) (lf 118753162035208) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 7526974222789667537028) (lf 102261695397899) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 401453) (lf 900814489246040108) (lf 401453) (lf 401453)) (node (lf 136903762026697) (lf 16844980232) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056429) (lf 909828289194442764) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 10469687324) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 100062672371766) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926708908190) (lf 1130494776941264932) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408169) (lf 7453250302382673575962) (lf 3408169) (lf 3408169))) (node (node (lf 778271) (lf 123158993305676) (lf 778271) (lf 778271)) (node (lf 12101460469257547055112) (lf 136347495612480) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407143526599) (lf 76971182751752) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490145) (lf 8781442903887011250214) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597587) (lf 15301927012) (lf 1044957173836922968) (lf 1597587)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1035947767908483158) (lf 14295916739) (lf 14295916739)) (node (lf 2056403) (lf 666609715228344332) (lf 2056403) (lf 2056403))) (node (node (lf 1433739) (lf 918844284475113544) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 9150539918246993887276) (lf 12550856883) (lf 12550856883)) (node (lf 12765570287405265141786) (lf 999876090942701580) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 5682272796012252938260) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221944865) (lf 1035930175722225722) (lf 35738221944865) (lf 35738221944865)) (node (lf 141302345490593) (lf 1130525563401519142) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440961) (lf 8781650062872800903194) (lf 3440961) (lf 3440961))) (node (node (lf 1008894837821505680) (lf 123159932829786) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99740291233317385788735498) (lf 8265060189303468556360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542600) (lf 747685501624123400) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506539) (lf 8781623047872106397734) (lf 3506539) (lf 3506539)))) (node (node (node (lf 90169886736517) (lf 85767678558219) (lf 90169886736517) (lf 90169886736517)) (node (lf 130303739125901) (lf 8486529180390187106332) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330785941) (lf 1035947768177016922) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798679) (lf 6272586616372495335436) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 116554004594699) (lf 5435957257) (lf 5435957257)) (node (lf 30239992635415) (lf 1035922479409578028) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321741) (lf 1130493676490096662) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 7969885233938512265236) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 109963645616186) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 8265123232001670463546) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 1130525564072607792) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 972865486348484640) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 7379472334386467536924) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162629) (lf 981894677043822664) (lf 59928820162629) (lf 59928820162629)) (node (lf 893029) (lf 891803990382395400) (lf 893029) (lf 893029)) (node (lf 3449251) (lf 891809488611885104) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155211) (lf 100059853537291) (lf 1155211) (lf 1155211)) (node (lf 385067) (lf 8264979109117012951084) (lf 385067) (lf 385067)) (node (lf 1777753) (lf 16845283408) (lf 1777753) (lf 1777753)) (node (lf 141303956185305) (lf 8191102043237306908684) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161191059) (lf 1026940568519524363) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 100061330014262) (lf 16644513974) (lf 16644513974)) (node (lf 1826911) (lf 1130514567479771162) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 101165136642070) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 15301640256) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486430125394151096454) (lf 981896874993221696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757741858980) (lf 1130534361910591562) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359063) (lf 891802890871013412) (lf 3359063) (lf 3359063))) (node (node (lf 1368103) (lf 837755296893321244) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1117004865827684428) (lf 1695823) (lf 1695823)) (node (lf 909359) (lf 12348588040) (lf 909359) (lf 909359)) (node (lf 3441023) (lf 108863999836230) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 13422878792) (lf 972886377069412422) (lf 1138821)) (node (lf 58827831877675) (lf 7822338307344378200092) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448841) (lf 8412697198885266473044) (lf 5436448841) (lf 5436448841)) (node (lf 958547) (lf 127557845057544) (lf 958547) (lf 958547))) (node (node (lf 139275) (lf 112159514787904) (lf 139275) (lf 139275)) (node (lf 97318457409680) (lf 7822338316140471222316) (lf 97318457409680) (lf 97318457409680)) (node (lf 136354006204616) (lf 138004682096648) (lf 136354006204616) (lf 136354006204616)) (node (lf 1941725) (lf 7453376395475658784780) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (node (lf 4362559543) (lf 9150566945342316298294) (lf 4362559543) (lf 4362559543)) (node (lf 53332690051153) (lf 1130514568150859812) (lf 53332690051153) (lf 53332690051153)) (node (lf 3309867) (lf 1044928582373425178) (lf 3309867) (lf 3309867))) (node (node (lf 10671579287) (lf 14227783764) (lf 10671579287) (lf 10671579287)) (node (lf 15570903238) (lf 119853881704512) (lf 15570903238) (lf 15570903238)) (node (lf 135805189808295) (lf 81369229328392) (lf 135805189808295) (lf 135805189808295)) (node (lf 3424613) (lf 101166210482214) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 1106026) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 1008892084881113116) (lf 33538124898341) (lf 33538124898341)) (node (lf 981901281160872082) (lf 1035951066443415638) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1728691) (lf 7969660049559096819724) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 1026930672914726923) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 94565114232876) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 1130494775867523092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 6272586620770541846548) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 12214337590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 7822338323837052616762) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 1130512369530224682) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227973) (lf 6494001599448057430048) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 9150503904843137646664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 87966299193352) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408241) (lf 1044931881982099498) (lf 3408241) (lf 3408241)))) (node (node (node (lf 319495) (lf 85769020735499) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 819749694476828716) (lf 130303739076749) (lf 130303739076749)) (node (lf 120960574963860) (lf 9150612004428334268512) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712130743) (lf 7305604284502109274124) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 1035944469373550599) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 7527109351664846848054) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241755165) (lf 1130512368188047382) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 127553281589268) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 119859250413626) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681079912863791333380) (lf 8412724206189379584058) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 138001997414468) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 1044957170078826528) (lf 3457357) (lf 3457357))) (node (node (lf 8338730055520019054755) (lf 8043555121041219354652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947140) (lf 9150611991234194735176) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 127554489204744) (lf 7315693613) (lf 7315693613)) (node (lf 3187075) (lf 7969903263730184568880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 1008906378532012043) (lf 1155085) (lf 1155085)) (node (lf 909359) (lf 900814488306450476) (lf 909359) (lf 909359)) (node (lf 53332287348809) (lf 137998775795720) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153058410315186392) (lf 7305676342096147333132) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 4094124059) (lf 1035927976698970166) (lf 4094124059) (lf 4094124059)) (node (lf 53332690001951) (lf 1130534358689366042) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 1044957169407737878) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 112163608428616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1117004865827602496) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 127558247948382) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277145) (lf 1044943976207532068) (lf 3277145) (lf 3277145))) (node (node (lf 127005875298467) (lf 8264979100320919928860) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 7449927759) (lf 122058139484168) (lf 7449927759) (lf 7449927759)) (node (lf 1105931) (lf 127556906319946) (lf 1105931) (lf 1105931)))))) (node (node (node (node (node (lf 286725) (lf 11543830572) (lf 130857454469230) (lf 286725)) (node (lf 1035927981531652230) (lf 918820090991345692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 8486529206778466173004) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 118753161936904) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017453136398098442) (lf 918836583665713163) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 1008900880973955116) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 138000118136840) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 1044928581433901068) (lf 2056411) (lf 2056411))) (node (node (lf 10182981046450943836164) (lf 94568469331996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451504287914) (lf 7822338321638029361206) (lf 137451504287914) (lf 137451504287914)) (node (lf 6376054863) (lf 137999447261216) (lf 6376054863) (lf 6376054863)) (node (lf 3211553) (lf 6493992588950267789338) (lf 3211553) (lf 3211553))) (node (node (lf 270367) (lf 125357748158536) (lf 270367) (lf 270367)) (node (lf 44535120453641) (lf 1035944469373550656) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643239) (lf 666609712007053320) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473755) (lf 1044957170347261988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 1106006) (lf 8781623067663315697738) (lf 1204359)) (node (lf 102816082665643) (lf 8486421093999130017820) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 1008922871877861460) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 81605370723245044590002182) (lf 123154362794048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879678096) (lf 9150503889449974857772) (lf 11879678096) (lf 11879678096)) (node (lf 52232909905995) (lf 1130494775330652172) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014640652382) (lf 8191264172823892541452) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 819742003734659206) (lf 109962706092076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 483383) (lf 900822184887844922) (lf 483383) (lf 483383)) (node (lf 53332287299617) (lf 1130500274633703462) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 909811792090791962) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (node (lf 50032947060803) (lf 1035953265466703936) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266164902) (lf 891795194289242120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408231) (lf 891803990382641190) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 8486484144393913319452) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632900) (lf 8412724223781565628506) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 6124994649384040972300) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 981896878281670732) (lf 1187857) (lf 1187857)) (node (lf 12349489316) (lf 981879283881033772) (lf 12349489316) (lf 12349489316)) (node (lf 9224362949183415074970) (lf 81371712847892) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 747678907372978196) (lf 3326217) (lf 3326217))) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 918836585679126586) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 1130534359763107882) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 8191147090228696973344) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 136354743648356) (lf 3422904355) (lf 3422904355)) (node (lf 1679437) (lf 954873079279550536) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 891802890870751240) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3391859) (lf 972878686393663536) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4899086345) (lf 900814488306286603) (lf 4899086345) (lf 4899086345)) (node (lf 1062946280693858444) (lf 8412535047308448284716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641470487) (lf 1117018059967381604) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693419988264583256) (lf 6272613637970259607564) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812111379) (lf 125353386082390) (lf 1812111379) (lf 1812111379)) (node (lf 828762948696850582) (lf 8412553067204515938358) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853149) (lf 1130491477735243802) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 6272631657866327261206) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 136351925076026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 918844280247222336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13134604257418382180388) (lf 138001997496390) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260753) (lf 7969741127546529169444) (lf 3260753) (lf 3260753))) (node (node (lf 125905692565667) (lf 9150359765465805717532) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 8412670172889455689804) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307430383788) (lf 96761587040264) (lf 130307430383788) (lf 130307430383788)) (node (lf 3441021) (lf 8781623053369664536624) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286731) (lf 12214255627) (lf 127556905418820) (lf 286731)) (node (lf 3288653833) (lf 1008892084880932892) (lf 3288653833) (lf 3288653833)) (node (lf 16040714443) (lf 1117004865827848268) (lf 16040714443) (lf 16040714443)) (node (lf 202317522370640) (lf 999907975236206600) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 112711552835717) (lf 981886982677020730) (lf 112711552835717) (lf 112711552835717)) (node (lf 401455) (lf 1116987273641459756) (lf 401455) (lf 401455)) (node (lf 12691900407449987481672) (lf 108859503460360) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 761917) (lf 7453277316283856453644) (lf 761917) (lf 761917))) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 123160269373646) (lf 999887086058979360) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 828755800259641370) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 116561923440716) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 123151745466432) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805324288199) (lf 76970377445384) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375457) (lf 7305703377987562766374) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335435) (lf 15033171975) (lf 1071975465952673872) (lf 1335435)) (node (lf 837765199746654346) (lf 8043735265026314502172) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107619411) (lf 1035944469642133588) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 7114063883) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 8412670155297269645356) (lf 1532083) (lf 1532083)) (node (lf 12765570287955625000986) (lf 1130512367516958732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3187075) (lf 8781623033578455236620) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 119858310889516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575921) (lf 981886979388473402) (lf 4362575921) (lf 4362575921)) (node (lf 123710025212121) (lf 1130512369261789222) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 127553684242458) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954589) (lf 15435874390) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979607107) (lf 136347495776320) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835915977) (lf 765696601867108360) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391851) (lf 7969885243834116915238) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 85771235622940) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 8486511165991677591580) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400518164) (lf 8486529214475047567450) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974951) (lf 8781325796003048243212) (lf 974951) (lf 974951))) (node (node (lf 5435957261) (lf 112159515033676) (lf 5435957261) (lf 5435957261)) (node (lf 12349374612) (lf 9150593961442522431532) (lf 12349374612) (lf 12349374612)) (node (lf 6241869901) (lf 1130534358286712852) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 891794094777991188) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 12214681654) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 46734143692867) (lf 954865382698156090) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 96764875636784) (lf 7181492323) (lf 7181492323)) (node (lf 3490121) (lf 891800691847757856) (lf 3490121) (lf 3490121))) (node (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 51132458688581) (lf 1035937872303800392) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742821) (lf 127554354970632) (lf 7315742821) (lf 7315742821)) (node (lf 3375481) (lf 96762392510512) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 94567328989228) (lf 221195) (lf 221195)) (node (lf 401455) (lf 7822257251347178405932) (lf 401455) (lf 401455)) (node (lf 65426780905495) (lf 137999716098084) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456473) (lf 828753600296828940) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 900819985864589366) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832804045) (lf 1130500273828397082) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 704576) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007083520195) (lf 1008916274136809536) (lf 127007083520195) (lf 127007083520195)) (node (lf 129757943210210) (lf 138002265931850) (lf 129757943210210) (lf 129757943210210)) (node (lf 3424597) (lf 7305703376888051138596) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565637) (lf 8264961085922410414108) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097464460) (lf 981896874993303628) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 909415) (lf 999895880608120840) (lf 909415) (lf 909415)) (node (lf 3359103) (lf 111063023042628) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 12483387450) (lf 999917870841004100) (lf 548899)) (node (lf 162730942447624) (lf 7527172387765978988572) (lf 162730942447624) (lf 162730942447624)) (node (lf 1071978770998051014) (lf 116555346788436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 202317387923504) (lf 15569911816) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 7527046280383705464964) (lf 102263910383674) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 8043681230626878980140) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930377) (lf 138003205521416) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056413) (lf 101164465651724) (lf 2056413) (lf 2056413))) (node (node (lf 14295474325) (lf 119857237147676) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 8265123229802647207990) (lf 4362575901) (lf 4362575901)) (node (lf 123160269275294) (lf 1130496975964553252) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457321) (lf 765696604417376282) (lf 3457321) (lf 3457321))) (node (node (lf 10805829787) (lf 125358016593996) (lf 10805829787) (lf 10805829787)) (node (lf 128107668906183) (lf 1008926169741606976) (lf 128107668906183) (lf 128107668906183)) (node (lf 127008828350631) (lf 127552744161288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3514795) (lf 101166210383910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1071984269562069086) (lf 1597603)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 119853881704534) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 7305577262904345001996) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 954873077803057163) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 981879282807259180) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 1130525561656688652) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 675621312529612820) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 11543593004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187618913386528) (lf 102261695447098) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709890961569) (lf 138004279902246) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522881) (lf 6125057710773940551712) (lf 3522881) (lf 3522881))) (node (node (lf 123156108132508) (lf 125358956118106) (lf 123156108132508) (lf 123156108132508)) (node (lf 113813212455107) (lf 8412634141893413404744) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093896) (lf 792721498568917000) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539307) (lf 1044957170481479718) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 1105927) (lf 1105927)) (node (lf 97318390243469) (lf 1026906484061798428) (lf 97318390243469) (lf 97318390243469)) (node (lf 120960776315090) (lf 9150621008329054142554) (lf 120960776315090) (lf 120960776315090)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1008922871206674443) (lf 3288604689) (lf 3288604689)) (node (lf 3691307031) (lf 1116987273641803820) (lf 3691307031) (lf 3691307031)) (node (lf 6510321693) (lf 1130494776001740822) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 909808493958610964) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 112162668904506) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 8412697184591615311930) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 138004279984176) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 127554086895648) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 7527046286976412385308) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 893005) (lf 91264834125832) (lf 893005) (lf 893005)) (node (lf 3473785) (lf 7969885249331675054128) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1269899) (lf 100064886784054) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 8412553061706957799468) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 138003608412254) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185273) (lf 1044926382410612748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10403111059) (lf 1026940571136852058) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 981884780365217846) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 137999044706330) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 82468741349398) (lf 3244315) (lf 3244315))) (node (node (lf 720662262378037388) (lf 15435874368) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035937878814244998) (lf 1008918473160097856) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 129757943210148) (lf 138003608223824) (lf 129757943210148) (lf 129757943210148)) (node (lf 3408215) (lf 90165322743844) (lf 3408215) (lf 3408215))) (node (node (lf 6912598055) (lf 7527109337371195686940) (lf 6912598055) (lf 6912598055)) (node (lf 5436465227) (lf 8265123241897275113548) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 108863999754248) (lf 7449960551) (lf 7449960551)) (node (lf 3473791) (lf 972886383511928902) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 13422362635) (lf 127556637032518) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 918820091662532636) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510223437) (lf 981901274113589332) (lf 6510223437) (lf 6510223437)) (node (lf 974947) (lf 1071975465952673800) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 116553870213131) (lf 647185) (lf 647185)) (node (lf 11879694508) (lf 8043699245025388494892) (lf 11879694508) (lf 11879694508)) (node (lf 136354476007624) (lf 1130484879725854732) (lf 136354476007624) (lf 136354476007624)) (node (lf 140754267504860) (lf 7969885229540465754124) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10256632915856606773254) (lf 10469851164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362559535) (lf 8412724203990356328502) (lf 4362559535) (lf 4362559535)) (node (lf 53332690018385) (lf 137999715794980) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 8781415875692177211418) (lf 3375405) (lf 3375405))) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (node (lf 127557845983430) (lf 1117012562409111616) (lf 127557845983430) (lf 127557845983430)) (node (lf 9076870068535266394310) (lf 972858889278226440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3457381) (lf 972878685722574886) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 868363) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1026906483659030556) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 123152416637014) (lf 1744981) (lf 1744981)) (node (lf 1126035161941164210) (lf 8191020978444014092300) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433759) (lf 109960491778120) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 1116987273641639980) (lf 12416606373) (lf 12416606373)) (node (lf 120410684874907) (lf 1130496974890811412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 7453178241490100633620) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 109963377180726) (lf 102815008792731) (lf 102815008792731)) (node (lf 6644342851) (lf 8043699252721969889338) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564941984) (lf 1130514568553513002) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260741) (lf 828753601639006240) (lf 3260741) (lf 3260741))) (node (node (lf 2885984291) (lf 126458870415456) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 954873077937373256) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 58830516477995) (lf 972865486348091400) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441009) (lf 127555698245674) (lf 3441009) (lf 3441009)))) (node (node (node (lf 581639) (lf 837764092583575559) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 7527091331768779194412) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960776315028) (lf 1035951066711900256) (lf 120960776315028) (lf 120960776315028)) (node (lf 16577781943) (lf 7453178237092054122508) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 116555346771975) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 7822257256844736544822) (lf 135802102669479) (lf 135802102669479)) (node (lf 105180088500219139439820828) (lf 1130514567211335702) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3326223) (lf 1044953870738587668) (lf 3326223) (lf 3326223))) (node (node (lf 51129505521685) (lf 123157785346106) (lf 51129505521685) (lf 51129505521685)) (node (lf 97926681115941660810297348) (lf 1008908578226700346) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930162274341) (lf 138003205521476) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490125) (lf 1071984265401319456) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 8264916049926136627228) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 1035937872572366920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 1071947978161569800) (lf 7315497005) (lf 7315497005)) (node (lf 3219847) (lf 972874282441506864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217805837) (lf 100062672109579) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 918828887084367916) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769431) (lf 137999044263944) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315186360) (lf 7453250294686092181516) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 123154362876000) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 100062672191542) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338127) (lf 1130493677161185312) (lf 6510338127) (lf 6510338127)) (node (lf 3473693) (lf 1071984264730230806) (lf 3473693) (lf 3473693))) (node (node (lf 990879889489035404) (lf 116561655005256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535120453701) (lf 116554004594752) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012121219142) (lf 138004280361054) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342681) (lf 972867685371740196) (lf 3342681) (lf 3342681))) (node (node (lf 127005875364007) (lf 8412553052910864777244) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 8412724216084984234060) (lf 5302214727) (lf 5302214727)) (node (lf 16040902862) (lf 15570763784) (lf 16040902862) (lf 16040902862)) (node (lf 136348502523915) (lf 118759604551760) (lf 136348502523915) (lf 136348502523915)))))))
set_option maxRecDepth 524288 in
private def p32531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c38880a703f615e42fc86092391328606380c9230e32828e4d0c71b05471e074818b00e20c0c16b8137234a440c37b471d8f1a1c7268cc6891a3234ec875c07921d51b760e086dd065a0c0c35291b919f91b76395872f0f9a1e3438786dd03f6029c2bc840920d2431a8e1d1c319f946ae0e691aaa38b01840d08128a3870c0c6a3473d8f9a1cf28e0c7310e9546fe13480df054946f603a8689049a08ba8ddc3f5227e34e48dcc2830c09448e89180a6a36f1b5c053506b814e109483586d4a36b00fc02c80d102aa01a43718104a36703440648d0122be329a8d8c0e701ca33ac8678cd6a35f0c0c69d51ad80f246028d5c68900f2092c11851a980b203240408069234f1b0c36651a581d2047a8d1c303043d4686265842f09ee12ba8cfc0e1219e18dc315918d05e14676038821ea33703848c651718c8245c20a6c0770d2e1a1c3448281053a02b406f814d23334304078817ea32f0c548cac293066d46063449180a327016406881850352047c8818708a3231da4369c7310da5463e38e86d18f1a1b428c6c2810549462e674918981be095e12b829ca25701d406f82572255460e3449182a30f095c153518583be0b328c1c965064225e28c0c1d3050a08ca8bad0cf22e945fe67186a519c945f61408200a2f719948bcc6910fa21f943f147178f861c5a8bbc387219b029c8668068a2eb03040cf8ce30d4a45ce3028ce4a2d32bfc8b446bd8d7a1dca8b8c6470cc945be3f987838fca1e0a8b6c9b90a0626c23e9c7d50fa5458e36e80a68edb1f943b64aff8d122bfc8b151698d1245a28b5c68914f60c84546516995fe2cda8b3ccfd22cb1a9467c4aff864e0c8457f5163864a2baa8b0c0770d1208c41178033017e43028afc19721e1433e0ce90cea2bb01dc343868901e205bc0a750f781ba43da371c6e30fbe1b028adcced0b7a33d2289c51318fd456620a8604a27b1014200913ca2af084468a50c9815a02cc8645155858a31ea87ed0fd0bfb017436d8711014e17f40fd51538d0e34fc8468d3ca2a307042be81faa29f1f34387514d823e33628a5c0d3019a31e28a4c20b041e320a8a3c7090d871f34361514580c204b28a1c6871926423464851418b7a34c289fc6870806101c89ecd31211a34ba89dc05b014e440409251398d0e11ac28c8d34a26f036c053513581ae034c64051339a6215f46b251318fbe1b2a82ec6290d2241743e2512fa08e1e62896cd67224e35da895c051012544a63ef8718a24f104488a51258306055c053808322471b543ee86c8a2431a242f68b64a23f100c2038d648d731d2c05386b90dbd447636c80a6a2371f343a2511980ba017c6975117868211ac1b651158d0e1462889c033046544468788d04a21f1a1c2018407221b35348468d4aa19f01dc867510ba11a35a2884c6ed023d441e07490fea20b440405350ffa1fe029a881c7cd0dd9440637687cd0db143fe36d90fda112047a87dc60b192943e6037807119d943de03a8173219143d63ee86eaa19b433435f46f98f721be2879c18b023d43c60b690e2a1df083c6ac50ed8fbe1bd2875c1cd046543a61e38687211a35b46b18d7b06760dfc3578d830e83103428c46b58fba1d02357c3f900be063c05386d50db21abc35a87610e8a109427b8366a1cf1c140d550e581ae06a405390cd0e09438e344868721c301dc0a650cba196055c03a8cb8a1bf083c69c412781de049a86ec6ef0f721c4286dc6eb0fba1afa86cc7df0dc541ee03d907a8d6f1adc38950d78fe643563f287aea1a71c4c05386b70db9433e3448687219d434603b90cf81ee0542866c7dd0da9432e0a9815502ae333c65c90c9809e024a863c687080a1004862cd6d211a35d2861c1cb04011f0630886bb8d761f02860c6890d0e42fe03b8150a17b104428c50bb89de115a85cc1d503ae18fa85bc5af0cf91af635e87d8a16b0ab416450b38cba0bcc34050a9855a040c85450b183a200e2857c1cd00a207ca856c5290eda1f943c850ab89ca1a7a854c2f305911f263e486288edf1f543b750a781fa18fa852c05303e5428e3b587818fe21e023bac7f10ee94286344830906160aec116509f83b60a1c116509d850a08b284dc4ef213317841f4509789261aa433e47ef8d4e183c3f787f10f75425633190938a521e4e3e987d50f2542462b7869d08ad423e32284790852111a833c34320cd423603d840b06860f12186c6890619422e0328372a1131ee4377508786ea42162c2858f0c7d420e15782c6a10302dc05e8038a0ff1a443ce87d50fcd07460e781d10c7d41f6032840b06e541ee20683c4a0f303d421e507789d60fba83ac65b0d0541ce077811a837713ac1f941b7837602b40db5071892e1a12837c5e50d3d41b607082a4a0d71f743b050698506181a833c07b08160ef2289cc9309523262287c5130182143a832c1f103d200e2831c4f30d3d418626783ab0ba2417e25686910f0241763f887e0a0b70a1c117505983a608aa82bc5d10756171282ac6410cca158c829c7d10f371f943cd50518d221c943e187e8a09f1794826c4eb0d3d412e26783ab0965412626584aea08f1fc43f7504581fe052a821c6390c5e16942cf82890401199e320864d0ccd410621a8437007140fe2ec82970c2d40f626584f7085e12b281dc2970bb20912331c6410cc540e620e84211809) (ReplayFast.packedGroup 6 0x3552673c19b015a02fc10782a51a09333667c819b19cd32f616b91db06422b86344850315c12bfe1928ae08e230c948ed431f817e030418f91e88bf31a1c3448af7064e2cba18fc1a31a02066c3528d348347068c38885f883471c440d2811d0646068c18f8181017e016467580e9234a2bfc8c986ed194e054c0aa87cd197a1cac8648ccd1a4a09d4181832c8e23069408e83230346034405f805905ae33ac57f8ca71a22054c0aa8cbd219233343888cbd1a561a5416282609a2b030405f8604999b46f41288ccc9a232bfc653832319d603440c080bf01661a2438383031a4a08cc8de81cd199b455c6934aff864633ac037831f01a2060405f80b30d12055c0d487070e160c0c3dc8d250d9e08bc11a803d01011c460378181018202fc8de912b1a4a345413a8303037e1c1c0aa8cbd219208d410f86050e3234e43ef913f236d1c1e074806f026e1a1c37a87df0e0e06ac375c51b0a1d0c7e19280d10646060405680bf00b20c7c2fc8ceb00de469437586ef0fba1ee436486db0e22029c6668d1500820844693829d237e08d457f8ca6999b0c8c675806f01a202b405f828d1a4e44ac14e8ca7046a00f457f4711866646ec69345f9864602b405f820f0bf20a9467745f98302083c068805900de469437787b90db61c448e6820d0bf1328e2bc860895ff055c04046f79a8e46ac69145f98302030405f8d19038209cc05381fb221e15e43048d58863f0694191869702f60c7c2fc806f0d2e0694191817b00b206042fc91a5041a083c37687cd0dee03a40a980bf026e2bfc68c821b235d2bfe05f91bd2312471c68b45f9864602fc107820d231633ba18fc32302a6034408e818100b21a1c675806f01d2469437586ef0dda1f743dc87cd0d7e1b6c37b813702720c7c698908d1a5e34cc6968387008601a218fc06f030218dc31582f115fe0c7c1d680a68647060406080bf01661a1c31b862b0d12433c0cf81970bf245d41918ca305e246cc69a8d0123ca47446929161046608d40198037029e0f140a98d3100e6333419991db1a4e475c8de87b9194e1b3c0404ccda3ca46cc0d491930e1646c43dc8cbd0d9e45740408ca6994745d40cb819f018202fc8d68ccd197635ac6514cbb8d2e1a4c03880731a06454c235853f1a82148c4724ca3a35a0c8c8ba81970302016465d8d0301a2344405386d919461f3400291089a2346b406080bf04fa18146a34ca3a2ea065c8d68d0301a233341918181015a02fc05980590d0e1a2436a86d90fba1f3436487050dda047c8e480e30666053c69d8153053a328c11a8080997747bc19191750302016465d80051a2132ee8f7832322ea060405980590d0e1a2465d814f01c6344608f86ef0f721b6c6884cbb832e47ac8e791eb04ea054c666832322ea065c0c08059014e1b5436c8ca30fba1f3489e87050dda08ec0918cbb1a0947ae0a98ccd030201648f591ef1a22328e1919175032e060402c86d50db21f743e687050dda047c09180e5194632ee27d81aa9947328c8ae8cbaa3df065c8f6c0d101aa34328f5c153032e44f411a814ca27b03240c0805901021b2c3ef86d71a2309d40534ccda35a0c8c8ba8197033e060405680bf0166016434386891a22350c068807104ea44f405386d50db21f743e686c90e0a1bb48e4811f0666038c00280e51aaa053c666829d02a6457411a8081196d44f60cf80c1017e1a1c89e8d73211a35a420386051b0544f606080bf07fe100c6b48d831aff166c30443238646067c16885f91a6a46b46a19183018202fc05c80b30d0e08046bf803723be0f146c18d458b7a35ca191c5f9032e060406080bf0166016434386891a8a46cc680913d23ca47446929161046608d40198037039a053c1e28d1502a634c403983230fbe1b2c0408ca7237a084469343238dae1c1c0538323035147462fc913d2366460c0c080c1017e01640388275014e1b643e6874523a234c42de91e98c0a34e28f2c03d007e329c8ae8cbca3a317e489e9175018202cc02c8687211a0f14697833908d60d9c1c18d2ca27b1a1c89e4d45818202fc6a28d6b881218148634d459ad61d143e686d9235a065c0c0805923a2340c06891e51a8a01cc8ef80a723cf09f46a351d19ad61d143e686d92306065c0c080c1017e01640388275014e03448f285bd23a135ae6b591e5a35a0b440cb8181018202fc05c80b300b21a1c3448201006600dc0a783c502a6342c69f80d100e209d405386d50fba1c1419281a89ad746b41689175230602fc05c80591ad616f41038d450af2164c88b8d3ca18702fc05c90c29ad70b448ba80bf017201641038579222e35ac6b685931b0935ae2cd91df1ad5478e1c18368a3c315e410151df818202fc2c686088bf345d40cb91cd0bf2473e06891351a0917e68e691cf219e18dc31581f505e2460c0cb819f0302030405f8059041e08346aa8d051a3217e43dc86ef0e16475c8ed91c8a3bb102486351db8d0e1a241908ae2a3b3342c8468d08a3af1c2c3778181016601643438689023e048c07184f7029e054c0d551d58d4a351a8e9c7b90e5933fe68191ab19fd095e05680bf01a2032467f8257194547463028d12a393060405980590d0e1a2408f81a901c647228e7c2d722e9473605680bf0549472e1938880a2eb02fc8ba51c982a6053a8c3c2d719b517e613981c100e2)) (q (ReplayFast.packedGroup 6 0x43a603d806f023a1a1c3448d47046600dc87483c2a393009425486a51ae9009601291c923b246c28e4c02523924766141828923af35541078d34a393472430251cf87ee01641a091cea3a301648e7c38706d147260128d731aee00942098d69070e0d0405b83f701aa01bc02c818d0e5a350c13a80a70db21f343a28369238f15e4300472d8d1246043964cad81a6032465651bf9a7646ee1078d24a2a708e482e4025804a0a241418269018602d42548687199a42341e083c5078e0ce48a991a59a66462e1078d50a2a71abc6979109841e352a666cd4d0133083c6984025a362333413a918b0952063c012806f00b244246b780e901aa0fec05386d50dae1b643ee87df0f9a1d8437a87190e8a04dc3028d6f07f6035405b80bd0162104c6b2838722ea026410f4ccd89521a1c666915300f6103c01583c4a3170184012915304ea46c4302806f095235bc06a818f00b20fec05386d90f9a1d1436b87df0e321bd436a87dd0ec2018408e80b70162104c6b2838722ea087c04c813701c604a28bac059037a005c0e0836923c234c204cc1530d2e1a5411a917507d202628bacd6f07f632c403f84f90849454e2548ccd2366462c8a94ccd8d1234fc03c918122e900968dd84a90d0e1a2418191a50052009401580bb017a08cc66651bb8d120c0c6a1807923020a1c396c2330e5a34d28d8c40f0c094696254868906064694863807923020a1c11981cd236246ce3448079050e08cc01b8687081e0f128d8d1731a614696181918aa3270a1c302518b8952047434b86870d2a1a248bf807b081e0f041e283c7006e0ce41f9918b0d5e350414382328d5f01bc06a83870d5d462e344826904de031411980df1a7545fe3448d3f00f246041439175846634c40e69173841a347288fcd8308d6339208ecd15223e066c08e80d522b735ec3528d76a27f34646ba513d88d62d4a88fd1ed0239442e67280e9060604f26a2c6a51a891b7e36f80a69a331a946b94c7789a20c0c2de84a909560c8c1118225076631dc35083191a31442667184a919bd432e6b686a51ad1431634390c4a18f454c2548d429a2f43e468b813d01d245fa68bd1c30606345a6b5cd171a8d35866818155197d356e1c380689aaf0f1c2124d2d80b2048208ed1cd0239348e05680bf0539348601082029a3307240e385df20b934468c1915b19f934262de83b49a0f09d48f34d0585a20802666c3c51a7d17f63618764823b17f406080bf023a443c3028d588e0f0c6482e432384ea0c0c00a8017027a0ebc112411d864604748d690f90bfa34ec13a818100b2029c6ab86d90f9a1bb419185fd19de04748d68d3b0606060402c869523be35646668d050d4a35540d08cdb01d2047c38382d102a605540ab8cc1195a430c13090c8999b066c650c6a51aa917f606080bf0c0a04748d6826f199a0c8c87c8181018202cc02c86870bfa33f468991c30332066c6728d8301d2431c05386d70db21f7c3e686f50e8a04f42548d75211a0f146b6833908d60d9c1c18d628bfb0164191811d199a46b413790f90302460c68c85bd0bfa029c36c87cd0e8a17f406080b300b21a1c35285f71942066c685908d078a342419c83690706341a650c0c1016601643438d73211a0f146b48339194117f634385fd0812344268ccd030336345e3528d429a23101c0cd8cd29a0342346b94cff88d644ea666c299023a030405f8605052a46b413783230d2a1a2467f8cfd1a8e333413081cb023a46b419191c319fa060405f80b900b208046ad82d105ba0cb4672872b01d21f348844cff8bda460a674d11f1ada0ffc6ba4ce78daa029a666c333060629aa08ec0c1017e181408e4ae19aae162c6a5425786062d5208ec11d034709f413c8d38823b095c08e8199034602fc059868915c234e46898d83199a351c11981cd041a348a666c32319fa01bc0c08059218e029c36b87df0e321bd406080ad01661a1c18181c1043e08d48658137027600542548d75211a0f046b683c71ac60e0c3578d7a95c3095c0d183230d0e1a9469a8cf915c2350c1818ccd0806101c669d10b1ae533365708d4303820c8c67c806f0302030405980590d0e029c36b86d90fbe1f3438c8745044a16f46b9908d078a35a419c857d1943478c6b04ae1817e02cc34482330e5b07341068d208e27083468c46dd99d6083c677431f8b7a2d6a12bc11d033247b208ec11d018202fc8b9811d03461a9467141a3823a0c8c31b862b0d1206841788cd119ae083c1068cdb19aa46ac66c83031a2a33940d181f90bee2baa0d1c11d0342335c1078cdb1a2a0c8c668820d19aa46ac66c8303034601bc13c819b19a603440c0805904ae339434386330c561a241128b650e3216a43ef908d0dae337c20180a684af068408e8d150bda33920d1c0bf01661a240de81c10466336208ec6370c5604740d1831f0e260bc412b45fd8d0e100c20391d884af0b5c13c83230302030402c820f041a095c6668cef19d246ac65088750dba33b212bc20d041e0b5c13c8181018202fc02c806f15c2341412b8cff03820c0c196872b0e5a1f343dc870f0bfa07ec6518d1295c30b5c0cd8d0115c217e409a84f913d206bc57c4ae18d0e1a245708ae2997b045c22e47c78fca1f1c3144713863e068c08e86370c560bc465e8ce71a011b4636887129a0302b405f820f054a) (ReplayFast.packedGroup 6 0x46f41178367194e08d43a583cd0da64762909c0590dae1b643ef87cd0dea1d149058366a423103c06183f9241f1b5c36c87df0f9a1bd43a2920b238e4742906c0bd1ac304a40c680c3016e01bc344803301c603bc119813d02720c0c6b0520b831a00940378015068204f4181917ea413029c8808120a40f029c36a86d90fba1f3435f8745240b01a40048366a4071a1c900c07b078947fe1078d2ea3fb083c6994b458db21f343a291cf0afa182c6934b3b968e17dc5a24133807a0f3404186cb0fbe1d8c3754025804a047409980d5167647ba8fdc2d70b7a2baa8f7c4f52259357e2088d669677009409980d101920354659807501a635448fb8303018e047434386330c561a241b091ef0a2a47e48dc8d7b0b52343469985330afa357c1cd8b3aa3f3018c14080c4a3df009420691eea3ef32cc8de8d40a3df04cc06a80c901a6027c012805921de35bc6a88cb3068246f46a081c90fbe1d0c03385ef06d1072637a87190ea607228bac3fd23e2431288ac40d237246926afc3890706357a099c687004a04743a081329aff0e342124d1d80f61a1c1e2802b07821a5414080c501be06ea099c025023a1a1c09983f50a3131c61448d7e8d430ccc59b44aba28e06b2099c13304ea0634012806f023a016434380a70dae1f7c37a87190ea612ac35081c9217a3592350c4ab0d4131be14086048d431a1c012811d0d421462636c5ff15c3083c57046a1882210546b644ab804a047434384ab0a3115ee1c38d6e895704cc13a806f031a016405386d70fbe1bd438c87531a3a07242bd80630db21f343a28303018635bc1c39175043e08d4111860b1a99088e05880c3054107261818275031a01bc34484ab094a0c8c2de83b3044a225c11183c70bbe004c0df81c9038e08d4350813702a60c6403f905d18da31bc028809a8af734742f48361026609d4037818d00b2029c36b87df0ea61c6437a83030c6618ac2d4857b16cb44cc890457b8bd218ac1b086330b520c0c13a818d00de1a2425584a5064616f41d9822516ca088c2ef8013038207240e3857b026e31c43834d1d804a445468e8d751a4310548f84d1d804a04743438d1d1a41445688a91ef19991ebe3d787e523eb1fcc3535115804a47d41408d2122b235d2690c063026609d4037818d00b2029c36c87cd0e8a1b5c3ef87190daa1f743b08303004a04743438689222a473c3758579078e0eac1e68d21112e088c28c82350162105404b8cb8a3eb00948f788911ae947be099827500de063402c80a70dae1f7c38c86d50fba1d841818025222a047434386eb0756089428c81c1082a34e288ac11d0d0e1464877c4151af51bae34383870dd61092099c02502661a1c08e87408267009408e91ef0266449c6744133a1de09f40c6802500de047402c8687014e1b643e68745026646b469f8ca523e9442608e9114994b46b46a085ef239d04ce877827d031a00948f98133194a0094884918b823a1a1c85e8d2ea213047434390bd2211329613e818d199a01bc08e8687074e349c6528d1d81861462652c0790d1208cc0e69156874f016405386d90f9a1d142be91cf231504ce03c806f00b2029c012811d0d1209fc8d591bd045e08cc11a81bd0266449c6b286d70fbe1ac436a87dd0d9201bc02c8d1b195e01041d3413380de016405386d70fbe1ac436a87dd0d923294020820d1a62329c1a08132994b1b5c3ef86b10daa1f74364806f00b234746528341007a04ce0998080a3e709f4037818d00b2029c36c87cd0e8a04743438d3f1a4a47cc8fad0bd1a7947ce2be91cf1a8143be01291ef1a8e01e48c08d3921de1bde6a38079230234e410686f6a3df10548f791f1851218128f7c4151122464c8df51eda3da35941fb8d66a3db0ffc1fc8d6e98ef09bc13c8d26912310548dc46af85ae44ea012c0250d5e31dc8f6812da3de01bc0c683031b0604b46aa860b1aed04b6343908d1b0635a4203827700b2029c36c87cd0e8a1c3c09680630dae1f7c38c82811aee22448e88579040606f42fb8224912309dc00b85ed044904b66c182771ad2047402c86330c561a2469a85a9038215f40fd889105a20b5c0968ce2a3db1abc63b8d4300f6460469a91ed00f609fc3964c778d5e31dc8f7c0d51aed47ae2be8b64a37b09fc8de4c778d5e35cc01286af1b06100c0378059031a09f405386d70fbe1bd438c875323d646b46a185bd060631dc1128013026d47ae01286af1b06100c037818d00b209f405386d70fbe1c6469a91eb1a8616f418181c1044947ae3578d35004a360c201806f031a016413e80a723d647b61078d54a3d701e436b87df0d621b543ee86c90d5e01bc02c868904fe46f41178233196e08d40de803d074f476404083a7026704cc00c51e98bd6479e1c3807b00b21a1c8e8836b067213dc8edcd570785472605882a4a18f1a946bd46af804a4724357818f00de1a9486350e981be0fca863d0c701aa35ea863c27523ba016405386d50db21f743e687610e8a1a1c8468d6d23ba35ec02c838700f61a1c28184f906ce109419c83c707851abe8e4807b0d0e43a4061826907820f141e3833923b646b486386af1a81476e87491db04fe00948f1c6a523c343bc69c51db804a4752874c02523b643a48d691d4a3b7034c06480d51a8235448de8cb2a1d300940d191c90d4a43a28ecc03d0109))) (q (q (ReplayFast.packedGroup 6 0x1c645ac8ca5860631d6012806f027a004c14a821e96cb1a1c34491af194a35625accd3b168b182c6a3412d831a04b237bcd5508d6336a096c40f018601bc02c86f7081e1c4c8d680c3001201bc02c8d3b04de04b2389c18d001231d40d18713043601bc02c80a706c218ac31985a9004a33545ac820f1a6a34e42068303168a2d925acc3610c5618cc2d486870d12349c8d78d590afa2d6266ac00923c51c4e00480c318ea1c4c30591e098eb002420a8c75031e475a389c7131a4d31d620780c30e0f0024037805918ee04b237bc275025b483c0534009823a00248d68281025a0fd412b86f70c0a4774012811d23de0c7a37bc25707ea0ffc20286871aee35bc68e851484af0fd434383f907fa0fdc65790c50a2a31c468e8d64825b0634096825700120a048d680250dee18148638d328def357c37b87070d4a0c7a383cd7b0def104c6b3412d80120a048d6806f00b204b43028d07014e3464004828104ae04b430290c6825b095c00491ad00de01643838c6f1a0e029c36b87df0ea6095c6378009235a009403786f7025a10348778d091add31be20a8d768e0f095c00491ad004a01643838257218d1c1e03786870d12103c6b78c751a820d0413a8303014e2d6c36b85bb0b7e1a8c3ef86f50e321d4c09e87070275095e0c68cd5001231bc12b91f11a6746b4012811d0d0e346e28c831f8d0e1a246b48d431b064234181831f1ae531be66a8009235a01bc02c825718de341c0538d198dae1f7c3a98009235a04743438519025b00940378d831a8604b46848d7284af346466a8009050246b4031802502620474343868904ae0384062888f0d4a470a12bc4f50d4a095a68cccd518df31bc0044d098682342268bcc4b09f630da680c6870d122d5427d8b52994b17b45ad46f7a35a350c20686d90f9a1d148d686f7194a34fa383c3b109ba004c07680eb0e0e087a66ac0b1231a002265bc6d90f9a1d1436b87df0dea482c8e84009823a1a1c00483f50a321a1c65b91dd1b06101c2018d01219532de1fa91b8801332dc0049109004a1a1c319862b082210548778d5f19aa34ca65bc009196e46e48ad4cb78012456c061818d00120094037811d00b2103c2098d6f1aee34cc6b38279014e1b5c36c87df0f9a1bd43a291c7222e3384836920c876b1f7c3a9400980120fd41fc83fd07ee46e486240098012047434383b50a311bae03c827f01891b4e03d83c0876b0634004802500de01642088415081a068c05386d50dae1f743ef87610ea60ed46978d311a720d048ed86ea876b01bc0c68059014e1b5c3ef87530e321bd431584150c6610442d4840d017a00941da8d651a2e1b4c1d843b580de063402c80a70dae1f7c37a8025023a1a1c34483b5060604f45ac80e301d215f40948ce4876b01bc0c68059014e1b643e687450dee47cc2be91ab239e45ca004c3b5001232be34383fb07ee334a004c009076a46e40d190cb1aba1a1c846806f031a016405386d70fbe1d4c0128caf1a3632dc68c818d00de009436b87df0dea0c0c09e80e300ca0474094910a9a370df4032806f031a016405386d90f9a1c3c36b87df0dea009419c8015002e0dd46b0813c995f1a1c84686d70fbe1d4c37a818d004a01bc6578d63060604ec0a98d19023a346c12b4d638d0e423465bc6d70fbe1d4c012806f196e1bda68dc0e103651cb607081b480130fd41da802500de0164343818d0012068c05386d70fbe1d4c865908d1a361cb465b8d199a12346265bc6a51ae6350c1d891bd079a32da396c3b500b2009400483f500de06340d180a721961b5c3ef86f51aba1cb41be86d90f9a1c3c05e8339002a005c09e83771ac315e419381fa9a371b5c3ef87190dea063403790c50dee0c8c68d4d5d9a6a1a9469c472d8d0e423436b87df0ea632bc3968d1b8dae1f7c3a983f5004a01bc6b190c48e5b0fd406180b7004a01bc352872d1ae634246a14caf8daa1f7435f8d60801306341fa80c3016e01bc344840f082635946978279014e1b5436b87dd0fbe1b2437a87190ea6345c1d88009064634f48de822f195e08d40424d1787923572369c18d00de0c8c69e820d2356346a1dac6d32372068c1fc802500de04c408e80590d0e063405386d70fbe1bd41da80e1227e01ec1e2802b006a031413f81291a2d44fe36c87cd0e8a1b5c3ef875306c20fe4012806f227e47448bf91330afa0ec48edcd09079a34948de8ca6a2ff0fe4012913f0dae1f7c3a9806f1aea358e1d883c91ac544fe1a0913e876b0fe48dc86d90f9a1d1436b87df0ea61b543ee86bf0d0e095c1da807b078a0ce42f791d0876b0e1c1fc8361004a01bc6b091d1226617ac1da42578d261a5c29f80250d0e1a246c18d130dee148c12b4d6180b245fa66ac5a90afa17b462a46d3870e0fe41b0806f023a01640c686d30346105c05386d50dae1f743ef87610dea484466a8d61017a02dc34381290e9600d428d91da9ac302f4012811d1ac13356037818d00b2029c36b87df0dea030c05b80250262345c39691ab08d633541068cd6a4231b643e687450daa1f7435f838707f2481602c9204a2ff002403446d3831a030c05e80b707f201bc08e80590d121b4c90880a704ea09e469a8d2508d608cc66b803302511d2e05881b88da7103c0c680c3016e0e1c1fc806f00b21a2490980a704ea09e48bf8d250682) (ReplayFast.packedGroup 6 0xcc11980e3219e460c194840d063e2d160c88ce519be105e2de8cd8863f341c06a83f52306016420b8b4500e2029c36c87cd0dda0c7c02c857d19ca2d4e16b811e882f03541fa80c3016e01640128d751a62223c5a98cde8653433c31583610c6616a434480c3016e1a1c08e8151006608cc68380e3006a438c0a9838701aa0fd4004918300b21ae420b83c3078e31bc1948d6b00e2029c36a87dd0d921d84212851b0a46340410e808718e617ac63acd1321e232e2639c68709f630d2637c0090d72341c02c8d831a8634d46718b5380e2070416b90fc8653341c1c380d5230601641948b4500e2029c36a86d90fba1f343b08745084a47a427b8ce50d5e34e25a2cd470afa3492194cd0701aa01648ea807106511c4600491668653029c36a86d90fba1f343b0874523cd095e141860504ae0ebc004811d0d0e1a2405b83f5081e105435c8711168a33dc6378d6f219e05440398ce101c611ac5a9832918e51c4600484150d72104c1fa80bd016e0ebc141811d00b21a1c344871119e601c413a90cf02a2029c66e80e30db21f34376811f19420b5c6974b458012105435c840f07ea02dc12b83af050604743438689168a223c67a8d7300e209d4867815119be038c2358b5318e70c9c89d4b45968a46b400484150d720fd405e80b7075e0a0c08e80590d0e1a2463990cf02a200cc07182030af2473c012874704ea1ee46a18cd90dde2d62639cb45235a002420a86b907ea0ebc1418ced04ea0c8a5a2c009082a1ae420783f5016e0ebc141811d0d0e1a246398d31111e33d46b9827900e22d12639c009082a1ae41fa80b705060474343868918e60544019823318ea09d413c8d2498eb0ebc141832298e7002420a86b907ea0ebc1418ceb04f20c8a5b2c07721c6054401380f118ea031212bc283075e095c30243af8012047406880c901aa343465990f119ed095e00484150d72104c20783f5017a02dc12b827500e20a0c08e80590d0e1a2405386d90f9a1bb41d78ca118e633dc63790cf02a22d946704ca18012047402c86870d1233cc867815119ba00cc071811f05a245f2639c009023a01643438689064633d46b990cf02a2337c5b2c0e316b311ac09043af84ae01c413a8009082a1ae41fa8059014e1b5c3ef86b10826103c05b8283075e2d945ac8d6e875f01c40049183023a0164343868919e634bc6b2815103820ebc07180f1003200fc6614b658012105435c840f07ea02dc08e86870d120c8c67a8d731a622d16867815119be038c16b8cfe84af0a0c004811d0d2e1a1c3448b65168a46b46a08ced04ae01dc871815101e231cc8fc8c7581be03840bf4c73801233b48678cd90d0e1a2403b811d02a203c465f803f2306016420784150826223c6a18711075e0e1c235806906ce31b635a86be968b46e45b28283001202dc207841508262d14388888f0d7209e45ac4b65819203548fb4b5980e60fd4141800900b2029c36c87cd0e8a0c8c67b8c6f238e433c88b8ce08e23002408e86870d1233cc3888d3c968b002408e86870d1233ac3888d24911f002408e86870d1233d469f8711a226054235cc191032a338c8678cf88647471c012c05900e61ae48e740098012035406480d31aa247dc18180250d0e1a244ae400980120c8a075c333165d002600480eb023a1a1c3888d67211a35bc200912c8e2300241fa91f101d60ffc2028d6f222a35da2fcc7110bf1222e3438cd28e0f351c03c918121bd0c8e00480eb0d0e35ec20384031ace42346b7413ba21e3562096d08d0b510026096800901d6009418186890d0e2d6c2f68d7a825b04b48d680eb1a810026075818d00de0164004812d04de029c36b87df0e321bd419180eb004a01bc34386890606223c09e813b0026039c0a9821f046a08ec11b8cc91966347c8f880530162024a191d1ad1a810c7e8a08d38825b002407591fc801303ac0048d5081d7002408e80eb07ea0fe41fb8caf22ea03b489383f923fd03b6343910c81d703ac0968025023a1a1c18f8323235a03b43528d1a81db03ac19191ad1a0e01bc02c80ed031a029c36b87df0e321bd40988706864703b409683230d4a083c8c58d34864703ac86f80ec863f03b4075888b235a341c0c6806f00b2029c36b87df0e321bd48d680eb025a0094098832308220c7a445c0ed025a03ac1918411041e357218fc31f0d4a1c1e6a391c318e90c8e3058d6c81db0024075812d1a9635640769109194103b60048411194103ae096802500de016434386890e0e222c8d691f104de10542078413031a31cc6b28d691a7a029c18186d716b61f7c2dd85bf0d461bd438c8753064604f41d8801301da03ac1e59153043d222e0c6806f00b204b4383826f014e1b5c3ef87190dea329409687071116181414391ba9117104c8ff47078012352c2098c7118da349a096c18d0e0e04b48d68d0700de016405386d70fbe1c6437a802500122d946528b44825b0024383812d023a1a1c28c87130c16437a389cca11ab11c1e09691f1031a01bc02c870704ea029c36b87df0dea1c64652806f00b2002413a80a70dae1f7c37a821b004a04743438689235e222c09e80e301d204a466d4707801231dc383812d00de016405391bb23660a1c6518cb68e0f002469d91b3050e1c1a096c18d004a002438991ad025a2d94683806f00b2029c36b87df0dea)) (q (ReplayFast.packedGroup 6 0x47ec64e43238d460bec18083c0863f04ec0998d1100121a1c319862b0d1232146498c9d060616f45ad8513224e16a48f58c90826704cc8dc42578012320406c8c948277002464341338162047614182a481db041404cc7b90dcd002612b8009023a1a1c04c80ed00c646b4659813302761d0435c413b8d0e423403d83a300120474344813b218a33cc0a88035078a1034445413b8d0e01ec08e80590d120c7c09d81510d6200d407180f1078a0fd4206871306460ca4053807100da33646a18ca921e232ea194c0590db21f34376860b19c22d646bb432380b2351c6678d7b00e200fc8bb413b8012047402c868719de334487c8cfd01a6101c05386d90f9a1d1409d9203067233c41c1836708d6146467c431f823a433c09d9203006a04a2099c40f23e103b612b8687013242341d1813323fe03b2099c257013204cc343807b023a1a241948151006a0f1418f840d22b504ee20687108267002408e840f240600d486086dc8133460c1918099235a32bc8678b45064602648d68caf0d0e1a2403b811d02a203c407180350066095c35890cf2306341c0998059027643146b28cdf198a34fc01f8071065617ec053432b80c6016436a86d90fba1f3435f86ed00d2047c1be82d1065504ee1918099235a32bc343868900ee04740a880f101c600d401982570d62433c683813300b201cc09d80a708060fdc6bd413ba30646b403180590daa1b643ee87cd0d7e1bb409d85bd1a7a32fc8a6803f05a201a41be832b8402030c1b9413b8daa1f7435f806300b2333c6b6803f00d20df46c2859306ed02660998257001204743438329219e02640c886b9217a337204cc257026604ec04c80ec82770c8c0d18257065201dc86786b10d0e1a2408e81510066038c1d3832b04360ebc09d84030e0d0ebe8b0823500e61a1c3448077023a054407190e302a61ac48678059014e1b5436c87dd0f9a1b2437683af041e47940408ca704a2455a1d7c05919b62d4c693432b8dde442463741338646095c8c1832b235a32bc86786b1075e2d1465786870d1201dc08e815101e2341c1b08ce900b2105c0998d3f198a01c401f80a70daa1f7435f857b00d104ce343811d0a32341c02c8073014e1b543ee87050d7e460c343868900ee04740a880f121c6054c6398b65026616f463a83330351105e65786870d1201dc08e815101c6433c1b08ce92306016437b8073014e1b643e686ed082e223c2de911f0241223e02c8b591a85105e20b8ce48def016469f8cdf1ae601c42359208875f353469d85bd1ab10cae19182570012068c19583af0d7232b418f8c72875f095c19181a306561a1c3448077023a05440718033219e1ac41d385190646068c12b832b00ee433c35886870d1204740a8803301c60e9c1b08ce900b21bdc05386d90f9a1bb465b832304ae068c19590cf0d0e1a2403b811d02a2038c358836119d2083c1d746f78c560d8431985a900e635d466f8d73226611ac47543af9a9a461c66d86f700e644ea1d3c689018608cc447432b86c218ac31985a919d2002467e8cf519d615f41d3832b22410e9e039800919de034c1d34323864647c419183af15c234bc2ff858b1a6d2b8612b8323075e0ca403b811d0d0e1a240a88027006a083c12b8d4b15c20dea1e0c4a7094641721d7c32323e20c8c1d78cad04ae1ac4302828707823332656c009023a1a1c28c86b88d63047406880d3222232b21e0c34107fe01cc63b86870d1201dc08e815101c6433c02c80a70dae1b643ef87cd0d621bb48df83c1196f335c89c812087831a1c3448077023a054407880e300b2070400c803f041e33021d7c32323e2095c194c0090db90c8e12b8009023a01643438689016e02f406183f5082a104c1d786b90782433c0a8803301c608cc65983231a96359466e8073014e1b643e686ed041e047c6828d2e8647095c34480c3016e1a1c08e83c102a200cc1198cb301e2002420a86b9017a0c8c10185790b1a0ca2659c27504de34ea194c3291af12d961d78059197e350401f8d5a8647095c8d28ccd07ea095c63b8009082a1ae41d780c306450f0600484150d720ebc20983f5018633bc67a8cf719e609bc191425784ae047434b86870d2a328c65991ad05022d94657807b078243a48fc4cb3996e095c0d18ca3023a1a1c65c8b650a3209fc00486b918de222c377c6870d1201dc08e815101c6433c8c1805900e6100c2de8d2519b20b5c08f86ef0f721b6c05380d10192340c8788ca898df002435c86870d1201dc08e815101c6433c02c8d471b0631bc03891dd0dde1ee436d8cb3014d32e6004811d19e633f48939164996f328c08e86870a32095c6518009023a1a1c65b807b078a00d48609166996f095c1b081a31946460c08e8ce90e222d9413f8d6b00e23514343868900ee04740a880e3219e002435c8ce5223e34e416b913b196703440648c7496cb1a5c343868916c932be0048d10994b01c489d4ca38162328606182a498e7030c05b800923060474343868921de103467b8d6f02a216f401982331a81222e352888a911f0fd48c18059111e01c405386d90f9a1bb463785bd1a622d4c66f4c6f80b233945a98d38911f0fd406180b700b2223c6928cd900e60b5c053910122990ca61c380d507ea030c05b8059004a223c6628071007e433218fc689018602dc343811d02a2) (q (ReplayFast.packedGroup 6 0x1f7435647398fba1d4239bc7390e6d1c9e39c87268e071ce4381478d8f2e1e523c4c7970f111dee3cb877a8ee71e5c3b9475f8f2e1d7a3a7c7970e9d1c063cb87008f171f0c3d9477f8f861eaa3aec7c30eb91d363e1874c8efb1f0c3cf46b38fe21aca3b4c7f10f591d5e3f887a48e631cc43bf47538e621da218dc78d06351d163dc877c8e171ee4385473b8fbe1cea348c7ed0d211d063f586908e5f1f8c34847298fc21a42392c7e90d211c663f386908c531f2c31446b38f8a18a226fc78b09bd0c6e394831a80331acc00c46ad8d5a0062389c0e900b643ca388c079213d1c3e03c909c877b01ec1de409b80ea026a04bc075012d08060318200877f01ec1df43c380f60f0a104c0630411081603182048407018c101420780c6081a119c079046508ae03c822a845b01e4116422f80f208ba383c07920b108c603c823086131a2418444c38d0e130a262c6870989131e34384c689831a1c260437580ca0dd2097c061025d025603a8094812701d4049412980c204a2185c68906150c1e34483068e0b01dc822414b80ee052a0a4c0770291053e03b814e86ef01941bb437980ca0de237bc00922851bd61a1907c8de7002464c46ef8012325a376c00919291b9e0048c908dbb002464646db8012320a36cc00919011b5e0048c7c8dab002463c46cb801231aa2fcc709035116fe2f0869e824f066403081268b7703bc095c06102550f16355869e87831f0c39243ad81ba06ca1bdc5e504c10c8e2f283e8863f14e434f42578a6606da10fc06506f507260cd8518837b1e3439741a389f62ada0a6c7310ead03ae3ee86f2814f0ebc0a680eb0012029c6498073032e438c0b5815321e2433c0048c8918fa452c63c8c7b04de016c0c880450346020436587df0dae0c7c64a41a3801208d411d9161190d029e0048c93029a068c8d68cb301d601cc8678009191244d463e8c8100b6064419981bd18f603940e4819f1932100405386d50db21f743e687050dda06b408f812105a213dc2fc41c98012433c63e805b00e61a1c871815303521c2c3dc86db014e0fd42008519193106f60048c87191231ac34386950d1245740788c7904c6430411d916b150a067c53585bb0b7e0c8c64c41a38012324c07590cf0c6e18ac178814d0bf245a41d6807318ee433c0de8009190a322489a8c7d05ae064405386d922921f34376915502a3039408f414d8346018c07580770d0e1a240a6819702a200cc8cf917c829b068c07580091926072464e8009235a321c2de840304ea433c63e805b1902061c0398281192a095c05386d70fbe1c643a9814d046a088400b81bf0766320c1e6918918f107260e486b8834703ac0d190cf0c6e18ac178819721e245a4867821e875f0024645421f8bf2002434b8695190a324c63e82d707560fbc10f41a381d6433c31b862b05e2068a10fc21f15e106f602d805d19ad068e8b490cf00ee00243448c851926320463e8279030e0b5c0d18c9d0b7a321c13f8233006643040cf83ae834701cc02e80090d120a0c64a825707ee029c36c87cd0e1e068c0fd81bd038208cc64341a38506471a075c1a3235a03ac68882890c02163467d40eb87820c0c07581a3235a002434386950d1232241e286e7165e0a4c5398c8b04c2072c36e46e78012348428946dd80121ac4648828900c61a1c344820105ba456463e8513227a32621e0c1a3235a04ea075c0eb2336068a0e4c2810b1a1802075c1c9034646b434480eb1a9a342c69f833306062cdc1e08d210bda35d2075c1a3039203aa2fdc1cb03e515ee05680b10a3103ae8d68009191203ac69085fa839307240048c928393068c8d690f90af606348d68d0700121a1c3448c9d190e100c2de830316b6224c0e487df0dae095c053457b8af6068c14091588d73002464d457b834646b42bd46b1882631c22bdc009190e0c0c2bd46a380f2416a0d1c1a30655105e1438608843f0c8420b41a38346087c1e2c3c5074e002487d46a1882216a22fdc0090d1232746438c810b7a0c0c350421f8346087c1d38689050e01e411981cd00124524642421f9a2a002410f8c9287831a1c3448b2f1ae6140c59643a780123222194c6db014d03ae00486870d12321c6448c810a260c0c075421f8346087a18fc3f7226d087e63b818d00de00246428c95190e322402e80db07ee0c0c0e080a70dae1f7c37a8719043e08d411d823718f2320c03a8051063e43dc06e8c7b0126039c0a98136863f0c0c343857b082a14620d1c32b0012324c2fd81a3063e1a5c31b862b074e0bc41e0819b065246ac8de817b00de00243438c8518fa32746408c8318f2017416b8403008e055c06589f3224a0eac4f643298c6e18ac1d382f1065217ee68a831e8af71a4c34b853f00121a1c344851319323254640852316a9105e343868915d62b8c1d58adc87830c7c06091b907810ca60048329190d0f160048c9c874f0c7c06091b903420f0218fc31f0657002463f431f80de0cac344831f00f209fc1178235237a46ac0c680091926002464e8403190a01741d343c1801232741d7c6a519310cae0048c7f063e0ebc209832a875f09fc302432b80de0cac18f807904fe1a241178235237a46ac88c91ed0012324c1d3c009190a32546418c7904f2011c1e680cf06e7448c042432b831a224435c4329860600243448c8518fa) (ReplayFast.packedGroup 6 0x15242b0512189da14fa88fc5cd09f2447c31286210f5f1ebc2e0511f89f2173469e9116a21b1544886475d8e4a1d741f15119856604441665117899613e425651158bd6153c2e042638bca024413151138bba0c540f08293049144463ca87bea21f1dd4239510d8b5a15ba885c1e10acd442620e860ea20b01ec03b84e7098944060178200a1fb18f416450fb9ab614aa87cc773088d18a63b98628a1e71344760509f8c8e3b0275ac07500f2178c84f4e679cce0c0c75a50f18922115a877c7d10cc943a603a807709e2045c0be50e788f632da75ac07500ee3ad2865c0b7016601ec03b851709893d863268ec18c8245ea733c0792196399c0ab815b1d81399e865807500f238bc0aa8e669dcf07847734cd389a6334a782c7190fa619a2669c641090a1d0438c877319a53b9e03c8f0506063b9c16b8f60a1c70eac25650df88561122771c07b00ee138c7714f07805a007408d4f0580ea01e403b8e511e0a08ec7834ee38866131a75dc69d02f53ad675d82d71d6a3b8c0ae8e449e0315242b145838b0618fa75dc07500ee3c0475d815d1ca51f063e08724a19b1c943be8560a19701d403c80771caa3c0c0ae8ebca18f098c862c0b501520a9284fc1ed04c9427666485c2a10f18ec166486f8b9a1764437507d84b20a8282ec4f9095d416e01e8069234e1e9235ec6bd0891416635d872499af335c38c4d0d9a1a111a822c641196d40ee14281d30405392e1408d8283b307640ed863e9b0b01c413591629b07072c1014d7f8a66145a6bdc07308021d426bcc0e11aef066c0624d7588260de26b9c0351aaa410408d4d6f8baa34c26b6c54920a935ae82986648acb15242b24d69879a0f2471a46678cce0c548bc4d678c22359635d87d698db31b41b34d63a2de12ba246c48d0e621b1a6afc23b1abd35862be8e4a9abf02048c7919c9abb062c07481369ab71e343a047e580961f92371c38f088a1b8c0344d5981ca03a471346e38dc6041a6aac5571aa3197c31f4d4d8aea17842f1809a9a97067407b812e86eb102c1ba4d47830a44140914d458b86350610d83069a7b1e243fc87870f1617b42e082a78c3e1a9a12dc25b01be025a14fc2a7015e0a7a69dc4f3012205fa69cc41520d134de2f786109a6b411c3534d3393f20c5c5954d318a8e158a697c42908ee1122696c5811a4f1d5c3cc4d2589d2115a690c0f10291347e22b86390add347621990ba9a3710cc22b437586860dd268cc7950f61344e39286bb0c2d344631d85749a1b1dcc3a04d0b8d521a7a684c4f9099614aa683c4e308661162682c7d122e132b62e78cac9a0705141854d018eda1e6c2b08625088d12d628184b48b8b17342e24cff8866117267dc1ed059933e615782cc99ef05140be4cf18bd21a9a677c7250f16171a674c7690e3d339e3e991708b8b17b42e24cdf89ce337a672c7690eb1338e3b684fb19c31e442944cdf828a130a66ec7930cc5336e27c84b099af1dbc2244cd58fa2198a669c7d3089218843314cd1883e0f7e2eb83de999f045422e4ccd8aaa154c01c416789ae059a664c7690e51331621984c0998701cc03885cd0b8932562668c94998306c40d780c4997f077c65dc117059932e614b8246996f45e43314cb3855e0c1a657c1cd04593276039806d193932b60398071192d329e3e987b0993b107c1ef416780de01b418b81a702cd326e8d0878519331f4c3314c978a92171a64ac42b0965324e3ae86fe992301d406e80c4991b13942634c8b83761b4a644d0f50d9106f6137833322c606f41964c8789da05fa642c04307060da4636cc6d00d1320e0ce80f7029132062f283f098ff12ec3824541816202bc302453d8a821a6c29e4c7d83220b5c08f4c7b81e2065c0b5814898f307cc15882c898ef033c02483d70109166601a80f301ea087c2cac5950b3218fa63ac0ef025131ce03a817c98e303bc8e24c6f868e0d1431f4c6b885612b25b2c2ad058d2d66208821e96a70fec3a84b45807a0e341eb8069234e020a575c1a1025d2b8605f81b294e703840d980bf20d927ce277869e91d70c0c0c6813691270cec1b3489189b21a42447c41106f1222e1eb80828fe30afc31f47ed8cf616e212ec25d0d3d1fae0e881f28fd311ac09247e78ea2439a3f2c445020d1f8e2bc821e8fc30cec1b447df8baa1cba3eec76108490eb60c7875085df05cc1d642e785ce18c417747d58e36474c196437380da0dca3e6c065210d00961ff80248f9701c48d147c981aa35fa3e2c4f519751f0e0398d088f73017c8a847b381ce46d23d6c06d235105460c281508f57061469647a987f247423d2c06d23b1144e004851280d3016403445658c86159209bc06f026d02160368084844301c4110413980de04e209ec06f02790da602f8368810301b404043b380e60eca1b3c05f06cd0db602f836c86d7017c1b541fb80ba07ea092c05b0249048602d81208247016c091411f80b6047a1d8c0730761020e0368082810f01b4043444b8c8a112a227c645089d1136322844c88931914224422580e20892332c6410cc919a63208668888f1914223479f862a40ea2b3c6430acd158632185608ac7190c2b1479d8faa1f223cbc7d50f511de63ea87788f2b1f543ce472f8fca1cba3adc7e50eb51c863f2872080331f3400c470d8f9a1c32372c7cd0dc91d463ee8ce68d5b))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec05c80571b3a1b5c6de819308d60bbc6ca906d1bd63b1c8e0836d0af23862763c06d04da033436f4eb98a6e36a603288e691a714dc03288d311cf37dc6fa837f1bf1234e29b86ed06c60df403288e311a6366c708867b034a13d429f86991d71238e013801b09d213b408d8d9c91a70d8c29b8dcd0daf01846d2837f1b51144e27a80bd0172018401580270d0e1b5c90190c108d6144c47148c18cd2359430745bf804e006c33d86a90926368470486b911a6046c1ab835309da239c2df88c09bc314dc03280631baa374c1bf8dd68a6f01940318de10a6e0e347d68ec70a6e0e346f086ed06fa01947fa8ed3203e0b1433d919a9d8f3b1c29b838d23153b1e6f08ec7017602ac032820f041a3f6483e8f7c9d8f1bb429b838d1bc20df433d918f00ca380a042c243010914de6f080090dda0df40328fed201a19ec7638ecd1e9e14dc29c869f00ca018c7d3918f041e3f32766c06522d620641998fcc9d8f01948068ec38cf63b0a75bc5510add37861c183631b9a018c0308ef51d6e3bc4162820d1dd5373623588269b8f38b41078e309b3f17bc2bf4cc78c96198a376c36300c645ac6e38d9f0dda331c6f68dd9058a082c6e54cc7998e11844134cc780ca01847068dcd1b4d1bb603286ed198e37841c88e03841e3f526f0c0651bc2331a6fec20f1f8d373623188269b3f01946cf8dcd1daa0e447694dcd87120e1c76c4d9f80ca367c6cd4dc780ca37346e38389070e3ffa6e3cff707223fd2376c389070e018c7d8820f1fbd0d8e3768dc706c537861078fd69b8f371c6e4806522d63f541c88fd69b930e1c1c4916b1fbd371e0318dc7070e0e241078fb09b8f083c66343638dda0d8c0328dcd1b92331c1628dc722d620c26e4cdcd1b920b146e580631bb245ac1058dec9b93373403183851bae0b146e4916b041637aa6e6c0651bee37ec1c28df89063082c6f446ed9d9a0d8c3768dfd058a45ac6e646ed90623b34767837d0a6614bc29886ed06fe380c6f08df49c07018c6e94de19bc2380c36e869e9c0702ac00d8e090cf616e42f085e30ada025c6e280471b1d37860308ec71c1236946dc818501b219ec364c3f900ae3b6c6f0807104e61d4436485b9017a02ac015801b0bc2178c2b68097077e37146c78e03047e0f340424edb817600a411685e30b713b1e34f80bd0056384e90180a68ddb20c4298852f0dda1a7c7668df91c2e19ec1be8ec71d9a0d8c6fc8e171db6381405e80ab0056006c08b80951b2a3dd41df8e129eeb0f444104edd828a454276dc67b06fa1272767cecd00ca3b3c7054ed1899a437a767c4751d9a01940308da700c637546fb88311c1e14cc6dd818501b2384433d80570ffa210c413864b22e21f3c82387750d4e11c413c82d707fa10c487f4ecd86c63b341c1838d00ca018c8c48fad058a08347bd4ecd80ca3b348c08ff09d9b0d8c0328063058a3b341c38fa7041a3dd2766c0631f5208347bb4ec78bc216e2761c37d093d34d63318d350f9d3ae6162919a998f01940318faf22f63eb2418ced110610d8e1b180651d9e3b4a1b1cd9d070e3b7476888311b3a0e241c38edb1d9a3b6433d85331d86034466380631d8e3b340308eb900ae209c3fe884306ca11a423783630cc61f3c0e18279234536767678d9ca34706148b186b703f60b4417a41c3838a070c3594f7f88ca209a6cfcd9f070a3672768c4211da23dfc6ce47478e8e446c844911d001a04827bfd1a308423b447bf82c51b9146962a485cf0ac5468e76884211bf13dfe7688f7ea33f15442b8474f8e9e1f6270cc57d0c0e38627bfc42103be0df48b98e171efe37ac8c7919b8b7216dc2a88574a31f02ec05585b90bc60a827bfc0630416375a768c4211da23dfc1c18063041a3ea27bfc06500c608347d64ed19da2463c2108f7f07060b140328f7a9eff10847bb8ed1058a463a2d3cfb1041a3dfa2d1c5a70c5a168a768c42100ca3b4c21083831da1463e210918b80ca46267fa862787063fc2311c6270c4611c26f7c6470d4d145625e85149bb7179404883f29b9b018c6ed8dcd041637ba8c3d1811bed460e021806906ba1cec360510b8bba442a767c06523060e1c1c68ecea30701946cd837f1b3146061c3838d1fd945fe2f1869ea2fb10a42234f8f85320cda642c33b19093d967b282111f1d45ee0328063070a0e446ea5179841608346f651779062207423e8826a1bb1cec1ad412583f643740925175817202ac0dc5173a2ea20368bb9173101945de031806105cd45d68b982f3101945ce1928818a2df139c0a28178a2d702ec05582a4a2d3092c14e516789ce1a7a8b2c839103a0d944134f6d841e08347b6515b8bc607b468882c6a2b3083470b51578aa216928aac6c50e8e0e1c90251538c7218f40ee5151856a0c228a6c19d0251452e19d838106cd357e27884568f97008c0158031006e410422d475587ee0f241d8835b0e971cf43aa46fb9e92083c7a246cf81821d2a304c0b1015e182225dc4bb217d020685c8200800f0c0c11d8007026e00140098d5e800f1bec37c871d0d9e1f2c0038080895312a409e4d5f84d6357a8a4c34b0c7d450e25e9066a28309cc0fd513f82de348289ec40f06960efa660ccc1224144e63c58786a26f04a4178513580c6080c01780c4a2671f443cd8560a25b1a2434f5127892a42ea892c3572247) (ReplayFast.packedGroup 6 0x1e548915155a33615da763c64b1d8d454613f8232a29b00cc01a82330186480286dc0bf0182436a670c78319c145062ea8f04a2671084307402b805644ca64bc5cf192d44ce05e9200a24b0d2c90050ef8a9e19243e390eea23f1134878c7730f41380e207828721b533be677861b0c3a171c89c84b299df1ca467787811c05437e0ed81cd0ae1436e1198037240136463248d9119e943367f68ce799ce1fd2851c485090e2f6283ec19d01ee052a81ed03d214633ca838c1310611404e2a385d521993ade2d58eb6a01b1ef43074fed8c9e17bc3534fd79ade184410585809f8f196c2cf4fbf8bde2eb27d7c5ef185d3eb627c84fb18213e9e223847106fe14a27bfc42b192a3df68518446987b140c61e4f7b8f021e3a7bbc0bf03711e4e29687930cd117262a785f70b913dd62f685fe9ecb16a42d085af21153d3e24b853a9def07bc2ba4ef5832e0312682c72f1a09351e02d8d4688db069c2364ef19a32158a775c483090a2f82664c5c50b9a332276dc27f05493b6665385c49d9b190c7664ed583a60a141194ed3890611dc4c04ecf88fe2672766c5cf0a9233ba763c47f196d001e13780069b37012c6cd4d9f8c9e367a761c0d522a91d5619e87548b3303440d5408588261662012c0d50049011e02380849d7317b488f44a9831e12a26bfc5cf224934f62e68d3c9117033c4454cdb833635fa25ac42f096932762658cda968b175c64e47c3819e2d121ffc3ff0f851ee613b87b88f5b00f43d64df789d243c26e2c4e71bed0b6e2718dc483ab075416d452f87ee14ba289c19f0a2537760cf8394805301140144ddb89e6376a697c199025115962e7856499fb03dc8a64cf58b9a4452679c4d31a5d054602d81508f4b03243d24ced8d5241c2675c06f0d0e01cc67a908d19e601c467691ad19d646cc67e86330c56377270cc6870d12053c01a90e10182480405344bb833e12ea63fc19f18fd1c1e14287069bc30f9c12a8de1012e383e0108023045a030c1df4e038c4a12ca6fbc1450989378e0a284c30c7a0c326f0c0af016208b401b83be9bbb15f42d4883a9b9f107c2944dcd80e623b481e88f89b93124429d4dc5828a1bb26dec1cb040122f624b8493117a0d6445b4dbb856a0ba26dcc4930d0136a624884331a49369e3de86109b4b07842ee8d309b3b0a041034d9b888a04226ccd2070006004463642db85b608126cac1cb0409364665386629b1f185c6b286689b0b436c0344d5b855e0c2269ac40f082d34ce0e091409a5b34cc187831314112f7e2668bde9a433ff480385bd1f7d33c62e685d70baa3022647c5d915652f7e26d84d91441239e274845891c7267c268891291a7197c1bb47ff8baa35bc2b185491819041e1c381068ffb17bc2f68bde8eef197c2a8859e8e9f444430844bb81fe12ea387c1cd03e51bb621984c28daf067c69046018ab200e22ffc6471a6914be19e83c9076114560e9870e80af3d9410780568a27103428a42e380f6018417282e3217218fc1a58038869f17fc0618600867f151c6b785ef1a590b6614082028387176c2b040b98c92151c89986648033176c82a40098012006403086d707060e1c77b40098a260b640e1801901720e0c1c390150cf60df40318fa90012083c1a78fcf2026463c297833e8a270b641be851288df13bc22e434f9b9a006218fc34f0cd102e616c837d0a260b640e180190172210c33d831e81730b6423a80190172040c1be806500c619844139165093a11ac23784e908ba198c31786390f9e16a48238cf08dcf13342158446869f1f44266842b069d1b262ea860e8a6f37746f8820b1b9d11b66ad852c88cf12842884395897a052a1b1d19d0e3a36121a7c76d088d0cfe298869e85b3006416c83870712018c7d88019041e372216cc2d91efe006216cc0191c2a0dfc70342d58bc2418a0e2c62f0c7a0bc20e1cda900320e1c8c5415f832611ac0904107a01a0e3480f4019a2d600640328063020e00640328063071a057c1078fa682bf01947e641079c063eb202bc20d1edd006600c88268053057406580828033019470580191c1a0e2c700401988ea0194705853700c2369c6fb80290a66383c0c9846d08ce0fec00c84930389006642187fd072a019470580b900c2369c07280631baa323c05d80570096198c83687cf1bd2070c13680db223a43fc00c82d5067e1aca014c47500ca14dc6fb80b9020607142748493005214c4707850319fe20b2014c0650a6e36ec70586e70a7e1a7c27a8029083a2082014c5cb1086192c0328c8f017202ec01485e10bca20d4403883d045a0e5433185491bc6041c3e89055047a057c39741c586fa127433d8362820f02e402580651c1603640308da7030a14dc28d80e500c63754647805703561c243729103020e0544214834f05aa0b6423887770ef61f1c3ec81c50cd21ffc00c45bf8c7211721cac6630e9e0e5229bc06506fa45dc7068513a2e6127a05cc53700ca239c29b836301723b0c376436380ca384418fce0906fe385a05cc5370dda0d8c05d80b900ca018402b80291bc2234c75c831f1c0236ec6d38d9b0326382c17783fb1b22012406783d720da37a41368373046a08ec1168de2863f238c1be80b900c2144c6ca8d991b4a36e40c9846b063e381417785bf1c12363c06786c9008e37142b685b89b2b0cec1bf8405017a)) (q (ReplayFast.packedGroup 6 0x19f432d8988a50f0abc942928719654b3627c90aca11f423c4c152cb822607c4166508f88360a7c8478a8505323f82847c2951fc1338e2418ce3211d4b265c68315156d1dce32282af250a1a2439487411a1a1da43b984270852113c08182cd03e20024953863f0cb649b461a50ad86a6106c24190ad0dcd4afe394878120b94a8627d8fec96074afc9508bb3160613e432952c78bda44cc5d852bf97764afc60652c1852e2aaa015d2a309e6178401592a70add4ad628a8306a483492439787410f7a1fcc3c4924120ba2e749628ac6a3bb490c3a087890e5e1ef48ee92b5258d477696091dd153a0eac5554bcf8c9e2f3a963c4d320ba4a8454b52c5852e40fc30884210ff94ad626987290ed21d043c4872f0f7a417495a85ed25794b0e14c8610a5831ca43b4872f0f7a49b42f692bd170d4afe2f79132a57b0a4c3084bc3853e2ab45f28bc3052a10747f152bb839616926a2c7bd0f76435482386a70c3e351295cc7bd21aa35042e246538bda194c35351f58e5e47d295bc40d077d4ad69368b9aa55715442b950e78c96439a8f9d1f325554ace95985df0ba22aca959cbeb0ba62a72958c17902fa037404b52af8856412a956c5ed0c1d4aae95584d509962f8a955cbe5099e306a6a8c5511aa1499e93385d10ba62a7a82ec42b20b94aa695485d10ba62a82954cc030bbe2b32953c5550aa649fa647c5cd191d4a9618a9206a54713cc2f0808d07e54a862f69132a53f0a5492f529d89a61334626529b989a10ac614529989a613345cb52978166428294ac40d0a2d4a4e14b8d12a52301d403d83eea51f10a4686481d801220727bfc4cd1efd437e86f92869eb740b47ad852320694a3693d8306a517132c6105287a50e49fa942c077061137f67cf8dfd1bf54a0e09482e6805700ac1f44ce1a34213dc67052318a9e17ac2e14f7b899614a47bd84b0a2eb13c48ba8433197945d6278928524620abc08b845d18e60b3421a843703e24194055917525054a2634c856ea04b0eac8125231a462426a942c11725094a1e05d822ca50b13c422f849f08ba10dc21a863d0c7231cc34486ab0d3e4a142b9906500ca0e72942c56d05994a0e04b817e86170c24185807924f54a0603b80790615122623f8489130149fe93d803902820c2293ec985090226aa93dc2bb057a00e2639c07718e549e60dc817aa4ef0eac4c8527582f205f406e81b8a4e70eac53f4711860e1c4431f52718bda37ba937c3ab1d71490e2e69242a20f016c883526d8a9e17dc6a2526b8b9a176456352698c42170c82491f1843647c2341c5ab0d05409620d9024a4cf2b1c2ef8bfaa4cb13ec5c651e1a3c215ba664c3ab099e35046645263884e115a930c5031bdd497e6b39170a4bb17bc307525b8b4a168492cc4132115428605f90a0a4af178488652478bc2482a918c4f10d121784918869f0ade19d422b845f07e605bc923511789961ca43c087250f16327488b81310c4a171c10d830a8bff13ec23f85fea4ab34f425652538a061a9a918c6392461494632e82b5226f0c1c1848515027e050489b47358e461cd419b81a5060e05fc10d807d048d493e391924d9a821e7a925c4891e09490660f9241185d492626984cb183d491e31e8308a48b135c26a8a28a487175c2ec8aa4a48313e47f64ad18bb21754568523189de11742f0863b06960c2490080f1018248c40a5523f809e024a91ec4d509962fea91dc4d7099629228bbc4f922ed48e626a84cb17f12c7658e8325173d48de32f85590c7d48d602780df012548ce28184f9188148c627783f302de117258fcb1f09962c62917cf9d041e37e2916cbff099e311a915ca0d0996283a61dc503187548a626a8a4ea44f190478251ef8b9e47ba912d22514561354529522589ba135c6025221a442135426b8a24a447488c5bb84dd141d488e26a84d7140d48865ff84dd1499487e271843300a6117290ec78520e2327290dc689056a197431f52199556132c5565217885e2aa2518d2170996134451852179836135c5175093a12619a26b5c5cf1ad6448a86bd11521ae482290ac5dd0e5d43e63d091229aff0d5c6bf87a1a1f21e82906c4db2419484e26684d917f1484626684d31895483e1ac8d0ca41b13342698a42a4171a2483152098bee193c353520788563432902c1e120a947fe24291fd8c8e47ee18a8cb6a3ef0c543a051f3899a13642698bf6a3e304c418551ef8ba62a228f6c21b192d46f68de87a0a3d713ec35351e989b21c928f3cca70b81479626989ee8eaf1d5c3e751e38efe15fa7d3c5470c9241523bdc78d0ef61dcc328842909f63e9a8f0c63b06110bb632f82ec9a1b191468651dd953a2ac42e891dc9bc7139c6f15149869245228eec7250f1644528edc47b090a30ea8ebc5cf23ad47668ec85dd0bb62a928eccad10bbe30228ebc5d30ba22a8a8eac427089147468e891d5143a135451851d589ae13745f251d189b2134c26d8a22a38f014404a51c596e6137450451c3864a2c3a8dfd0530cd146f63b9844ea37710ec0a384c2a3731a2415a8d54a36b0d0c20583bea3670c945864c3f88f630fa8d7c5490b9e46b683f8562a3570d2407f9081240146a62408986a34f196c2d451a3816248028c7c1a71379462e2818c3ea313069c48f4cdd99ba14aa8bdc035240145de27d8c32999f13bc66751658f62) (q (ReplayFast.packedGroup 6 0x363e6288ac70ace1e549274d0d89e6125408b845e8caf153c32b85eb03f21602671cb99062a2b0a664c40f229248023c2d1390b811dbe215864520921e1c3c4878b0e8217041d18cc9085641243c2876f087e13cc224810307d60b3404681f303a200dc21e4cc988ee24b418a896e9937113487891229933051418446e787560d643738f7f0ee204c43c591ed061931861ac928e98bf475c8ec4bf18f021e625f2cc6f043d2f661ac86e721e2159a388c6890e212f5e968897e978741844c2402b80562e3e0a28d5a9643174c8fb4b038c8a134c7824aad8c96326a3e0c2930ef71a4439382450e9b086c6594045853229f2015c0450bc200ac886877b0e9a1f045668c5f1543176455647c18bda173494f8930808b1dec954874d008a312c1ee8ac0808b1dec4e0877b25520abc4ca83ab008a24c23bdc77b0bc200ac886874d22ea2a843e08ac718aa49ac556c5ef253d2a862f0910d154249ac55683dd15552ab693582af090a19a42f687d10fae435435d926d0e862b12550c5e109e63ae454bc3a307d11dee3a691750ef626e43e0c3a513491dee8ba874d24861dec2f6899f090a4a7c54f841f11811dee8ba874d074a2a5a3a6c77b0e9a318c5d1832519662c0c590474d8ef627344dc802b22ea45cc4d282af250a4b2c953874d08ee26c23bdc7c10ef631345cb832519662c0c58b477b8f8200ac55092a30bc244343bd8ac9171e315a550c7c122ea47cc157926715422aac5f18295083e17b43098fad1a892a86550841f13252a86322892f0bda0abc93382950c261ef46a2872f09f64b223e0c02b0f822a8495185e1221a2ab45678c61171f0abc2e985f7052a2d9e3088b6f0f792ab62f085b123c215bc03b855317e12a863e0917523e62a84602929b075648cc92a4aa1a55245d41578aa1155a2f941d5804495432a845bb832519662c2c581c5150cba0bcc6dd4aa188561914157917523e60eac66492550a062ae418a8b8e8f8300ac3e0924725461784355877b8b6215bc2bb85530ef51f063e08eb915330eac4cd47c1805645d48b987c1152f49bc4c74a91881a1b4a3e0c2af250a4b2c953874d08ee49dc75c474d855e132c184813120ba1e143b7842b055e4b2c2d886890892040c2b982c90ef60e841ce867318dd1d0e14a8610885b13ec61c441b852a363a1f1c5ed24bd0f762f6929e875305bc16640458bda0a5495c8610805700ac02286ab248d0e962698647090a32643c28393a0ba0c7e0988d5a808b00ac1579175008a0c7c6148aad184e306c5c18be50c822c0a18fc045255245d48f9802b07260c7c6318ba318062f6456690a306a64a921c9c64517a62b045cb83a518990c7e3228045255245d48f9802b055e0e4c1d4864506a60f74243831e87bb2b3c5818ba4875330145bb8aa1074b191c24391fa8727191454c4045a2ea47cc01580452566267c1c98ab3178e2e243e08c3087272f0c75c83ab17ad01168ba91f300560abc32280451dd60e4c62c9267173a47f456343939dd613e45b387d10cd22f848568c0e808b45d48f9802b1522499c32282af152e120c0228b7517fa47f454f40458906054c1a9841b19c630e433487d10fae1d6c3b690d50e9a0f741f18447089e49b41c983a9074a10b4022836d020a43643a14a91a2ea47cc01582af09f22a4424190ad16ce1f44334899a96cf1e0c838905c952349bc5de8b671522191c24285d3062a41125ebcb7317da2a743e0c6410f812f0e5b48bb115262f241d583150c82445a5b7d0d524d92a5e3228bd7152e47fc5b647c1862a492a3b9c2970f8100ae0158689055e4b2c3b984f3248e178433b866b058e0b242b481e9061205bc31f91ab07e11dce01585ab069e45d43b98b6f184e17b45e14b6f8ee6490c8ba91f30c8a2dbc5e98ac1172e2fdc18a841d25252dbe3b989950ee645d46ad813123e6343254ccbd916de2ed454c8b03862a33223b9c02b22ea0abc14f85ab069e1dcc5818b8117822f8c9608c1f083617b47f14b03a486269427c85ed1a8a49bc9634773a2ea356c09891f3055e00ac2d586450ee6490c8ee92408ee745d401585ab23e6356c098877316062dd418a8a9e960745d401585ab055e47cc6ad81310c8a1dcc58183530836338c9644b0397aa2a5c5b6831523b91dce92182af08561dcc24192cd20ba1e143c387890ede1aec3fc844921522c0a5dcc2f321691dce82e92430f0e1e2c35d877324da49bc5dc477395364b145b8402b8ee613cc2f0929100552fc62f090df19651dee0f492868ee71dcc8ba91f30ef64aa45f28aa117ee2ddc157864508560c541848bf10e5204c4670c50317671e04257477ba2ea1dcc4c7917523e61dcc3228ce116ea499c54f8bb3062a120c3a0877b17dd33863b9917512fa143c24c848309f240d23b9d175055e0c240988ce113420f1c954917523e634345e98ac118962e5c1a99061062a1dca686c645078e4aa42158f7b06a641847bf8d0d07562e8c18a8acca0c311e44d54f7b97b22dbc5e68a990a060c548304ce1878e45d41578309026247cc84792bf259e106c9688f7b19c20eac60b4f7ba5a23eb47bd52d188fa2672967d26f178d4afe8479175078e47cc96692bf0ba2177c54d52bfa2ea0f1c8f982af061204c484792cd0c8a4b2c94292bf22e64a9c9678a9b062a2dc2967d2af0f0e1e2c93692890932) (ReplayFast.packedGroup 6 0x150a569d251171e2b4c581832516352c0e5c78b032092298a581c32515a72e748248a8495872b0c26684cf17d92b0e61084d917f92aee1ab8bbc94cf30c45d78c0f062a483a39acc3918c22ff2333c42b242d0f76215842f183109062818734805709040158b22854f174c1ee402b848200ac15389c4872711fc4d642a7855e0a9c120802b0726199c34584cb14ce2c0c619864708fe198c3e890d524da313c32f913694cf09040158c991ef5199e15382410056199c5818a670ba62aec56181a30c8e11fc7754a678cce2c0c2789285054e09040158117214204c45698c3f1359199e15382410056334c64c86670ba62abc55d8ac30852191c0d18d6c8ccf19047828c4119c60c541d28aae8727090401583931606199c58f84cb064a2e62333c39316060a9c120802b061204c4569866723de174c1928a668ccf30fc5c8832516250e4e120802b0726134c5c2832516210e4e0158241054e0e4c2e98aaf074a32645614393805609041538cd30c8232646208b190c9a198c65b86670f9e338c1c98aae99a7476c23f8c1496332c441d28b1898832e141d28b98987f19047634ad399c62ab45c8831515750a9e12082a70056271a120c2af048118062ab8600863f173c18f47fb8bda0a5c3fd86a68e6b10bc3a0878919a5090656982410c8e30fc6208acd1746045c2ee84f10e6a11d422f4735862a045c27886630fa61cd2631d237007130fe5698c41159a177461382410c8630fc5668ba3062a309c7828c9924213106120864715a62eac4984ab98a062ae2309c50319e509061208117059a0c240a282a715a6077c6268c631e02310432892330c253bc667392709dd710bc6b6c66319e71f443c18cd3a0e212ba633c21b21aa423a629c5cf03c2334a5d5c5490b9e48125cad1bf0ac52c9688787ce960710cc7f14ad3964a09045818ad2964b2c9408b82cd061204c45ca864703be2ab44968aad136217746b64b95964a045c16684f1061205145ca864703be2eac56385cf19a52eae32386630fa617745d58b9d062a1cd61498734975717743238cd2955b11fc5564b9588fe26a2592cb95054e045c16689cd09960a9c78083090262077c32185490ac646bc3cc878123422c925cac117059a0c240a281df054e31645648b9f1e023baa592cb95062a2afa590cb9f062a2b22581c48519320e945908ac7173a177418a8b029643121464c86470b9e334c0ef82cd02062c92569c9a519e60904495864703c235b2567d1b317010906157802b054e2b3c62e8bab185a319c56985d309a60c5464c8c530bda0902567c2a71642318c5678ef1171e4a74824439389a61e041c950498bda08e2590cef1054e24e41538b8f139a134c153864320922c843c4839313754126153897a9e0317742e78ad69de30a9c4d34d71a322109235ec6bd0cd108e62ee864304721cbc39491af0f7a1da4308823d846e423a11cc2390f7a1e6c86a8f01047a423a686d165211d0d8e135836299e717742e78ab299a7198c8298f00997b11ec4d546198cc61f443cd876d1e0218642244bf185ea0b22592c4d3090a198c3e8876d19e6112421592c919a529a617a90828acb2fc42b2476f85e61dba153ca69054e2c8e01589bc94d329a415389c0962b0bcc2d7907495a3173c14c874f1e011fee2a485cf0fe61c8486a82490ff61702534c2af054e29a4153897324a22b441928a6495a30a9c83f89731966086c5688b15099a470a58ac325162d2b4618a85cf0c861c943c585ed211d29a608b82cd03be24c44b985cf1dd51fe615e83088c2717b4353831fa25e3c02153c02b20fe0a9c62f86130a1e1fe44db82af22ee265c18f89c50d120eac86b8d7107860d241a5863f24360c9432d8b22863f184c153907f00560c7c3fccba916f249bc5cc476f822e0b2230cc1032309184e321802b054e41fc30c831f80560a9c62f907f0c26132c18f89371d720eac494431f863e2c52309c92f0ede135491e90a917de1944309476fa1521dba30ccc5f214625c44bc87f91d7249cc1578c5f0bda351411c42a78056194c30c424189f2191439782410fe60a9a3fcc4cb0c861cbc39487f30f021da427c85490bda49a4353424189961ca43c0876920ba47c42e142398a92184411c82411de2423a329c5cd15a11866329802b20fe356c0989177197a26dc2658a69162a186430e90490f121fe419286a70bda49445924cbda2ee2e4486f8b988ff701f41d183ea8ca7356c098907f0ca61fec534c1a3125e24b432891a10f121fe419286a70bda494453447fb83462a0c86f8a848ca7190c6ad8141026241fc0158653162a132c4d490a90ca2132c4dc8613855e0a5c18a85ed1a8a1a9c30987fb0a4a1cdc8ca4b15862a1ca43c0872f0fe642a4192876f2342412431086a70bda494458a476f862a1cbc3f989a90ede26e2329d0a30ca6134c2658b81173a32f42f687f70d7634348998b6c997b2e345ce876f8ca217b43534653855e428c279868912e2437c5c985490bda194c32e82f30ede0b2408b8b7e8ca7428c57a86530fe61e0c82e904912da109c65e50df8ca246843c487f90d4e17b44bc50ad89a648620d1c4f9034542a627c84fb1351428e27c9264a143428493a508f8a92170a83fcfe320c318f464c4fe389ce051466f84c7252e4a527bfd07f22453dee26984cb18393bae92787951e01)))) (q (q (ReplayFast.packedGroup 6 0x1fec23d848716d5370e21a845c9b3301dc01c4c05980a30a426a8bec980b134c26c8c049b1f02a4059927894b70c941908a5a9adb2a042698a8696e7134c26a8b72853b02a405a829c9ac703840dc4d4f821a050c0be4b6982862da2445c69f233205ea10cc29304310126024888a9a8b07341184d0b855e0b22673c0e5024108862de822099c700dc0198687217e03047094ce186920ef2669c3b907d1333e6f58fcf07063f52645c4e70876050c6458cb7a56e131a645c4e716e2130c1df8143210132068328c5319012c0632f8c4f0c7d2bb65768b00990304341644adb86422b6a5eacbd51b863db47b14489891249f2633c0fb0c7d31862b8863b0aa615541668c57821a00e2629c2b1056600e2627c2b718a52f566278bd498a70ae401c4b398512080a580cb39064e2c025fecfad17f9313e108820b1ba1310608b82ce96272c4c4bd4c3f9fd20ccc7ae4c399bfe3f2460dc20f1f45306616782cd055a0bd2609c1ed04cd303e31e82e895ff0c8457f4bfd9826140c60d4bf5a15226d428189aa97af3b4c5eb4bd59f1a3db46f24bd181aa017c6cc417582ea1a7a5e0cb2b064e2bca576c32506422bb25dfc4ed1a152ece07980f50c7d2ebe2d5865b0b492e360cd851696fb13cc64047ad9c3a1eb47564b7189ce1302591c41d16452db66a78d1296d310ec2614b238bae344a590c5d71d812c7e6738dee963325b44b4847912dd2c4e4b6847b12dd267e4cf847b13512c1602880969607337c6e28439077d1fbe2f687ee95af140c7784ad38c8e35aa564c6470c8635ac2218d049587191c5d54abf934a11ec4d843b7a0ee322c1db907a957724ac2438926933b121c4ce4ab5925611ec4964aa7954e121c23d8bd0954f2f1c2408c168ff72da42408b7e8c4734743fd43ef8856133418f43a9934e263423c89b286a3021c23a82af005613b41f785430a7a1a641a88309028a1464061840d14ce0ea483b43ef855e00ac27681af0c460c24166814502da299c06185190a761a6464583ee94cf32bc65947fb89da42ec22f84350ff61a641f983e902e641ec29e47fb89da150c29d817320f60faa3bcc50324e114e610d85388ee30514263462382d60c2230cc9bb099e266a2b2c565209514e61d185c689bf15242e044a3862a3b02043c4a30056021c08b84ed08be0abc08b82cd005613b429c817f00a2137a251c689005613b434f85e7010e128c1578619199e18bc89b4619855e021c08b82cd09bf12940f944a3822e00ac27684a308bd12960e6830689470abc08b82c90056124c17a4087855e194c0438c99094612942668619099a137c3118ac68c332e7426fc5ed0cd21f446338306894b186426f84a5158e10ac3348cf30a062af226fc64309bd186630c8b9d0cd210ac6798503172518668248a850c8e10ac30c476b83be0a8a39ac42b08522e32251c4a317122acc311c6690fa21c84183821b0895128e2a486230dce2aac7ba85ed0cd2128c8f346e78c8e314a333c5ed1ace19a2311c64320922a0426fc5ed1e0a0cbc92f44a5862a190c8a0444b83c21e7a043c2af010d0f761ac8aba84831e6c806423d8bda2b4211cc1e115a1021e0438c5f0472090464c8ac308960f74321823d0dce299c56b423d954e2fd45be83150479112e59087348483190c60c8ab517160c5464c8ac30482308211cc02b09da1a242f38d0a810f021c11c4351827e4a5a18fcbb30e5108e67808643047230c456b8c45175e0c5411e8c9918b108f6266824084733c0411e8c99063e13342f682390ca22c6211cc239157d0c7e2f68ac91e022c74183821b226e423c32f87b118ae1e546d242a385ea0b1a11ec02b09da306455a8b8b0ca20c5464c8c210a0607843fd40878ed6194c1a884cd134a00ac5c78549099a190c2f6808705461844307823d0cce2aa432885030d4e1fcc3fa879b0f8e1de4891837f0c4508f611e829716fd0a8e2f68d4509464ae211ec5ed0ca2140c3538d450fe60c7c30890d50479021e2f684cd010e2da45df8a930a060a5c6a28610810f1aa41e384ed0a36054c24b8f4f16060a8c0cd8519081a10541fa9027205e129406d8f33084a05b43b18eaf052a44c4043435180562e3c3b5865306a230dc5638b9d183e10a426f8bd506ae2b4c081844b0ee21df48854ad38ca646146c744df89be17bc54a8c5486a300ac5c7835100562b4c2f68b0506ae35046864b0596da0c949288b0495a717b426fc6a909da3d3c581819b0a32104420a840d07ea125c1be83c70a360a8c813902f2042036c1a0842507620ed43b14351878e146c0a984df18222e0439c92c10bda0a8c5e086110f7a351495c879b0a0e448c1a883b085471aa427684971e9e2c0c0cd81b10a32030c20a82a31fcd2a5632d8b1e8ed72b4c3298a950c86303c215830902622c8c3b58a9b17fa2af23b5c42b0c862c4c1ab9207088e0c543b58ce117252c4e5b88b1317a12c8e591802a981f2e245598b13182d2ff628183571efa12ba54ac653152a2b4a591c4a10d5213b47a78b0303362ff41844b13862a090254acb1308562c8c250802b061204c409f8c0f0bda2c4411c8a94981f1aa42768f4f16062ff628c816d081a0faa591c35721f12c7e3548497216d2c662818b110d4e04c43f98c6706192c4e18481310bda2c4411c8aa896231944281842f1ac61a9a581c6a9092e) (ReplayFast.packedGroup 6 0x38ec063838700821b0c9285265806e02c410f525587ee0fe471c90531c6d494603882752239493e106924b9c660b74716524799fa389a920c12f1c4948f63058e42a477182c71d523385ba38ca915c40d1a01485e1078d86a42b12f4846520fa07638ba906cd871b06084471552078d4a38fa2c1c5890b0544062d685e32335381e8808e07070e4042880c37f07063852573cae715f60c9c5994ae7864a0c845734ae9a2020c941908ae894b7296c52e832714d522ee45d8938a40b13cc1f44ed7a40a3b5c1e88e3aa40b0f5c1e48e38a3ff0f243a5505b81ca1d1a764c0c920b539de3b183b50765368616887b888db0c5c2364d97802a0d9a5e7ce911cee365a49dc93b12791bee37d8dc095b73b2c6d0820f1d9127561928ada91e3058c88948b18ca22f3a452c315062e275244ec38706fe3822432c4db09ba2fa2427c84f10c90f061e082469107107c2964741885211ec22447018bc223c20b2c7410e020592427c84f1162229444e8883112f087403d807500f201dc03f8e7f1caa0eac09a889691e313bc94848cb89d2124422f48c791e2232c26588c691e3133c26a88f0a3fb12444734785875617443c284aca3e31a6c6c74873a3e221ca8fdc68709c21a7a8fbc5e520c547c68f8832710ed47c619091f082ef01d403b8177016602a40dc84ed18e511b626b846ca3e30c9443951ef82ae06aa8f6c49508bd479e2f0856e8b7f13bc2df8f76a3c3174426e872e93fb47844fe84d313f1478626b84db1695323601a8439191a428426051dd9706135c5044a539472134c52951db89ae134c51951d9a3b2134426689f8a3b327ec26d8b48972f48ac26b84d1172d0c2e185822925190c2e01c81470615475e26a84dd13f93bde2f18ef6a393099406f8094a38715540f38f76a37f48ec52884d1189546be2e69044a3570c6426b872ea33b0d647bd51998baa18428cac9c3083e266a0fac1f50b0112be17e84aea32303543d54f7f8b9e3dfa8bac65f05e11df6145877c9a271074689516583c24692680c349097248023fdc3110ff533566808cd4a29708a41865141809e026a89cc5e303da467a7e8c5e30ae13e4e1c68fd09e0b10547824f69833e0c2229bc5371ed2083c1068f729ed33da41088f92a12b192c27b9094894f13c4253474b867a0ecc3a5835ca26f093c14f50e3885e438a899c5ed0b8544be2f08576a24713c422e511787720d32887c62f181d3c76038806f1e39440659a832715f943fe0c380d90dbd43ee1438232a1f313bc22f50ef8c8a136c39748ff91fe185a86fd101018939de1078e768083010403440e981d2048285cc0e9027108ae0ec822aa15712840a550a98b0e18fa851c03d00d142860cf8148a11f01c40378e54a0ff178c2b750778d52150a83ac1d3050a0802838d275033205e2829c40b0686087a825c3d9049140be27d902792de069c48a502185064724834440988120ff429444ff8be613fc353500d8512081a682c4d721f51af6214847b0d79330e08b90b491fb18e426184c706964ada45dc931090a24aa3eacab5127109062f6824123491dfe20e83550c1e44440e1476f855a1dba253d04108ad10060fa82e887630c4c39743018bda191c320854f22e22c7c92f88a70fa21f5c0ca8299051e0a6c86a877f0d76330c67a85c30afe160492e840100be0d040fc86df1176071c0a682fb21de341425383cb0761071e18081c70faa46723bec5490efa1e2c47e85629fc71a1c8554fd98d52125c33e4fd78bca0a7a7ead0b904093bae01f80e702aa034409c8eeb00d13e560ea821f17ca00dc16f820499cf064c2318ce69be710148a54c8987f211948a545998a4206242cc46e3807e1b8a3f4c1930fd105460148c8902a11bb627186ec9bbf178c8864dcf8d6e07ea6b2c4d50e5d10c6072843108e5337626a8dce835303440d4914700d12f461c19014975f13ec413490389a6121466e48ff9aca199247ecfad03be086c13048fb8c7e114c1664009801202f405d86048fef15440328063175d1fd62a385d50fe61fd43fb879b0f2e1aec7eb48bb8bde19242e68cf50a9e170c92e925f080216040e08614914f0a542ec925e8c2b036c1b141f78422082c6ef4009914e0a640fb806300ca168c00488bb0b5a23ec2ea85af1206497c2f688fe83ef229c14c80ab01760a9447e8fd51f2a07dc8b989030b6e19241be86650fae1f3c35d904700ca01847f685ef1fb63bcc6f98615032211ac2028bd09f2b23f44538299015602ec15280630bde3e527eac06500c63fac7ec857d1f253d3e2758f4e867f193c19f4d4f89ce353a5bec09116f9137e2e784de8ee3139c3b84fad8b9e423a518d20d14613df62f28ef69ef7173c8914f778bc215d2023c0cd008d2d1626a8b4496d3139c5b44d1b89c6346a761c0ef1a5d338e3448ce29ae742340534c6d806e35ca3a3c05b21fd06f60c381bc87db016c3a343eb87da1a741f547ab871a010c03440059d860e1c84487ab002a00146364f758c8648527b6c6430e5d3cce26787189e0b0a0c6bc4f01834e135c2954d8f80ee01d46c74007819a001a775d0ed0d8124ee190893a9da7197c2d24ec7886610dc85f4e13815e3dda626c197217d10b6919842d1899371636980a699e713e46794c8183e232026ccc17f02f604346cc4b6b855a3552170c2e10c7d1fee10e8244890f)) (q (ReplayFast.packedGroup 6 0x16c6b480e30dbe44ec8e0846b1c7e04dc7188e3b1b0e473c02a8e38826f39042c68e43027a027c71b8407095238bc09b82f71da904de04f8e3701f23894037818b01c635a489d84651c7a11ac71f805b236e43b40de81371c52054c12b44a9813e38dc07c8e2500de062c0718d692276119471e846b1c7e016c8db90ed11d60c0c0a981bd04ae38a209ec09f1c6e390c20380f91c4a062c037805b1ad2038c01a803300ce0b442c88e3101a6080483a91b7018638bc8768303027a12849008e39095239da04fc0f91c4a027c2c182d71c59160e2c185931c81160e01a821f1c761bc407c8e2500b60fd42088e3f032635a42058e3900e61d4435f8e350f56361a04fc09f082238fc07c8e2507ea064c71d86f101c635a42058e3900e61d1a04fc71b21121b146c3809f1c5a160c7188e3b01a6224a2c1c0330b060a0437c409f9b0e1c6c84486c5041e1f34718809f0b051f364498e3a8e3703e471280e30322047a2c1c0f91c4a016c6b480350e360a0413f8e2d1c5e06440388583240e447238dc0f91c4a35a40718035004e00b40338c9f018a031c0708d871c52061408f8747211201bc00186c51c4e01a407e80ff06fa1f3472046f99c96390c2cd82028b230a0401992788b07453c3f18d32844b0b4410240f98b0603e472182891c5a0a0c69c40fb837238a207cc6f90b0603dc713806f01f603e46b48c9f0b2238c414082250e3639046e390851c6d371e716805d080e481c8db471b8b06164471882811c5a03dc713827f1c5e0c0c07c830d0e3638dc2be89628e37160c0618035043d089607b8e270b061644718827f1c5e0c0c1408e2d03821be40618d6901c600d489490ed044a04f42de84a1240238e22c8d2171c5a00cc07c80fb193e390471982dd040a164485446f981ee063471345959b8e361a2c1c0f71c4e03e407180330e36165437c8583082a103c71f8e3909520c0c83d45838e3603ec07c8c9f231a160c720518d8c0e1c6a2cac71b240e03dc713818d231a38b402e806f01f603e46b48c9f065238ec1fc83f71c6e38e42ca90528e371c6c903c6f11c7541ee9078e2e8e37390c07b8e27031a4634716805d00de03e46b480e3006a00cc9078e2f03820c0c38d82250b7a38e472583290df204f4250907b240d1c6e0378d6901c61c6c89486f9236e04f42038403094238dc8468e38a41f0c24119518da46646322cec5970b3a18fa8efc0330405463601982009ad335a413e8e42a28b0e1c6c34d699ad209a40199267040539de28c8e3e9ad309e47164d4780b20fec37891de87670ff471c8ed71a8e16f419e8e7683a700dc10f905324ee0ddc1fa84111c72390c71f83b31c5a074c71785bd1c820e5c71e8d871c6a35a428f833d1cee1f221d9c4111c7e0fd472083971c7a361c71a8d690a3e0cf43e48763041a0ed471583b3039a16f47174e4b87fa38ea6cbc19100b61bc46d086bf0d861ad487a811f001a00546cb8e430d6238dc1fc87a924a215e49074da18de2224a6cbc3fd04fa44726c2c1911c4a06349234d0180ce04a2171c4070afa0da202ac07b081a36147218e371c6a019c64f8d871b2e15e42be8e2d1c960a048fc8e2b00aa40ec6ce82031c5e00cc9328d0105c638926cbc3f90de232126c2ce371c6a0a0c6c2906d1c5136166c383f90de236142bc8c849b0b0fe402f86f11a6a38bc038818704ea477a170c2b901f60b826a3c6f11c723b5c1fb84249a73485c71846b781a201a213bc195070e1bc4203805f04ee01c419486df2112470469c86b70afa38b46ce82d124e638942358d970fd11ade0388277080e34e402f86f122c61adc36f91c1070e019c6a38e2524e638b46d091449a73017c37891630d6e1b7c8e0838700ce15e43d48d47002e38948a282d103f6492a110c277044106060c08713a31a38b20c0c5790afa34e472140679b0e019c71d838d1c69019e71d86f100ce38b40c083fb1c7e06840cf8e251c4e0b5c6c3871318fb422436288928303361c71d86f100ce38b40c0806f00060034713819d1c4a361463e418180ce38b413c8e351c761bc40338e2d00ba06048efd11d0d861eaa6acd11d0d86224e3d58e348de303546c343ed86fe224a002c0051b0d0db60ec823281a7034c6c341cb8b26080a033c181017e361c0338d832076081c71591df1c5e0b449278e4300e209dc71283ed1c7638a492a80d5032e35643a340679c82163472192871c82163472185931c6e101c6c381cb00ce38fc0cd836c8397361c05680bf0402072c715821125190db61f68e2880cf38dc2358e430af2060416881230de247046a3836d00ce004400a827d0e8d4a361528e30a3bf477c72052879c4a0684903527d89d211726a3c46b06d50fb67208d8701a2060405f805907da0b446de9075040e38ac71785930b1a38dc721840724a21b0c02083871c750fb67208d8701a2030464f8e3323be390c1f68e370b263e521f6c18104fa101c1f6846b1c7e067c7138d5900de1d1a1f6c3ed1a8e01c40088e2f06da15e481d527985a2080293bc413043d49ce1408e4b040e493c715526f87ee0cf41d952698d4a390a092ce3b050238c4144923c8027064402d82d7001e447489d914f002607ea007c00d001e0492933c58d1c81319e07c8c66a4cb38ec92a8d87041a38b405792671c6e4994101526781c238a46c3818500b2) (q (ReplayFast.packedGroup 6 0x11fc663422188ee0882614c18503552d4e5a989d3061e27425a9c315062227d2260c149029e067c2604b3998de422a57ac0210066046a570c0af15c1294e089810d0c0124ee1f984e524020faa475c5ed1f59042e222810a8b330e3c2cc91470d6d224e029805102f91fc610e82848fd30d6464d47e3882e0c1a3f0c2ad16d6318a3e6cccd03da09da3dcc0f102951eae078819702951d3e06e874b809e02523a3cc6f06ed1c7634e871b9a220b32389c7f10cfd1be657f8af48de31bc437c8db7041a3cf237cc211041636d2378cf391b66083c79b46eb8066007c0f946df8bb217bc3a78da48d5f107c307461383e233e22decfb91f12083471145958b2a3cec7c385231f0516562ca85bd041a3d142918fb68b7b37042918e208b2b45647d944478226111a2c8cc530599163684385728b0f0d640e145838aa216b42b944b18d360fca254c1eb02260b32223c1eb19f1101618b830f13f5100e03d840d1aed005e00b8e911cda08dc74343ffa062182c7f443ef986a13ec624436986d2270c4d3847713650ece0cf90be86d30da465e89a086d3121476742dd817e080a16cce07071a383215cccfd05d50a861d58d3d09610a162e6923083a70ad40e942778bc615d2139c235005509b6217861284af0e8c2f684de847f18bc08b9122844b1aac831422188520d6426c844683a7337c3b88f692529072e18a8f748383046490f8cf8829b07ac08c82cc826f294c26d84d71851049694e928b185103ee32283ee81f310b435340a58c7618b4174409f87f606543a8405592760c941938952802f005c7de823f1ee5005e121823b1ed5003e06c8b52800b00146c3800f1c5a09b4139820d1c6238bc0128e2a801f00140528d871c76005c092400580aa027c0078e37000a02c47258e431c82162c8344055813e165471d800f1c6e361c1fd83fd1c7e390c2cd8054813f03e47128005018e361c02c81911c7603ec71682d7013d03ee07d81259b0e001407c8e251c760644063805920ea38bc92886c31b4103ee16880f91c4a064400280c71b0e016471d809f9ab2001471d80f91c4a031c6c3800d18fa047a012c24b053d00160028025026d019e25b814a804b001401282892476390a012ce3b1c820014012858d2479009690680059c6239040128e3b000a38b41408593013d001671d8e31004a01940338125000a0ff41fb8e431c720a0c03d80c4800b38c407d814d1c5e09cc71d86f11b0e01646c28071223a453c69982d1000a019c0e94125829a38bc0e082731b0e38ec3788e31004a016406183f50822102c2098e3f1c72390c0ca807122c61c74092414d9b0e08340a64025994200940e58e2e804b088471c8e371c761c4c07d8d8704e6361401242219c6e38ec1fc8d870de2328402c800500ce01ec8fc8e2d039638bc08e8e431b0a49448a787b905a2074e16b92408397019c0c0d16b0dd503ee71d8edb1c82047472181811c5a15f471b857901f60dd471c8d871c5e38d42de840300860e3476b874b0aba16d207dc37d030238b4720811d1c8609ec1cb8e3b1c6a072c03380650dd638bc71e857920a638ec03383b30a36149c07d41cb8822102c71f8e3900e638d46c381951a8d060671d8579207638bc1a78e43039638dc6c38277030238fa0e5c281013e38ea0a6ce311c5604f613f9168824b0a8411a822081f3001468040d387f20dfc3f0409f9c82074c0e5405580aa1044718821f006e2ce491e40559b3a38ec00bce3305a20b746cb8e24802706246bd4005813e38dc002800f87f238ea002d207001e027c71b80f91c4a38ec00980051c51004e009814d20da38c2009c00f01a638b404f8e3701f238946b49207002e390c2be8012802f003c0698e2d01f238946b480e3050e38bc0c882d71949003e903809f1c6e03e471284651c7a034c716800f1c7e009c0168017030a38a42998d8700aa083c71886cf1af101560618cda802f03e471280d31c5a35a407182d7024a005c721813d0e8d005e09280d31c5a027c71b80f91c4a016c6b4857d00aa447488d914f03f6005c1b491451c7501560078e3f00aa389c013802d00ce01cc71c840d097a15ec06241bd897a1462092c1251c6205360698136824b034c716809f1c6e03e4712805b1ad20a0c13f8e431c5e15f403890d31a65034e0078e3f024a0a1471782891c8601c46b482811c62034c07c8e2500b6064436f814d037a030c0338518837b0154713809f1c6e128425e83ff1c71049602a8e2701fe00d400f8027005a00cc64f820104062c042c38e40801f481c04f8e3701c603e471281250fd2440c0078e2d032611ac02d8d69227649447178285027a49a2092c00f1c5a0b4401981250401003e07c8e2505ae027c71b81bd1c8615f407c8e25032611ac6b480e3240e003c89d41bda42e38c414181bd027b01547138035006601c40398e2f027a38e20ded20701f238940c9809f1c6e11ac6b480e30d5d04f62078233028e480202ac0551c5a03e4712818b00de027c71b8d6901c6481c71d83f905ae1d1a09bd2171c5901560198055026e034c16c8e30826f04c402a8137006604f414282811c5e38c411284a8827b01548ef4137813e38dc07c8027005a00cc03383f5080e10147218e3f0512082406282b9020210ec2bd4055a40e15e4720858d027a027c71b8e43080e03e4712818b00de) (ReplayFast.packedGroup 6 0x2483240c58012031201cc00900712816004904091cf002482148a5a1aa1e9a421c35912f920f64528a05063229f241cccbd06a11e8626d84d9142d18863aa860e8c0f0fec21241c389b20d64303861f0c421e840e147a38f4646923fdc5e5012209923bec6bb0baa1df430847a38ff61e8a41ac1df125520b61d58d18904f0c3c5e84771a0c21dc204dc09b009e014467c482383be040c67c43dd97920f745ee4821801249fa40ec0091bc6337c1148f64903331340bf4815832e05ac0d9480d8012044c62b480781c23b6a400cc6702511fde6b08e468f3f0cec1ad41d38852335a09ac5db1e6502f680582cc8177045c65d863d224502ae08b8cbb0c7a1162032c3130269018e2718cfe80c308347764027a12e124c31788e680371bec0ae8bce801345cc4068843001220d48b887d121aa0bd4156881906423f8c40a8839107a173c936400980360024406881900c601848b9884305ea0ab44138baf186a11fc19087d9102a1e341788d5b1e0218bc0988801155a074c416401b903202ec055801b054a0a6401380bd101a2074032884305ea318c40388a70bd217bc7a28838804f1fdc01340bd9032203440e801b053202ec05582a500c60b1429b85ad004f20e405e88268037207440c8027003611d424b8491104e210c411864b0cc61f443b6879f0206046c3a084d91042376c41e88070526199a3cfc81d092e210c23a8819104e192c33187d10e42318c4038321102a33e465981df04361e7a805c63d08b93f9e08b8fb89de702442f282668dcb178c5df46078bb61b9205ec0bd0176019403085ef0c0e3bca7edc11721fa448a779cef31fb611947f34dc989d23722804c4e90a753fd62e685eb0c1d0ec626883b09fc7018c03082f5055a45d2708c2111bb12f463219012913b10cc382422b8c7e0c141154107820e385c5e8901e820f041c44e8e109a3f16c424a867d0d321a6c68f4fbd8cfa18b42b94fb989e2117a7d9c5eb0b8317043074f878c5a18bc24a90909f07175c8844d199ef6346426f4a3d9486140c51e4ef580ee3bd23fdc7270ff53dfe7ae85272061397e03680731cbd33860379106897312e42068ce08027148c00944078af614f21b5c40706d53dd6038806d00e639fa7b9d04108b93dae2178b809ed31a1c31f8f65887610e401c4b6b86922daa6cec64b1d8128ae2f281ba943b28745158a1f17be36727abc543033614ea3c2c4cf0a9e17ac3c242378cca1f4486a8d11046e170a6acc0b11ab13d3e38382e89e8b16b43bb4f3d881e0efa080c43b02010eb603783ac81d3118c074401387ee036400987dc8b830f541e485c09e773cec7ab851f1eb53cee2908f5a9433137426c8a189e7313744c74f379286254423d89449dd710cc21d811a8a17138428584c49daf01c4135911c9d9f12244c64e8780e201b473e4e7789b20d648de858682cb0c5c0b24e6d833e103486080352405392e2eb87289c872ce42d44e41a17618e47bb4e3f8c8617541d84e3d8c863dfa71dc5d5194938e620f86169c6f12147684e358b5a467a713c55104ed11b6713842108d938ce0ad80069c630f341fb83729c5f2d0426b89f69c5b0a9412f49fd9c560c844fe4d05834e3412715d1dd09b6134c5074e2991fa15d2713c5d50b9a271213cc27904ea3e2a3c9c7931381130626084c688e310bc28184708703060c1c04e258bb24af2710c1831dd5166602185989c1719448f54c8d87723232645c5cd22651fee2e987fa8c47133c87140338066322a1a8c55d06a1021e2ae8086831b12443114007831a001a703c3c924dd34ce2748d3287db0fe41f64e058bca3f8a700c251215d37ce27791ec9b8f03248514dc1881e464a6dbc4611be536d63548f4e998b138c662474f82e61d3a3d5c16b0f5536ce036908e9b4306748684d738c5618cc1a785a50d0e35ca636c03118d92b262e78ac89b3b19148734d978cb63d92645c01f19152f662ed8bd89b0f176420d4d8589ca334a1d4c99d0751334626a8cd09af7146c8564d0d8b9e34326bbc4cd20b92f4e15b923697972f2c27d8bd29ad3014c8584381819647ba074c18b01d1019e0cf80f102e2019a143c287195d0b6616c8e0707120e141c08e0485b30b646b4838f0716382a6b4d0090722380216cc2d9201533568c38ff4920713ac84c4883a30a159a3c9d18912f11b9626a8359090a3352256c4ad0746481219ac3350f2517e626a88828443151c11090f10b0d11ce01585e5241510c60e690fa820b10a4325848509a6198c48187d10f9e1f643b687750f1a1d048be8473086214a40258185020a036437285f89acf125468e4d59815a145a076c0ed0651351e81d83068d5f175c3574d3983fa077266bc64519ad34ce2498458964b1e6c2a28560863f2c94331413589a204d418f4d119ace1992680c5511eed32f62f2912c994b0c5c38c42d985b24072650c6870866487c3f546678b9a199a634c5ed0bde31a264fc5ef1391326e18c807f09ba414412446df852a1b7a63ec4e7028a4ac25e2c6430c8a2f12631c1ed1831267663184811339318e4bf847b13012f0e5eb8bc313410a8626782a0956341d4659492b85e62d9245dc2c70c621a02241c63508aa1a7a23bc4771176120c54985b10b5e2abc558864f0bde1fd48f58aa888ef11dc49648bb8a3622ea241c4831255029605285a0986b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246c8c78974a2d718f48b540a58502029240ed1051039070e24281c2907313cc41c44718ca211c2669c4e119a535a623f8d68860317341804459a1d21162055d0e9015533de2738cf69f0f16c47c34c8d89ca3232019c035006548362a991e69cbf01bc72f44ad899612b219ac68f06691fa62ed87e8a41713bc1f9410b8096042a007c189001d334e34c8cd28eff176c3bf41c784ea071a120c5d504811f3675a87cc86174a041854c4d989a43b229cc7fb0a722df2903c315061e248a901d20315020c445955203862a0c3c53751eba3d60c5c187890aa3fb47948fcc90d063224928f7c9e906322972505ca830632282a8f6cad9062627a28f5c90d0626254a59bd1eb151a0c4459b51eb862a0c3c53d51e5862a0c5c48351df95020c6450451dda3ba281c18c8a7ea3bb0c5418b89d693cb279454683191429279618a831713c9476e4ac847b12b547168e28b290626281a8e7d1cf166e0c4c50a51d58c5e33fa8e7c317061e280a8e2c317061e27da8e0c6f507d146f64cc84dd123d46de91c922ca28b4514514500586d240128cfc6611e6e0c94589518da2e22c9c3eb518b86ae0d544c75189890225ba8c3cc2709ae28da8c2c2c508b945f63828308a2ef3c048b84c11945a1344608517589a224ba8b9c4cb09ae29124f5c9eb09b613344f649eb961a13444f5514fa422453a8b5c2b11fe211ba8b4cd7b22d2484410e8b54a2d3453c10e91599692132c5a5514fa492309a7b5c5ed1c492dfe7b58b7ea28f451452484cf1451451626884dd17f542b692290ad09ba300a89dcd1b0992231c899c45708be44a621a8ff095fb0c5458949f195fa0c5c4f8511783020c1a883d10713fe0c5c5995109a3aa18fa5c2cb910e822e12883c30f062628421c9c3931379440e2f68e0aa1a3155c1b78439222d425e088843514f9116608b80bb224607c422c509581fe29f4473c037068a239a2c1c1f10b052fe684b84dd17f1309626c8910943b2f7c50e84dd09a22f8a527cc2509a6136c5274c25984a135c51a4a278996288a432d09510ca289a828d051146e1364514505189b613745f54a1d8d1e2f7c8288a1ca0c328cc3a08a3ea0bb252c61dc32512e92cd68bb8c3a94f32cd418a830f14f12f9e9098be7099e30727b4cba109a62e1261ed0d120c10fbe1f784f918792ffe7b4905d17fd41868308a32a12b219451a500ba016425450850fda0a60e72587cb0f13c60c545094b0f862e0c6454547f9828e1fe2585c31116612c1e5838b0b09b22c3a583c4d509a62c1a878c311124943b616382cf022630d2873c80d0599438e4068c35059104160828b2ca1bf471426d84d9140d434e4f484db15e542468488b0f09ae27aa868c4db09b22892858c1051415337e1588cdea15f4aec47350ada48a29427a2cb7909ba2842611d1db1e8a308a603ca5509ba301a854c4dd245111660f48a04815713c408b8dc30156116421b8a7ca14717944f95097948a133c512509586322a225fcc4d117f12a6e2e685d91535424626d91e4a11f18042d0508783da15da6bdcd7b243213345605065a076419283dcbb3023541c6028805302fd30062e685d915a92fa65f48c0109b23092609c5e318252a8e2a98aa2a0d30a7c29b506584060a0413041ff83fe1812604c0f1061126fe82983ea923b24740d389be954715547f845c398be301c5518c090bee153c93685c3043a2d0a7f7cfef1359402e18a831713c1289e26c8a2697d3134c26a8be8966b2a2c1888b349acb176c6b24b5396a6402c189831914d5418e01b802303e5418626e8be6987730ec623505d89b2308a260c4c101e2131a828c4cf145d410e8fe845d09c6143a44ec30900562272820c687086618fa68bd18b1a2d40c618a8a74979f008c5e7501f99fa356a80ec6390aae404e22c8ff182323fc215cc2b505720c22805c31716a52d5626684d316a93fee267898e9a0b0c5c682410589f6041264dc5df19353fc608880389fdf11ec4d14fe389b6133452240a58cbe0a0c0524fb9856a3dce1848cfd05e104060a181009ed313542698be69ecb32043f04f45a3b6136c5264f05862e43ba780c7d121aa1d344754bb181e2046a50cc3d322151e863d08a1917613bd62f686ae9ddb0c944b44edb83d600e25e6c4eb0a852f2e5e584f90a062f3274bc09109e605ea5f8cbf108b13a4e27c8cdc964f17b43be4aef8baa427a4eac9d515de27541938b2683b307641184e4788222ce2721c4d71d812ed610e8fac8f331e643b48fac94371a741334a17942e137426b8bb4942f286c26a8a16817b117405e8437086a07ac0f280389bc702c406081b2976f175c2ea8bb6879b378c72183cd07923a4a721cfef07ae3a526f1ce971ff60f447f84819903205f26ccc49f1f7135e608b8d0a9ad3132c84a4d6199fa41c25f8c11717e1346640082f099ff18e431e8e4297e318f45f84cdf95ea0b32666c14b0f721bac67c400980123dca660c0091de932460048f68990300247b24c6d801235a22c8c0090b211f3600487cc880700242014c6780123302300c0090c01294e0048a528fc300243f0430b80120c2a580c0091601318e0048ccc894f00242534c618012437a62bc0091e09314e0048c60989f00246cc4c4d8012320261ac00918a52f760048c4e97a3002493d4bcf801231b25e4c0091af12ebe0048c9094fb) (ReplayFast.packedGroup 6 0x2fb61aa835717d92ef681c8bbc9f5713848dd4fa9a432477a4d1c6430c8a268a7c9ca051bed3e464e181a712f52fde26b8bf69ef3190c8d64f31923a25da76fc21f0735238e47184db099a245a6fcd0ad0cce48926f5d0ed03ca07ac8714de7a04637e471148b98b6e30e2434c8b910d122164428de7071e0e447e74de79bd60e2c6f34885910a37b2767c7fd069e16f2756ccfb03da18ec7e84e33850202026d6cfe51e623f0476f8e331d592b6e7678dac8037006c56d4e1d871a0e1c7e64e179c3a3de41c7838b1c2d3de67048391202939de1c68e769ee338247bc82111fa53d9e22b869d0ae92f6e2b9858d0aaa154c4064bbd977a107c5ed4efb8632427a4c2c97d083e261277cc1e119353b3e77d838d1df1384631e84351fe20b32173ccfd05cd375e2878dd317ea40aa6e9c421083a26526e5c9b30a0626ea23ec47d1d9d311685d8701140930c661a8fe297b316e461c447d891211f245fc62f069922e645c8dd7071e3ea245cc3910716374a45ac8b522f2372c1078f70916b3e447088f66912f261c4bf897d17b2260a442cf931fbd21a66188dd890a322fc45a888510d2214444b88b898633eac1c68fb097c32a9c6228c3108f22f8280cc5d9126d387680c8e1d071a40b284dc0350046046a84bc10305824422839c58f1671415624e83a91bf940ce94082af192137a66f3837f1bd106b606881ac9e6f18e431790ae9bf30e1c8194cd5a00237fc1c68ff28c4f335479b86271bf111f64e1847d136527ce2f089f2a0630b3431e845a9fc73fc416447a383c21e8a7b0c4db099a292a79bd18106fe37d2794c2c70592014c8394c278b5a160c88692ab0d3a0b146134e7787063ca26e1c69f0ada16d23abc7570cc9287e5f784d1143d35566aa85be9487135426784dd1485355638084ef0bc2370c1f980510012470c04980b12402426a5cac9d909ba2a7259fcb3f09ba133c4ee4b3f93ae134454f49fb967e137426789fa967f2cfc26889f696872e545ba84d1140d27fe5a184dd13fd307650484d1170130567f18c1d09a228ca47bcc1509b628fa42dcee310b6134447b4a2389a2133c5114b019aaa1804580436d9de61fec13f836c9c8317b458bc29924bd299682983e894c329842698a6493df27bc2688b16939f273c8f74cb7a30e134c26d8a50984f07a40044c03984e13642698c02988f01e4357c075218d15863cd876d0ac218942264409883e175c35785f919ba185c20482710312439261dc07900ea099238dced102061c6a56cc4db15b12fc62a4922923492e5626e84cf14192dfe90184850ddb1bb4187903093b70c5c18a921908f6276a50ec68b1439231e77188c6949b311c2688a4c9617135459e4ad9899a283252ec5ed1f0527a6829839a8e6b1cd45bf493383ca1642359c54924c61aca15dc2bb04520c1a494c5e1233644ba376cb0b150d0ec62198cb70dd903d607a894f13d203d61d880f51252198479b492981ea24f41d88475128a192c68d89470b9a48cc484831721e51dae2e6909e8553173c84f40f5972a0aa41d8876b246603d4499464d8e02390485d909721f103d632686650fa21f4c8f284750c82346c52e85d31ec2132422b845f01ea10d4494870114fa390252ec4751a364794483892f09a217347b04933a4660aa432683b1124a24348fc85d308ea346c87989708ed70ec4154923323fa193433287d10f3611d43b585d31ec224cc52e81df234a30ea52ec3b108ea42ec31e8661054524ce33287d30fa2190468d89299252478426889929253245c79989108ed7193433287d10c82241c49991e10b9e24a47b08d1d22e90aa61928a5d05521dac3268661121a25b456c84db23d61734760476b864a1daa593c5e5164d1dae52e82a90c9a25b44ba85cf121a136c3328ec11e0247aa154cc8d0ed6297432683b105522fc418b8e77235226b273bc4750b9e3b042688d1b130612044d442a9855230ea3b5c975076246244b482a98a92173c3b5864d0cc20aa23b5cc8d14ba19341d8876b08ea0e4c2e78d1b0f8e0c5c76084d709a226d23e3c91908fe24523b5c97308fe25ba154c7c720aa0aa43b54c8d83da484a5f8c9150902243a52ec661076211d452e8b95a33e0ec256cc1ed14d12976278811717e11f1e33287d10c8215248a887c687630ec44a783b113d30c944bc48778bc236121d8cc41076248c41538a5c876331045ca92310cc20bd4320887713d219a42e687d10f3639dc84182c723da2b6491391e107622bc457b8c8d22d6434a73bc1df03da469457d4b95972a310614c8666972b48c433082f5172a456c57d4b958a92173c33082f50cd22e543e881df21aa3064620810315e639dc916523b986a0b1a918c32524620a9c4925231a462198491cc2f522b52a0e14a8a82a46f3bcc40387faa467198417a8fdaa46330ec32686630fa21e6c8d281df0cc20bd48418054a2a3109c6fb411584ca4544133410f822a043c631522d8a722bc2613cbeb09aa309a5c3ca81170e1fc45954ff5861e0c545364c5394fe0c4459443cb99ea0f2c7fa45719d6a178c2b8863b18a548a60ef8538984b136c6125219862e0c544ec4c53a596314a4e7c317062a273a8d5c5d32355485e502822922a52a8e7bb8701154521be43792431eee2a8e55185be944f289c5105213a2321f3413b863b029948462f18576a31f)) (q (ReplayFast.packedGroup 6 0x4842552c43521752a767c38d1e846f174c11b489d8c7a2272549cccd21c108ae8b0822a857b0af46044a818ab2407252fc18b19c1297627a8f3a8fd313643f449f5852a326a4cec9c108fe26c24c7c26d182d188631084de8b8317b42e0461f8c3e3b0249bc5ef1f0524d61ac8566898b01dc03d84c491f702c42a08cfe90df17642eb8a7e8547013c151410f8c72043c89147418b9a0f8a38dc27d00b203540c38e30856f0adc69c451d8a1e400c7fb8fff1bf60e1c5e5444f931e11ec4c844498bb2175c52f441b8a3a183a1b2c6f913aa0d9457443c589ba0f820ebc1d704fe3ad42448276854709843a580af046509fe0eb866104ee15442aa863b247209fc2f190650c5a3dca13fc1d704ee155431d86610aa218b490985e320ca0b3491c82a305e203bc08d804f182609fc13242a399060bc20ebc1d708b219841e29281055e33e424485730aea172c2f0871b0b5a0a8c227829f0cd21f443b6841b089213643a08a7f18822a923a0c4d90cc20a541538bbb093a221220dc6690fae1aec3a0841b054e2fac20e8bc68e832a4c54e8a5d15651c6e38d82a7193e229a38dc935060224da224c1031da2489c3a08edd25910f160eb84590cc20f142a880f5055a2d9432f82cd255615d42d686950bc20ea433487d10eda112484b84d910de1c6c536486f854e154e5bd8321168d113e55382a715751126224844f06422a02227c321054e2e22224ca6f054e2d3a1e2c1d708b203d415682cd0206112460383c4889313cc2f08f77252212221e2c3c50892136433487d70d76113c2a9871b864229fa2a9c6471c3a0c841538fbe889f2ca45368b3b1c49112692186690fae1aec3e890d50eda113c22492270c4a2cdc57f8fb314f1122631d85530aaa439a1e2c6690fae1aec3e890d5205a2e1a0ebc3c50aa203d432f81d7055a12248798e34891303d414f866103ae0ab424484c3893a0ea495a88b4891319840eb8b53133a24a4921922721be390482843c583ae03d4156866109121a2467c90d306122ec402784c30bc20f12261d1fd10dd12260eb8c0703ae23ec2f084890cd21f4486a8b53213e13244fa8b8709b640dc509448981ea075c47d85e10cd21f443b686611eee18cc31c82ad1802323c86684f5059a1c6c93584e50912130c864913e91f72d4c4329243244d21be4329243213d12262e59243078b13940dd83c483af03d41568aa30c8e075c32f8551255616b4820857510de1a5434c869d11f642bc2448dd71fa1075e0eb83d9961e0c044f241d781ea2a8c0eb886f1c5e0ab4166811902224a04631901f07b211d47b3862f060e40ec17843d9a13e38bc33083d9086637dc6fc829924450f6684f91710fa21c841838b43167e086c153841b19720f648a24e2f96a6427c82284331bee38bc190922283af03d415682cd02320444330910503ae0a7c2db8536a08b41144fd51058b6e15ca879c5830d2a41ec1664e2fa3ae38ba432c8650602414280cc5cd20311abe03c8d8f0d3a1aba876ccbb08b23282872c6eb1817402440c8051181538b605980a9016a02dc89a8536863f192c18f41d783ae318c05a82029bab318c648427f84fe483a0eec1dd0c7d2a6603c8075015202d471641dd83ba2812496c92d127120c654c89ba80af015c4188dd4951f0a645475057862e074a70ec5d91c391e663cc91a48e0b0c247e68704a013224c9584f79a1d2045c05e4e67926600e217fc78321aa1cbc95782ff20ad2a3e14a8a8e99eb399c516842f145d229667a88a50cad399e2158429147530c60a682c703ca30c21ccd053073135560318d54925b24c423f892c9c3b0a546884a4da2e629326f4c60111f51dce2ec8772999f333c70e8de887e345241f84d818042024a458cd81116247d21eec4e91ef240221abc35707b9201640888051cce205a869caf51fbd374e3a78542930b374c4c250c787e6013c04983e901624492857cf790a754206027811a85cf0b9c184500589364012822c321168540e62ee89d69417100419f49db8cc23ea44ed847b1415301e33091db06422c4a2e1cc070b8649b426e8a569ef315ec693461f8c3e3de24fac7d70d7640b426d832113e940de50a8d91952e3642811c5470b0127d681189f5140217bc7124b87970e2e22816cbed1c4a2cae1908a6e93eb2cac26d89f4a047274426d8a6e93b3276426d84d1155527a64f483e894ef17542ec8a76898310cc2718117098127664ec84cd13b92d762698b5c96632cc42698b2a969713645a54ff58bb217545444fe58bb6177453f4fe386ea223c6624fdf86123f343dc4fd1907a285c8224fcf9242135c4e14fcd817e08b41834fc1a1de1cca7d8c5ef10c93ebe1ac911f0b0d3e466a583088ee70c543b9406780ce0c227b0c09114550ffe1ff90368413030c1044f558bda27327a8cf91124136fe7a88f55071a36fa421c97f1086261a693cf570366150a640c1191f252bc626684db14752b7656e8327064a2ca256ecadd06422bc2629cc6f21022f9260ed1051902130a605c819012e02b485f457f8a8e15fc693856297db17b47d748bf8aae22fc2cf4b2d8d0e459a57fcff518a5279e011803700f6324436946f98df20c9c57f8b2c93b7276c18a831713cd09868e4826086af2fb41ab8c2c94733d8461084d114712b6656c8c1c97832f04190832515bd0d5e1a983571815) (ReplayFast.packedGroup 6 0x2a6471685b5188a1e1442848b1815202cc0d9802d0256007408d88048f9b380465941d582fe37e40be41c9839216d417a81d5057e1f340e481d503be1ff445841d58ad60bd42da81d505821f363c286730e8e041a0eac983059a07543e64983858216d41a787fd0b7a41d418389d492fb1aa482748b1930e25a4568898a907b116c22f862f0d3619f23e6c5b51d9d1c760db85a78036243a2bbcbc3116915ae67c805483930bd42b581c90cf619cc5ed82bf0e8e041c151ceed127d07262b582a30b4e0afc13b82f50f0a07243548576839307c413b82d513aa00ac63e8a6709da150c29d80c3039115ae15182f50e3a19ec33c86730b1a0afc3a3810704ee20f454d87cd0932275413b858d07ba1e843fe81e903e20c2409888b10ad647ec4c08b11130522c63898c910e091f363fe834f0926018c6aa8a170a1e2f2c458471d8b4e0afc17a871d0f0b385c16c86710e8d1c761518277053e169c0f88d950e3a275453380af15c2243c049801a8e3b0afc0f481f105ea19c42b4863f19221c144ea45a785461c7417a8cf90f0a0b3431d81d50aea1a742f089d50f9a2f0c2d347cd8a76223c16c42a385ea0b0416282a3021a2f6c08984890ce219ec3e685750e8e1a742b9c2d90ae615de01589d48ae741dc0b5830913a90a8e16282f5054619ec33985770ae6178c31c829f1faa14da151c2f5058a0a8c3c2c6990cee15da151c2a3058a0b0417a8fbd0ce21d1c1a782d90ffa1e1464685551786081470f8f85041a3ed23c2c78515ea2f0c102897c8f0b27cc68d8bcb0f090f762f0904c85470bd416286a905820f7484d8af506ee0b6467d85e322fe413c1518067060e14f4113874f20da304a67dc2f5058233ea71bd0f7179a450267dcaf519f6138483b8ae1045a385665989d499f7434c4ea43dd9a360f724bec29f11691e164c589891302260c3c2897c8e3b1c7422f427799f607b431d827680af015c7b745a7930a169c70a46a192ea408c4bb4415882a1a82236c91b12ea11b44de4e358b5619fa29fc4110a7d38c60f68b6485bb197415690b505ba07a45b24e2f855a197416590b5022231045b24dfb8aaa37ec6fb4e1d8bc60452226c4f9089915562f1855503ce15d26fdc6391dee28126fcc1971ac52db620e8b6c9b9347046674db98cba1aa433f4cff8cba33fa6cfd25721fa240a6cec0b1247d360e2a7909c9aff13d43d74d398bb217bc69c4d658bb234e682c87429a3f17342ec8a8c979f2f3c7f84d1389ba344a684c6431ac933fe3548db899c3294c666c1e519211fbe0fe87ee85970ab416590b505ba07945b24c9f8bda1e6264dc973047a27025fbcdeb06de0e72165c2ad181e2fdc16586eb18830ba46c182eb017e04a2607c2ad16ca42d408985fb05d114b649286df12ed14a6296902f0a512fde57a82dd85d60ba416e8c74977b143c5fa89851f012e968a483c288fb143c2168bbd08fa127c81547ef8cba303a210c97912d225cc4b784fb084219443f74b8b9716134c5d24479885211e46bf46558caa17bc27d91f4948713bc1f44a239486288a513c2b504d9288e5138a2317ed2e1694c8b84984b2e242698ba2983b02c476f4c078d0e3d92600c541211d0e661cc8322978f197c1568ba79e520baa5c8c08f1455210e2ae8843130a40425c1c4d917052e1e5058be896771e9c3f98b3a970b2e042658b828b5316a41cb85a0964b45ec85f4a5589e605e4763846e945346c45be49ff8c7249f24fcc2f5186127be2758dc9092237dc4658543245643dc1f5434da2920d3211bc6470bda08da4cbc0db20d5216e4f784d710b5231e46384cb09a2277a463cac109ae277242dc4cb13d9170e71b8d7702aa3422226c4fb147502e60eb80b9132e0f2e1e581d70172175c347910720161a24157928119f2191c08180f50cca1f443b690d50b860c5c51f8a5720c209b49369119029a29142268a548b87191c33287d121aa1db407a8cf902064a04157868917222ea45c2826d24da44640a68b99174e113677587e08797075c05c85d7118e03d4156844d187a2fe442d84dd08661a1c52b91710fa21f5c86a86bb0b86053488c87e1079629522e1cbf90d0e30f4219885b055a0c844ff8d5b0382051c3f085c2918f075c05c85d71e8a36745c8444d8bae427a05cc0b9089a231c8bb8978918f47ac05c444d862e47ac8bb891e85470a8c08a425786b2113205cc257017213068b88f011331095e2ea88c701ea0ab405c9171213e1f4486a82cd122213444c984c104ae46f2463c0b9164a231c4fc9171213e3c0482848c79452231c8b88f0113ed2c960eb8cf093f3427c86f84db06422cf2463c321140d02e64fc80f5055a176c05c8b87118e290c32391710d0e10cc3e890d5215a018c6b5811102320f3c5809115215102e607a89f9170e0ab42ed91710fa21f5c86a86bb0172451c59285490b8102e626e85db1a3602e42488355121d27e64fc8b8722ee41424fccb8709ba136486f832113f12c965699146817302e45698a5922e2197c3e88b2520812eee26e861e972b12848334b878bb6427a5bdc2951df12d1e6128f3912251e16217878496773fb42308d9e9087462c42149d7972a136426d89d69653040c2b04abb89ce3072513ca43144d0ec627183b0926700844994ab38b56440215bc559056d288e2658a228ae307b42b84aa783da))) (q (q (ReplayFast.packedGroup 6 0x351a239c1ed03ad0836106902288db0bcc01341f5856a17dc93687b11b761e5c0fa443da1aa1ef496144218bba1d0a1edc65f0aa216ac17992891c690f0e2f6883515a10cc614c829515110b4e6c58e7d070e3a02144c6990961015e179805685032b2c0d38a88845f00ac117412d999204b212fc02b1a89096688891648483077c60c42218c8a47a2102c6430bbe1e6c390872f22160f6c12441dd892243e20e4c939043a259a0d2c05104ba07ca0bbc58b1ae905961fb83c90f9104ae0218069232203447a04081852a0a64492406192920c944b9405780aa16ec16282c10cf619dc33880270b6216bc558806101020434089816508e632cc45a802b025608a46298057053241744b9896d12d608844bb4081956205944d181b715ea426c09588b50de2463c040855b176618fc83d843d009e381412f91d1043605da040c0810a5a1b7c48e4177a31e1754328855b0f2618fc47585490bda109c3d890d5213a1e5c3ce8b3b13e20cc416986a080c30b0402a867b0cee19c401385af00c104ae4a2832512dd0186033812a80af015c2328ee900c2368a0b2cca317ca0e6a095c39b0a7610445f2408188ee24c2016d0271355009e013868900a9009e17a802d0cb602040138177025615442d58165057e09040e4863f0d361aa4861909524e905962d5858c8257020417a8027005a04ac05d8165224620f431c86790481059633d8fe68257020417a802702ee00b432d812b057e059402a8ab1039215642ab86391042111c53380c316721c442d1416585ea19ec33b802d02560afc013805503be059464c8bc308e6375c5e1889682cb196c276820503be32cc10d81dc8267096414f402785ea059433d8081005a19e409582410aa2069401381b70aae18e415f81df0cb6018c23783c302662ce42cb80c30162104415291c70e3a006c5fa89111236326c48b9025123d04ce04082f5005a059433d8679025609042a881a5004e06dc08389d515621f342d181330b4d090615f865b0e26072479b8dbd01862ce20d2c165093204ac15f81df05ea19e433d8081005a196c1208b39018602c46f18dbd034a13ac27091c71946015418481310b4e006c67a89111236462c48b8565123d090601682f50cb602040b2867b02560afc79b80551562168c2a08d15036632cc3888e010496041c2d341a58a7e2ce20b2c16502560afc17a802d0102069412082a284b732cc02a42419a0e196c22d82d9167203048be8054834b069417a8677005a04ac15185ab04820a7c329888505321082120cbc30b56077c12d8e05134606dc2878bf5202e386c7ac838d08da09043c9425b836e210c8c78dbe84030a6454141a585ea00b409582bf00aa16ac32d81df1ab632cc10d81dd034a0b6429e8c7f210907764c58c9f130d06966f18b3905b104ae2b5808185ea00b416082c50256069433d8679022e1264955865b02262efc0ee8ab10402045c040863f11ce41e42418fc705020a248d8860504b60faa241c6f516721044285836598f64482140c11711ce41e432d808120ea2efc7e382890bce097c8d8860504b705bc28540818c72294c05a8080840343147eb8e330502096c15280b103620d9463341dd8392080452941c98c7e239c92d41a582560b0417a802d0cb6072433e869b0d52363c529863f11ce496c55881a483930bd4016812b058a0b0433b81c903ba1056558805483bb077408b85770cb613b4102c2d91c8e14ea0eec1dd022e08142bb436589763aea102c4ed20ee05ac6ad89d483930bd4016865b0582328c59c82d9025600b48628a5305ea0b040ee865b0c7e328c59c91a711f60472095c5bb058a00b417a812b25020722100d0c50a6d072601780b5040202a454c82a50a6e16ac4088817106e3b9c405412b858a0b0417a802d0cb604ac33d82050392446408c8de88393426c0e483652136337c083908b0186080429b43659946422c0834205858a4aaa0e4c499039225f483481dda0ea38520e4c7a108ea040c5db8969130225fc82b890e825704ac0b241a59c2e27520b2ce17054504ae17a802d058a0b0432d85ab0cee059488c81190c0218fc8209129086a120c0d2812b03920aec2f382d90dea422c6ce83ea8393196c88c81190c02410431f91290906072421a82d9110a164c84581dd10d2030c10290a3045d08161058bbc839344dc16c859322a504ae17a802d05820b142d5867702ca196c88c81190c0218fc8209129034a120c02a82bb0256179a0d2c9d5060e45f483a80c11a2a47520b2c02d058a426c0b28bc303920a8a0b2c2f5005a0b0433b805502ca015432d909b05b2019c2c985852116105429d416585ea0b1466f86770582019c83b8ae11966059465e822c82cb0b0401682f50b56019c83b8d5b02620b1466f8ae10402069433b869f0b962f1408187a1040a22d458c8165121d019e27080670a7a1eac6ad420585ea19dc160820514e6150a102c067060e201c29e41c985b2164c8458ca3116904ae16c8e370dea0faa016c02d0d12029c1d183650ded00b617a81c9005a05dc16290c51c5a19ec0e482f5005a05dc16282c121d202d40188377005e081405482a5153222d45e184ed0ae500b60e480b3250200b4095802f040a02a40d9880505ea072416287850cf643147164785858a0b040e482f5250200bc102801d11623b8c05a80a9054a) (ReplayFast.packedGroup 6 0x1b048988f9d0a4e004c05683d700920594014838c811308e4762405b843a02247cc80130162016c66d8f3e80b739bc6e88f9d08ea0dec02d86cd1f2e058e6e386c10e761afc35a803d07ae1f0c63b83ed00521e7c0b081630bb2074a10ec0891f2e05de06f8f8d1ba23e747cc83f9018e02c40578c850af2182c3018fa4811334ac05880131f460e5c839888e80273e740588d2b1f42004c291851f1e7e3e7c0708dd11f1a02247cc8c1b072e05dc1bc91d52109022605680af01623e747d085231e7e2ebc7378477015a02bc0588f9d0a463cfc5d78e6f01c23e340448235048608ec7b18f8b050e0872044c0ad015e02c47ce85231e7e2ebc7378dd1007a01640708f8d07f6031c3d286cd22360a3c1b984fd07da3e5a009cfa100260eb4737405b86f61b0c6e3401380b63e647d08f9d01be3e340448013043b182c7d240139f360d0406e8f3f01be3e346e8805f1f3a3e841bd85e91f2e010c0b283c90eca1d8c00982110e7a0ed4135835d0f32381a044c0dd1e7e062406f8f8d00be3e741fd837b018e02c404484250c160f1c7d18fa509a63e2c76b827122360872269d13d1e7a34d42c489e684e30cec7cb421d9f3a037c7c6860b1f4a37443d485790c11022606e8f3f1ba23e741bd80c70eca446c00780df1f1a37447ce80b104e209ac7d28f8b01120efc01b833921f61ea42bc87e28113037c7c6826b1f1609c40448fa480b73e8402d821d1f360d0c2698e6f01be3e34138826b1f4a3e2c79e808981120a1c5ea44d39f420eb66e88f9d07f60dec06383ad0d8e1d4c26943ad86f6371a10ecf9d07f60dec1d687650ec61b0c39e83b50a7e3e3406f821d1cdd14fe138826b1ba20dec7ce8f9700860f2419e8e0706ba08443cc43ad86f63e74063842507923e5a02dc05b1cde037c1d68f8c801f01643b287610d86003c0018068875b3e743058fa51f46162c304405b9f3a3e841fd837b018e01b41d68eef00b6064c3a8853e875b3e747d083fb018e374402c8555075a33f4784455586f63e74063853f8ec2134e212847787ae3e5a1cac235048608ec7b18caf1f150e3676282391f350dee7cb8f9d063b0e346e8423982a6055c78480f10729011e7648047046a08ec7b182871f1508766e38dd0826f33f477741258c8617543944113824a04dc0898235005618da092c125026e044c11a802b0e220c842aa8125822608d414f821d02262e141498235026e00ac8a791690e821bc4092421d86f604dc089823500560a7c10e8b310e260a4c3a085ed063a08e423b85ab069e0bcc7e5421d826e044c11a802b053e0a541908c25043a1d043788b8a86f7044c11a829f06f61c4c089813703de08d40158b3105261d042f6831d047211dc33e834f1fd50dee29f837b09a51c761798fc886f7044c149813703de08d40158687053e087437886ab05aa044c37b874106f51bc632e82ad05e63d3c7dd453f8992432c0f78113026e0a5461287410dee2e2c7b482f30a7d134e38986f109a60c845c446f18e260c845d141ef83de47cc09b871d160e0c84378471d864a07ba341c65d05e60ab45b290b500a61a0a378cedd0de11c4e09b8113046a00ac5a784d316bd1c4656f84d315c91bde14a87a28d430ee4406447796ba2d3220dc68b0bda106c93841e7869e401a089c13703ce47cc0898edd03ce07bc19086f08227079c08980f51809079e08981e70dee11dc3508b848def17942cb813688ef044c0f3832108ee1a8634385e5044a04da218c5e504490dee61684d318b90c765a884d316c1079e09b802b06f60c846b6411383ce35b40898a61026e00ac18e837a822710c409b84c90cba363c4958bb9055a0bcc089810d0d07310417982ad0d0e2c043f78c0683cf079c218455595e6134c57c430d87722df20f3c1371bb6079a0f7cb7317062dda0f3c1370d062ffc2f181e7160e3adc5f486370ee2300c1d188a483cf1a0c5ff84c9026e432c156865d061a155437b814303ce1a846ea41e783ce07bc6ea46f78cba1bdc0f3889311fa324237bc5e31c511a860458e1c861b051415a830d006623f41148ef71ba91a0e341865d0992432c09b892b055a0bcc35081df170d1bc63788b4b16811bc62698b0a8d4319744958bb9055a014c6704683826e2c1c5c78637864e0c9459845a58b4216942099192886335ec09b91f30122179426483f2850710c41418a2888633bcc218826288ef2d548ac43e385e60eba1bdca6f09a629d212cc259084109fe145837a83eb29f413f41379c5604dc1929090826f38ac0fa81370d160a641f18cb683eb0bcc23b8c23178e197452789fd0c9e151c34581f5196d11de8e884770cfa0bcc31b467d8bc23ada31bce2b0532293c2f7900720423f2223bc4c914621a1c8e885e10d3e197433a867713fa0ad423b8dba8c67197417982ca8acb196c33e42658d2e178c132856504a20fca2b2c6370c6618ac31a856484cb18cc7be85750bc607b46a682648b77027c3ee45758b763a5c03b85748b7707b491b45a78d12436c86045758bc607b424485748b4717643bd45978d1208922c6cdc50d3d15de3218b7a8ae719442f692528ad703443f345658aea1a5431f455b892e0e822acc4a10a1d12de25b850e8aaf1a3c825453fa41a3132296c5d90e85142e669830a89771dbc0138d7889631a0432d85b48907124c7f344778d06)) (q (ReplayFast.packedGroup 6 0x3e6c044c0890de902b68c885fd02c9011e0148ec5008e3bbc0728f971f3a01267cf8dd123221b0486c8d9a808f011c0cc8f971f3a146c6958dd12322087436383a10ea605947cd90530b1e161440040479f2e3e747cf838b00523b14222804b0a7a10440d0804709da05e428c84a1097a1d547cd40479e7e3e5c7cf80291d8a11140148ec519fa244c0aa8f08805300a407580fd1f2e047c7cc80491dde03bc7ce80ad01d2374402390811cdd03a668d8ec30a7a068485e40499f3a3744024811f1f323e5c695811d07fa02147d240499f2e03f47cf8049071e3742024c1211e1203a46e88f3f1f2e03f407580290a36004c02486c50e160e047378075009e48fc3a5811b154a45ac61840e99f2e03ac01480131a5603a47d085351f3a02b46e88047024639ba074c1211e1203f47cf80e921121b146e88f9723223e72091d23f209e1d2a090c0fd01d604843d58c7b1a360322090c1211f42064c07e8f9f08c63e5c79f8dd1008601240ad86bf21ea048c095c2d101e9048607e80eb005231fc36b8d250193046c02990828093010c35b404781fa3e7c1c88dc70d8e1d4c362870b0d8244c406480eb0052146c21283fb07fa0fdc7d08fa51f36377403d80471e123e341c080491e7d03f67cb8f9d025604846e8811d07ee03f2095c08902433e6408fcf9d1ba20fe47cb811d81d600a428d80ad232217f43e440eb8052146c0a980eb1cde05cc0b78f3f1e12060c7cb8f9d01b206ac079c7090d8646446e840eb9f2e054c6e880418f863e72016cd230301005635a90f506ce0054090402980523e5a007c18901b21d943b3800f0d861c2c6e38041035a39bc1468f6322563e32014c02d1f3e3e740148fa10a3e0fec0758f3f1ba246442cc86c702a61d4c05687c881d700a47d0802d1f3e3e740758eef08c6147c4d540eb802606640754029802600a479f819b1f3a03ae6e881a9036900a601680f300523bbc0d0839b0822145a014cdd1030a3e740168f9f0a4e0364079837d0026010c8c880290d8a1b1c38587531852054c05687c907fa0a647d2811d1f1900b67ce82391ba23e5c79f80d901e60df48c886c70ea605dc056802d1f42148c303402d805a052a056c013078e0f5c3a58e6e805b00b40c28f9708ea03cc075811f015a39ba08fd1910d8244c423a837d02c6055c7cc8f090822067c28b40ad815a3c1c84d8f9708ea03cc08981030026013c3a58bb1186a0f1c78482c70256056489581d30c1a3e32075d1910d821cec35f80eb21ea010c02c80f306fa02b408180131a52244c40189190f8639bc027874b02362ec41e380e31e12047c09c8659045640f20bbcf971e7e03cc1be81530f8639bc0b78f0900de060c0bb42399f3a3e5c6e881b70353054c0b981a884571ce419e8e070a5e0d741ad86ad0a9210ac76882ab0c5106a63e18e6e82ef03640098dd100b2010c8c881a90d7e1b1438581ab08321d441348291054a3e320adc521091a1ada079c0f3015a2f0c7cf40f3893202b66e88f9d015a3e7c0bb815b1f323e5c68d80f3043b4644363875302ca03f20adc0ad1f3e3e741c2817702b626020bbc0ad1f3e3e747d18f971a3608747cc815b02ed08766e891910d8e1d4c07981651f36414c833858b078e3e941fe87c882ef02b468d8f9706fa3e7c7ce843f02ee3e646e891910d8a1d14079848a82ef02b41b0839a82b711842328fa1029731c477740f38a4e147c79f8fa10336104428840ad9f3a10fc7cb80f3015a0f1c6e8812b863a010c8c886c10e761e7c0448f9881e73e7409583c701e504ae7ce8f97063a10fc6e8804323221b0439d879f06b63e6419e80fd8dea3e6a079cf97002603ca056c0ad1f2e3e74009899101e70f5c73781170e9502b67cb8f9d087e03cc1be80891f320cec07e8dd1008602b48c840fd9f2e02247cc837d00260f4c1eb83c907aa39bc3a7874b1e7e054c0b78f091ba2060c06c8d29008646440d486bf0d8a03ac38581ab0a463e846388eef08d2357485c830f20bd03ce4c28f9c815b43743604089872e3e8a02dcd2f1ddd01261fe83fb1f4a315c7d0403d87ae35c4024401380263e8435285411f49004e1bd8f9d007a3cfc0c38f971ba204ac02186c12262004c02480f2802715ec0448e6f007a3cfc02d8f0902aa3b1402780131f2e05dc1bd8dd102561afc39c8f9d015212842978f9b068630d202dcf9706f600f46e8812b0d7e1ce40ad80131f3a02b407e814b1bba016a044cf9706f600f46e8812b0d7e1ce40ad8f3f00263e74056815701123c247cd80fd02961284297415b82a63e5c01e8f3f030e0dec7ce8dd100861f0c079c1a91cde037c1998f8c8113057404440c79c423c2201ecf97015202c40578bc91f1a02b45d78e6f1ba2004c318863d06f63e740638d2b07ae00f478487c31d92056c11a82431d8a3d8c079805318da1fac19c855d230500f605680af01622ebc7378f9d07ae02a45e48f8d1ba20dec01e8ec880b7128402d403d802618ec318863d015e08d411d803c80b714bc7cd403d84563e2a014c52709561ada009cf9700b63e7c6e880291cde037479f8f9d0a4e037c7c6801306f605dc09586c70ea6182c0b28fa51f360d0c37a8b590b160e82014c03d015202c400980af00523cfc5e48f8d1ba20dec1ca8ec8807b11dc7ce40299f2e374402d8f9f007a0dec35b86c70ea6) (q (ReplayFast.packedGroup 6 0x423a084c49d1c2d03f614f8ca325020abc8e6911701be093c125822919f203e40578605197638447f887b9017246e47f18c691bce263207cccf9241624ec07bcddb213503ae2d59138819f17bc92f403d819e00f2056c0ad01d2124408b80630a1d02b624a80ad01d62732079c31512f503ae07580e90922125405689c3136603cc1d18cc51376034c21784cb1bb600ac49c8967062203dc3da87690f12049425685e1138d03de3f889cb24ae271c7aa8bb481e702b424a85cd01d603a424889c313663d5432891031d72435c3d787f31376272c2a490d505b6271c2e28ddf039103ae05684951366124427d89c281d302b424a89b30922270c27d80ad092a11d4248892101d2271c4e185d50c8634144bd40e98922125405689c3136603a44dd84f71f9e248423a8c8d0a1e24e42ec8319052a03cc3c1872f01d646846a98ccb02aa348c3968d0e81e726cc32889c3137613dc3c887f319ba03e44cd925718d103ae27b87830e5e46846a992351a461cb465a81571a1d03a605684950922270c4d980e90f1e411c88189cc81d3018c05684950922270c4d9847501d2487c42381e9022200e427d8cdd10ee266a074c0ad092a124423a8fcf13862a8c8ca852881cf0f1c1e540d589de124405d81170bf611bc6b081c4815b124406a89c108ea26ac66387cf208e1f4486a8833105e0df43bc80ad24e217b433389b507f613d413780db198a027c1d1876109be10941e380e681ab11d432380e90cc61f3c82380d501d6440c950899924ae2722075c475132226c427785e124ae36444d740d588ea03ac06a88251362191c33187cf208e13fc3eb86bb0fa243543cd91a5015a23ac9388667083641248d78423037e0bec280836281ab11d432386630f9e411c0749103254203543438ee3086626644e480f500c64344076cbd31fe1035623a86470cc61f3c82385ff0bea440c3e8878301ea0b4406a89b881d711d432386630f9e411c4d69103138903a62488475083e13542eb86470cc6489c84987d10fae1f6427a8bf509f61d6c35d878d198a20a44128e390bf20e8c19a83df02c21022073c641092226544de81d703be323422c893113ea2462072c79b1675038e2d5856481ab11fc6b491a109ee10bc20c842314be0c7a069c831139903368f38701021d032e4658119190200dc0f2923a818f032c0668f48818b0fcc04991a3148502b62e685ed118100b6111802c813319243ab8580812b0b8c2be8dcf0e91022609e8cb280d3197471889a107c6022403482ca811338c471790b50112197415685af17ee2e9a044c6af1e0d01a65b281eb03ca42d45e3810d0d5e301c3f090e3068a2f5c24c851c80bf0a642ea8f6d0e2a1004109405b85e6012e14b8315046a420c14f81df1a92168a024c5cd0bb22b32023d0831a16302453e40419fd6388c1088f88807f29747bf8f5a8027406c75983d12051003e7ce800f1f363e5c6e89191015a1afc360851b0e72004c29784f91f4100a639f8099021100561c4846500d2005435f4013876a1564297400f80523b140248f3f001e0104737400f80923cfc0098fa103123e74009803f02a602547ce80491e7e004c7d0852307f603641e3805b084a003c6e8401380263e640248f3f00523b1437a921506fa3c246e88e210942011a01fc0491e7e03647d080890a4606aa009c0491e7e3e740148ec51f2e00fc784806f01ce060c0aa804b00be004c134827904de3e341268d810459017e0148049007e02541f2817880970fe402f80d9009603b201fc0c5012a0f9c1f2803f1a561a7c2988512818b02547ce8f9706fe0fe40248f3f01b20f1c0148ec51f4202240c48523035610940aa87651e12446c07583ec812b012479f8f971f3a036404a83f50816103c7cc8fa51ba217bc6424095812a3e740248f3f00523b1402d80c51f32419c8a184a11e1238846e840c59ba23e7402d809500923cfc0148ec5018a146c28987b31e1103167ce8f9723221b1438583f900be02540248f3f01b201ec0148ec5002603a40628269018e06f478440c780de060c0aa856a812b012479f8f9d01b2004c7d081890a46022404a81aa811303cc7cb405b9f2e0df41bf86f51f31012601f8f9d009202247cc40499f2e37448c886bf0d6a1b0c06a8059007e034c02d8eef00920664784806f018e063c7d0840d19b5031e1fc807b0026447413480c5081e17c47d2405b87f200fc02d8f971ba2464435f90f50d86035402c801302be3e84299851308063c24134806f0316447202dc0291d8a038c072805a809303dc697403f80523e5c762803f1e12039c7ce802900923b1201fc029007e3e8425e819f018e054c68590e0818f3e747cf803f1f423e5c0148ec5018e3bbc07287e50dc21ad464492151f31031e01f8fa1033e03dc9418aea807f0e8c7ce8dd101aa00fa04ac153012901060ae8040808f10441a19200807f3e7c7cd807b00523b146e8803f00b2004c7ce83910a3e0fec03486bf0d8a1b1c35a90f50e8a1d4c67384251dde0f1c07e8f97088a36dc2458f9920ce128468380c7018a09a4284804711ae1d4207ec6b51f36102c2078f991f4a11842f7836a818f00a47628199033a031c79f40419ba201047cb4095812a03be01183be81d711ac09b40e980523b140d0819b033e3bbc79f8f0902aa30a2023c0471f2e146c7ce8dd1015a) (ReplayFast.packedGroup 6 0xea20e0cabf0382110c56941c183823fec4cf41c1809a376c0e08ac31551070632586650fa21f3c3cd904722ca15cc5554179983e134451b404d838201340bc81d3123e05cc48641d389a226e4268864b0cca1f4486a84810d1e32b4415811a82f301340bc41c58bca46320e0c04d08ea07040e981e7147628fc26781c5143d079e0e984dd09a22fbc0e28c3283a72bc460841c18382013423a848103a613444cf84d10d1e079c0e288f303df23d408d41e789a213744c941d3922e238c2678911123607165528701217610dc0fa41c1809a26e4268891e809b11d4330804d0382346c5f041c1809a03e40b9848681f311d468d404d88ea346c0e2804d01f2070461e40f988f6192c07c837d0d1e074c0f388db1466236408d41e786fa495c46e8a351076046a0e9c5f70a9e192c8b88b1f0fae11848f140f986fa1a2c3478c2b20a2237c4708a37078e495c07c8c2e809b071455f91710fae1aec3e890d50f36192c23d837d09421a2c6b591a5009a17b431041c586fa11d468d81c511ee074c52084db182d074e3478ac9145a2354468811a838b132423a81c50393178492b89e8838b11d468d81c1838216b443241c1a0a207042a88864838341fc15389d6837f06fc46382a7237d06fe32086690fa206fc51e81c10632489c2e98d1683832ae456041bf889a13ec27c81a3235630da085c4450216123c39886e8837b0bcc7ec8026836b0a5414c8a8c808b0a54022409584f602520d6c0f118f605ac06441ab85ba05820d4c907124a069c498419d862a177439088f11ed901de03b807900ea0a746d6419b8cb642da0c1c6430fbd04764b28953023a257c14c85ed0b9a18443dd90471c16256a08ec18f0d52066c4a9811d031e47ac90389650d1e124c24b895902ee256c2368479075e1b944b0411d831e047424b86a9033504760bb818f023a25840c1895706aa259471e84d909ba2564241890a8307063c0c1846d075d060e08e896112a6063c354904f124607840c1411d92a605dc0ce818f0d520a6408e89590342255c27585e1035206ac8bf89230ee617bc02a83db12c506ae1d38265053d06a60c784cd09b625744858687177d068626c8b22823b254c14c8177033a063c3548493023a059448590bb12ae175c689419d831e1aa432289590926066e8598054833302b4253419389d244ca0c7c19312c2063c3e790470fae1aec3e890d50f36256c4b3881312ca15242f69271234a23ac8cc86c90a0e142411b81bf0c29064e4b3819312ca063c3eb86bb0bda14b20c9c4731245063e8b889668317176c3cd84d906b22ca44414139853204e20c4c0ad093d060e11e896482f326a4268891482ef262c15185ed02f2249c14a81770a5a1ef43cd9165130e060c4c485ab053e1c720c1c179124e14b43de90d50fe20a143a6895482f305dc4b48183130e17b40bc4183830625a414c85cd02ee16ac4c485eb0c221efc3cb8657127e06160f6892a830725a414c85cd02ee060c4c485eb03ce18443df87970cae0bcc49f418392d205dc0c185e92272261c0bccad103be24ac0bc41838bda05dc80382f302f30c9449f417782ee263208dc5cd22e2191c2f68741213e1f5c7218b1f04de137435d811b0c1d05de4b4817385321d02034c2f300d10596317846d0d01058e3cd85611046159a0b0c2f31c5d057e15683071ab6342c84181cd2076051c0298c0682bb1a1c2d3415b89b2095a0abc4f11ef104de18a813682ab13346354151805e24ca0a5c5cd0b8104f631e87048273175c71c41378bb232e2091c4d91f5d048689d81ee823f19fc1798a95004d04762368fda81f345c43eb86bb219a033c92e8e4301f1046e06d83fb0b75042632e82f3181d03f61798cff178e18ca07cc19507f609bc4cb40df9a7a188a020d1710fa21e0c257909e807737dc24889ef051210cc91f90f7080d007e15780411932010401d80df003e0704029804f01f203f460980b906ae16e47b840f981be01040e0805300760abc26140df81be03d44bd80e1864a254206fc0411dd61fe406f82c500760abc94086890fc216dc6a38c3881bf0abc940868901c22c0453440418212037c16280410b72075c07c868905ea0abc32f803b156624a45478ba5075212740698fdc8213037c16280410b72075c07c868905ea0abc6a884591a02114c22a847d22aa1a64857404181f2037c16282f500760abc94086890a6e07f40208cbb179d010601d80df058a14dc15783070a2a08d418482bd01fa01040a9816f0752127408487ac80831ee405c8d151eaa010207ec5e51de6420413340f981be0b14070c03b055e16dc6a3853681bf038406f90831966073415780f903da3f7a07ccab100762f62070c0fd00760abc07082ed1171038615780e081bf00ec08b80df01f203f607e82af05cd03f617282b881f30abc82a80e19a8e197c17540df822e2ac482a803b853e00ec841824b196500ee157803b060d004e7708eb31ebe3bfc009815080770a7c127824b23360a7c127824b19f20abc18480f119464a048e682f5222e02bc302822901be038411a908701f203f408d880d00720efc05c803b06ae40547a98e9b1c12406c38d900e82374a0414f824f049633e4157830901e2328c17a91cd222e037c07c80fd015e1814344802321363264369810902360b7c6a38c6f117d046e2de87fd0cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x94c735824f1d1e01b403982111b25028e00a8bbf04a6093c276806f00da028c72b817b1ca2042c76a820b1ca5042e0d88015177e094c27686a9044e100c29d849708da420a051c015177e094c35491f709da028c0a2830515221b4c5d280b10a7644843398815059d028e354802d097e12f467e83650d5200548fb8dc11daa1b9469980a301860eec0a88232814746d403683bf0696469c41d80450146042c3fb8e4e821701b423586a51d45028e45088e91112230c46a835909b2209a022ce751d6215f4750402da1b6453485f401580e601b403886890d0e33ac00a8ca902ba32c200acceb19c61a1c344809122be005411980a701861b4a00acceb219e01cc0388cd91a7e1f147368d42800b1aa4039806d00e200146759161195234fc8af8e6d224100163548015005a001416a81d310720112050cd4504620ac4166404597720152002c015177e172c27686a900da01c40028493014211b468582cf059218f431882b1056619fc605856d18f20694838853316e21bd470782d2800b2efc00a85cb1fce02842f38fe70d52038c002837505b100160a98005013a0112002c34f00e601b40028e991d4a3aac2228bec813b13b40b69076805b2a5401684831076125c1be801517722efc28d815300da01c404e80050146042c74185151a6a46d47398eaf0afa3a7a085c06d00e2042c73d85151ce207e4407410b888a227c1928878814701cc0368e9902163a9204ec49702a60274006806f00e2028c0b680451bc23af478c8f110dc636ba051c49709da41da022c09d001a01bc0398044805b125c00a8bbf09da1aa40a9809d001a01bc0398bcd1b6a00b40b683e7008b3cb46d88ebf0dc63c9a016c17d07d648541cd4015822e2efc2e58015008a00b40b780a1024e0a7c051412790360a4c40440a380e601b47458e8f1b1a0e0c8da8e8c814301b4038889910ce22dc459831505260f04110402d89da01bc0368071014205ec72a8d89036214540168e53041e395a050c015177e11b403780710142378478740a180de01cc7914045802a04345df86a900de01cc16a8fd703a620e423680a1008a0f9c791404580de01b472f8e5b1b12395c37a8e77008902860b5816f0142448425e83b2814301cc03680811d1d005627686a9152a125c00a8bcd1eae0e6c17789be802b1aa424b90b309da374c00a816b0a85005604e800301460284037806d02f6397c7308d89024e39148da80151cb9074e039806d00e221ac4568905026e33a42e241cb91020c94438415da29a05720e1ce1919d5067626b84d510a50416039806d00e2334467285c481d303a44e5865d05e60ab46a382e881d325dc08280e902e62b52074c97701d2075c0ef91710fa21c84156924c820b11cc074c97701d245dc4e440e982e6319206ac105046a1984074819d0386072c278855d022e0ab411f8c1921da1bac40c808d1fce03546cc41cb838604140ce84f101d208d42ae8661022e0ab411f8c1921da43920e1c19d246604120cec64701d206740e18bab1429070e323819d06422eac50140e9820a067411a855d0cc209cc8b887d100321f1c48881c3039603a437391be81d3018c00f80e91a39070e3738a14820b067411a81c3062a0c440e9827312be041490141d3941e42c450441c38226068e2ee909e833b078418c85dd0c3e135c8b887d10fb61e6c39b91a51746039e0ce91968033039c0ef81d30bb6068c00c8319177500660d180e703be074c00c8a0f062a0a4c8b882050fa1006607381df0bb63e9c07a82ad09aa070c30f8fa916a60c54587864722e2197c00c8ca10c4a33cc50641a381ce077c0e980f50cc2176c7d381e713be278c323917109aa070c32f8ec10fb23ea43c68ca10352068c496852a83cf176c07381df09ba187c18b892483a70f1c805922103a62784544828106620f1c32083370e66317c39741d38bbe0f1c91081d2839f0bd40db8f4d01ea3d420e4cc8d0b65071e01c8bd122950706942815b0071035e06880d71be1056e0e784a481f3081c0618f948157161c312815a809b0ddc1bc80370411010602684750cc2070402081c701f20e4c05584730f8e24b42e98efa81f3079c23a81c10392075c27480f9015611cc0f4845f05863f7c5a941e7838e01343b541c9838e01343b58041038211d47f3910720164a0415d8192838f07044ce8475008227146928437086a075c4208a7c8083013457781c701f226e407a81c1009a1a340e4864b085e45b43328041144e25920e4c47517260c5c7f38a40838f079c11a81c1039213a42a480f505a2013423a86410552191c8b887411de21f443e790d50d66065419781c71915079e0269049009a03e40e081c909d2173c23a909f03ce2b5c49741e78c82191c8b88f010f9e29c417c86b2839303e45fa8ef08383013455f81c11fde173c84f81e7157d070655f82a708e62ad207cc0f90392070422785d1009a427c0f3c6610e820cbc58941d3a016427a0e4c4751a362afa0e0c475038203e427284750cc20ea40e981c91fdd074e0e9804d0b9e45c484f87d7164e276a0e9c661009a45c458987d10fae1e6c86a86bb03a63fbc2e78bf103961f520e9c661162615d47b587d48383347455f404d83a60704026866101ea2c4c76e832123b507060e081d388ea3f9c02641c1933e133c22781c1099211d43308fef0392) (ReplayFast.packedGroup 6 0x1c0c3c5800503860054451800307ba231200ac5e3001a00b442286a900521ed43c4804521aa1ef43b4801100d601bc03984d1192a12d4259861d013a13a42498dfb225a038c4c08015126e20ea04ec89f062e17343944029801a01cc03880290b8a0116037807311f212d4476402980e601c43c080290b8a003445788f9120a0c5c268812480531e0442286a9001a00140e185e3005222bc47c83170642134444a912d07ba13a446688e10c8a392a014c84500e601c42e48028805b00140398071005a1e1c3c585c510b900b6006800510ae01bc03984b510a90046006800500de01cc008884d10ae3274192878710921e2c4228005030a2164656885c80230034037807300220c5c4518c9d0f0e1e2c457884500e601c465685c9115a00a6075883a8023206c26b800d108a01bc039807102ce1bf43c08c9d005a061447a8ecd11f100360068011005201cc03884d7008a059c37f878b0b8a0c8444a4045908a01cc0388881115e0c4c7668327013a06144564011801a01cc03880110b8a1edc3da878b0e061d7c00a8029000602fa014c00510960c844264015802a211400281c3113625f44544015908a00140e1832112be25f444340118146003642280050386005406e8045001a240435484e122fe03f4192887e801b01cc03885cd0b8a17b421e40038b9a0044006800300de01cc0368071062e13741e2822107be3b340b4841d00520d7a022c19d01de1734082804510a503be42e88cd02ce324c5a2404580e601c418b81670dfe1c0c3c5804481bb0054457889b017f001442684dd0ba221140e1807300da01c42e285ed020a1ed4454875f0d5213841ef83e122fe228420e88bd115a194429d85491afd00562f28d8509ca0c2c2f2808f07e500164228005002900b6192887a802b005401580dd05e60374016806f00e601b474a80bf1e45037606e80ee805b00b4077802d01bb0c840e5402d81ba00b4289865d19d601ac037806d1772043417982ad125639648a48a7d1c010376016851300de01c406e80ef05e63c3a077c1c711010376190811c814301b40388137115d022e2e288ae808b171c30d8690805b00b404580a1008a027405fc16f1771011605080450139028619291ca813b21d41908870808b01b403882f31cf100b6045801500da458438386a3045e00b405f8143097e076432e865b025e414c41d809d008a1a947518e4f08d61be204ec01502de0282045c01501161a8c00a808b0e0e01bc1178231018600dc0ed8d971076414c04e820709f6049a04ecf351e1615f4795408b811601c40378f1f002a0a7c78b860b1e19022e03780711e36022c78b806f00e2081c28f8f190cea3c72045c015081e36cc675806f00e23c5c10385231e0603740ba83e701de025a00ac073021601b4045801502ba3aaa00ac08b00da01cc085809d1cbe054400a8da11c9a05f4753812708d63a740b5806d00e601c420b8e7e82d701b4039858b1d5105760be815c82a3005404e808b021605f403680731cbe36847268ea702d6104c0a88e9c82d701cc036816a8217027400a81af081e05b408541af82fa027400a808b035e36cc0e8820904c647340e9420980e201b46d98da11c923a1483381511d0d074e85f803501e241b469d83bc83a302fc592410b811605f408541af813a0054701816d805a05f4045806f00da05b4731417d802a143a0b6c6a51cc902766ed809c821701b40388e890d4a3a1204ec09d021505ae755815d8d4a3a9a085c08b002a01cc036850f17ea3a9a04ec6891ab6005404e816a802b022c2738015028a05ec367806b028a397c037807100da3954114810b1606139c5c6817a82171a8467b4015802a022c08584e700d63a5c0be8e5f246e0ee40ae410b80d61a1c1418d4f23ee042c25f83b91bd619b41b681d11db5042e039806d1d5617b40514015835e079c085801482bb0b146f5408b811602440ae88ef03a6140c472415d80e605b44628eb91199022e0ae808b171e06bc0488209083e0052104c06f00e23c5c12a8b2d1e4a19dc79741af80d622040d781c7864e21d20d7cbb9021a1a0a045c4e702ba022c04888a9035e081c40e88fd0972486c192887c835f22a403584c7087610e40e381e682bb06bc0a2815d040f22a40f3c32112bd05760a2809102b9074e03788c912020a8447741af812201bc0d788c9120223bc2f684cf162223920d7c091013b02740b6c07300da334408287590f0237320b5c8a906420c944af887d028a197415a8ba482bb0274085c1050147225419088ae813b01cc44d88cd1d7223140a280158642221a002c06f00e601c435484ed000a00545df80a304ba09540858f1502de027424b846d059d042e00a8bbf04aa1aa48fb84ed00de01c48da815d1522042c29d816d092e3c4c0b58f1082bb1aa400a91f7236a2efc12a86e500de01c4019815d097212f428681291dca3c4c038806f1e2205ac54a84971bee0d3c78c8f1f08ca2fb447488c311da111422087e882d701bc0388f1706fe207a0aec6a9002a13b412e808b00d6042c0d782ef02da2aec01b859082171aa489040a38d5200548fb84ed0dca01b403880a31b663dd48da8e870216051425e8e8519fa39240a8c46b024f2284190888882173dd48da8e870d5201b40388a911cf63a0429d837f092e22f445940a380da01cc0518015177e)) (q (ReplayFast.packedGroup 6 0x3f60eb81e9055e11cc7ef8d0b01c24a04330806d24d6427c0759257184e2872075d26b02360a5415380cf18a901b607580fd062e2e64092806d026504968b880fd062e04947808b9c81fb28340368a4b02e62922036c06d141a03f4179813681fb03ac0368a45141a049484181df047a2922036c12701d604bc179800901fa16bc0db806d1e9904be075831717320494157868d15622e742f680df0f2a46940ef8cf9060e086c7d690d51ab61ef43dc86111a2a07da093c127148e0c5c5cd4127824e28340978137864a27b2097c0eb024e291409282af025d049e09282af01d61a3418b8b99024e04be179892b0cba077c5054127855e2bdc0228b9c81d703ac092c405165e0c4c50640eb81d6292418b8b9c81d7049c092812f01d604ce5258317173d04be09281270d1a04bc18b8b9f055e06145cd804515ed04be0928127055e1a345238a4b030a01144f64125824a277418a8a0c824f11cc09282a713b9049618c892e82372b1c1808ac4821716cc8024107a072289200cc01923b9041658a800881e70e2c0bb40ef806216da070c00901e9037e3d88d4111d503762ec85cd14f5036e4c2922f1f89035e268872e81a7280c2e989d0818f1cd466b4099889a28f201bc0db07f600da03bc5ef0a8e175404c80cf04163e9a018c5510cbe00c40eb80091bbe495c2d68023221a010434a82ad08b207a461382c5026641046a8813d015202cc05b884f119606fc0dc8519187d00c601885510cbe19840eb8009055a11cc0f485830b5a008c162849b06d201dc648850f17ea40d2018c0090b5a1ae423981d7018e002492b858303d20ab42a8865f22e21f3c82387d10c8200c406984e1192240cc2628b5309ea1cbc93891bc81a70ab43308a1d213e030c5a940c78012495c9214031855a35440048023058a495c276900918e603fc53e83450061030e95a8fb8817f0a9c8a340a58bc20fca001c0030235027e001809e8147000c87f40a180060ca204ec0030ea100de0019162804716b41ce85ad0046166c1b88c39014a1812018c5ad0739008e2a885ad24ae0df42ae865f200e16843bb837106de37fc80083fd20fe3fcc28a83bf008634848ff8ffc80273c841818fba801300240bb400d8cbe3b4c0ff859e8013003400982c505e6002408385b92336075c2f18a8f053e333a009c013001a002408387ed04ee0a7c0408cce8027002416c400d8c4e00260068037006a0ab4018834500460d0c0538b0106f2030c10180c1250602c4637865d0026385c24e849f09d2002416282a50a6d004e00682ad0686029c04e8c6e801b234c15686f521160ddc05380c1001a385c2c985851a31003684580c10dea029c05082f311a6127424f800d100231d44ff400d81420bcc24e908b07ea030405880b70dea029c1bb925911a60ab416882f10b2616740fe8a0508a601a41118adb1c22014400681b302a602047f08fd31d221f0c6f8400d800606440068013010209f482d8eca81430ddc66a83af055a42142c9910e813b19742c785b68117420c012c025196501ce354849302ca3492036c971034e26d2035c29505322a12034c14d1409016e129870e805b016c0168b4880b72e04035811300d2016c555406b8d52125c859402d86422e0200ac01500d5007e3228890802b007c4e389cd1eaa1524036899b0efe263400a89a7015a346c016401580da266c00f8015124213744e689c70baa190c8ce8795194a25ea036c01f138e27347aa8259127217543218ddb0bca24843be806d0e4a0c5c4bd406d939a007c4e38f5504b224e46ed8921055e1a24264806d20de136c26889a713760534285406d9f9e01b4089401f92f603841578073139a3d544bd829916ce272c00f899b0d1235440458939062a02744d3864509b2359204ec4330059022e0f68e26808b195c5b787a6803f25ec00f808b062a24e200fc97b011624e414c832512a2007c03680451dba269c4dd8645099a168a00fcf5512f6022c49c8921013a269c3268d55015a007a04ec64509b61dca045c073053207b42ba8f55154624844d38f051b4d01ce2e689cc80e30d640b187bd027101be05690f880db273422c89c7002a266c6ed835112721bdc08e4015878e3d544e68847138e15243bf898d00da269c014801480db3d544e6806b06b220b468689bb0436340a014c0bb1fb60afc014406b823a0c844bd404583be24e40f089c7108e12241578f77193200b64d989cd133626ec0698dcb01bd00564e38939133600542bb8920802b24e4079899b0bb6190c7ed82f512f60ab41908015023a1a4464c86188053053465d81e5033100560f085dd062a0a4c3938321048a350408e400d81ae031c734400580ba016410b4003801a000c002883e801b000c006890522e21f4439080a108e621b2008c5cd0e5d0036001807300e23b648b84005a2e2329c6564003800a01cc03880030e3e1da40454003800a00340018863063201b403885d9052a091a002c00500062022002c005064a203a002c003108a0014035806f0cba0a5c14f82f3055a3c8417582e91906057c83e400d800a200a001c01110662114354802d001a01bc039807100521ed43c480450006005426884b511420c5c2e68cee802b00340398071114623d418b83211d9a223426484dd197a2312001c00d005a211435480290f6a1e24022875f0f6e) (q (ReplayFast.packedGroup 6 0xee027803b153a359c6f99127092a00442138435022e01bc6da804503361a640368ae70c861754035895f17ea019448c406b809e00ec54e8d67092a37cc08b9127086a01140cd869900da2b9c8f5803b1ace004427c803b092a359c00884cb0c8601142ea912703361a642778427152e417a022c03b092a01bc6da804f1be6045c6b38011224e10d431e8427153a015403685cb0bca3f5c0358bf500e2190c022905f0746307491f83ea808b27944e78045161d01c60db918f06623d1a037c03b1be6045c24a8d6709de143c2bd86a91a4d01ae07e8b968077013c07a803b00de01aa01dc03b0d3217944f7403b89de4a446fb863d09222a94037804f13f200ea037c11700dd01ae035850f009e10b417a8f51036e3d2a036c11909de4a447f882bb018901ae027806b01ea2bb2035c06b24ae01b4038807da43e1c3c6594071809e29a2036cd1d0922013c27785e501ea1aac8968aec80d701ac03683b900c63b8c2d98117022207d400a406d89de42642d9406b9a3a1244031804f022e073a027c04f0bca13bc03589e900e20e7424a81c880d7013c2f2920b011e13bc94883231bb6495c035812d017a01f424a806c80fb42341cd406d8a1e0444156801108a62c048ae83af0dba0cac36586f3058a06dc2168b3501321b6c36c91710abe056406b87d080d7013c2f284ef25221a1c03184331b0a03b2027c04f015a3472027c07f09de013c0529099240202c4035805108b2024a035c5e10e0213bc7bb85bf021e431a027c04f211a02b41cd404f80fe013c27783e907d61a5434c807500fa01b406386390cbe13bc04680eb03fa01aa075c075034a3842035c6390cbe13bc2d4806b21f102367f3808d017617ec2d440c780ea03b4237406d80da16cc042c0ad074101fe0568aa480db2a7424a83a10b5e0582027c4ef009e449c24a865d0c6a18f466483e90d32066c1a7404f80da013c277807f241602941f586950b66103c5b5920080ff150408b923e80db01b4277807e809f01b4277804f00ff117431786350c7a33241f58c191a2a1504028889d03722954049404f87420e74229908d0d620fac6b98075009e02143f0834e80d7432403582f080fb18f45ee804f08dd01c62778a6480db063401d406b98ea04a421b845c80d318f4034404b8cba19fa016c62702ed004600889708047196c354811e80230c944a3801100962ee408682f300120ab4495865d1882008c4db807d0012012c008876f005a0c84036892b07c6197415682f300d601fc5fd84d90baa077c5058b5b18aa01c454a8c4a80ff012c1e1807d80da0c84008832515c60abc58d85cf0bda376c9618ad116121ef40ef879b19764674586406d864a01b4531832115c632cc10d844b0e461e548b28b1a80db0044025855d021101ae27985e5012201ac1f88d8f1bd501ae04885e5076e36d202fc1030481012e00a804b08e6005402f8b9902e6314202fc05f002a05cc4b8405f80be005407a91710fae1aec3e88011173a2fec07082ad0316307c09c81171196312a02fc04b1bb60042025c01500d61d044dc403d807a0922008c07d009600440b0804b1772040c49581df0cba0ab417980eb00fe01b454a810508ea1254016811300be175406340eb802226da025c0eb0029009e0f08218803f00240134011803e323400f81ed01d601b4025807f1bbe44bc2d88a391842272c6348c590c8a00442e68d830f7a086c13f861080ff002403ec971064a251a025c07f009605dc004811b00fa2b3a04dc32512d901f6036801f00fa2c241928b7480fb191420e835303421d74145807d1825012e08d804b0135046e2e685d717f5026e0758c21013625b2025c01f1bbe01fc075806d0c8a1cbc3f98aa70b62272c6e58fec803f03ac00a804b00da16c454e801f24ae367c93581130a1e046c3228bfd1af9046e08d89af1a722ada08dc72f0fe6046c624910318a9046e32a8d391581007e4b8806b00962a7403f806d003e2a7c5108be30bb23f0408d401f80d6012c54e806d003e27745178645064a34e44f683db148d007e2eb8a9d0136007c39b811b8b620c9419b81a7128e0bcc6dc89b4813700b48d9407f97be2f8c26e8a2e8097012c04d807f1685026e025829f02ee01b4035807f10de2db45ba407f80d6012c14f800902ee01b4192832113da298c584844915c601fc689809b1955012e4b880eb009613242f0829f02ee046c5478dc88237012c00480fd00e60c944f540fd864a216a025c971001203ac58e8009064a0c845318ae308da012a075c12500da03ac935909e81d704bc09280fd0236038492b80ea823704bc0928a4d182a00ec07040fd825e049407e80f50012046c06a803b026e4762097c0fd208a04bc036909e825f0494036868b0c8e2c842ec8a9e824b04942ea812e824b03d4004812508e603f4330806d213e132409e89fb23b212440968132827b04bc09e807706422e6a09ec06d213e04bc8b887d10f3604f40a1c0b903be46948a3413d81ea01b484f84c9024a04b409bc32115b104b600485e52522197c156849103262a0485d81fd0c6a04b419141338b660e62097c473136d049623980fd024a2d5c1908b98824b03f43308125024f0c840c7412580da17545cb909e8237231c59f89d9007700ec0ee40fd81fa45c478089b881fb01b4070837d01fa23cc52281ef18a1) (ReplayFast.packedGroup 6 0x19040088037236e1c648b8805f007a013c19082fd155a25ba02fc00518b605cc5d04037802233c411a91710f9e411c3eb86bb0fa600140a9864100be0bdc0ab8be70e32018c5d488ab063649c43a092ad0a0a0a3c01b4063800a2f9c00880f522e20ab413681731885017e00880e119e245c43e980050c82023c5f3871919e245c43e880050c82013c1878ba916f225b42f682fe809f00145b18173166500f63e9800504da48745f983ab188500d624286690fb21e343e887830eda170a019c661007603bc066402783e2075a002d1710fa21e6c013804f0172077c8d287d3006600f42198011086e10d431e8035000a19040a681c1239e04d2027c03302ae001201ec0f5006a176c01980270aba19848b887d10f360384156804f0172077c2b18d310a8a37dc02f80630cbe00f2031c1b71e6216cc7a6405f806600d42ed91710fa21e6c070804f004e02e40ef8df7036e158c2a5854d0a8a34c41be82ad0f9e1dd482382d1058a4614031845b20861a5c00884750c7e197c16f8f31135e0fbc7a19261012a11c2027c4f101764614661403d875e18fa01ac5d50066009c0028035007a03d405c91c522e2077c3e8861f0f36158c8d285450ffe050c467865f055a0534666403d81ea0ab48b887d10f3600cc01a80270aa632fc8d24035804e1302019c0f5004e00cc01a899902e625aa01ad1710fa21db43cd86610156017c04940338066009c01a8b3d064225b201ad1710fa60ad406f8bea806700d4019803d171e004201ec033099e0ad48b887d70d761f44027898e806700cc8b887d70d761f444b6830f009e2d3a019c2ad006a001425480270baa45c43e890d50f361f4c32081350e5e00444b68033007a3dec8d283cf03be325c26f8a9904362fb415b8c06807b0c845a74035804e17548b887d10f36190405c81df234a00d4828872e806b34b401385d522e21f443cd80b903be158c2a28d31234a1f4c002864103d60794074865f206600447998a37062e2e22013c0f5004e038401d86610aba0014041803522e21f443cd90d5055a00f43e985e500ca13ac6c28323002242341a4806f073a01dc8dc85b280cb001407a91710fa21e6c86a82ad01c200ec013803d0cc215740418035022602640324035806a00ec2f284f301223d841868b7d011a0b141128689103102361d78b6b0215020e01d82ad01ee0b3201ec5cf0a9246940ef82cd0a72426a013c027038a0012013c0f5004e038401d82ad000a45c43e98661007a020c04c808d002201bc51b84cd04da2902037c4d100de25e204cd1710fa6038401d8113000a19843558e05002202640378ba3074a25b204cca51074a28da046cb910615020e330800501ea45c43e880e1004e00f401d91cf00ca1a2c03b90ef134901de5018321142901963e891cf030500f60488deb145617942cb82ad0952024401e87fb1de610c4343808d014e436c6b1403d812213cc0f282c5189e075470990eb04c5009e00291710fa21e6c2f28c3b03be46944204005800a01dc00cc661024d001603280d5000a45c43eb86bb0fa21c843cd802702a6006433080e106fa00ec589910b01aa146c2ee82950842078401e8d86800b019406a851b0009019603b80190c82038404c851b22e21f446848065018a00ec08987de80cb026428d80e1003215747fa808300ca427a04cc0e106fa02644308a8722e200143eb87cf078e1aec823896f013a0a6c0518def0d92141c2128761051e027a051c5ed036902763a08a8c81330c84070837d00ee00642ae8a7710be29ac14c864722e223fc688909f0fb617cc2fa87371f1e149406c80a312be1d4c6ab80048107006406a8a8722e229fc68487d0800b020c04c80f5014a45c43ed87370fae1aec38b87d1055a00144b6818b12d50016070837d00ee030c06282971c4a40fc8cb83fd01b2109413e81870ec2001404e40c5864229b2061c79b00ee0064320818b0e5e2cac50c903e814b023c07040998aba194a041c0270149010e02189d2804f0064070802700761244041809922e21f443208d1b017b035c00840998aba317a041c0e1004e00ec2ae80830bb6041a041c641003245c43e987d10f36009c070803b010602e40ef80770ace026419089f68107274c7f28a070132442a013d1710fa21e6c05e802713a6459450a4027817a04ac03b8019004e010e19089d0804f45c43ed87370fae1c5c3e887210f3617740f0910b1b4a465c14980272226158c10282450426010c06880830a9a09d436881fa817b45c43ed87370fa2030c07380c300ee02f426d8b2a817b02f4061d1710fa201dc4b684db018638fc53540c38032068a05ed1710fa601ba052c07701aa079c543409986aa3ccc0bb8da9002101de07a807701d2197c15a80c2810f133484f4019803219840c7920721e1006604380f522e21f4434780191f520ab43cd8099059a040c35e896f02e6279204cc1df234a2792043c0190cc2021c57e87d48033157433080e10076026400c81891fcd0266070855d0922026407084910076064c00e90e903e602e204cc0e1007615740108fe701721c3c6598b52807b17cc01e40938bb624d2047c4911fcd023634b86950d120454671817a80ff05347334071a2de0042037c6431c7501b668581ad1ab501ae16c839b02ed019601d8112809f43543cd854902963dea022d2091401)))) (q (q (ReplayFast.packedGroup 6 0xc43358c6f00d500c6659808b20ea30e2009c0011966342c84181cd00a6016c9408d5b01e200e4342912d002605c484d400f80021aa4018803d092e33b42d886810c56003c6ad8cb31a164a0407881cd00a63e4c01c805b177e426a007c001007a33b40198a950b622ba4573800f0dbe296a007c001006600f454a8ae90062365400781f910e633b42d88ae70a8e1be435484970d0218c4315904f0592040c0658bc10852048c56e403d806600a402a4035800200a424b82af0d52019c2a1403380021aa48598497001100c600086a90062125c45d4031a106002402a402d8ae200aa014c00108da00b401480331ff100b600f8001055e0b1c6858053005200245589281005a196c1bc80b1011230e2016c68918de1d1c92c8c09211d00a600082af006219ec1638d0b00a61a24337803d00520104842802c8053000401e85ab006219ec34482af058e00a433a84bb00861a7c01a8cb2807b0004018867b055e0b1c33a8689007a12ec6e1804389da126201ec031007a16d2020c63908a641ea01ec001055e19ec1638d0b00a619bc33a86890ada15a4896863f08a241ea018c01f006100de01b83088063022c0048ab1001e37f4018820f1bea03cc91740319bca00c47e14029800201b425d8073036d00160098004802b13e44d5401380021a6c02286810c5e0104000869b008a00542788043153a00f445d811102324294387815b0052004a022c06b0002005401e84f1008619c434b82c50d36066c49582c102222f9406090ab0612015201ed031000213c43e5869b0086066c035821f08b618f405b8015086e42cc03f803d00a9010e00f8001008613a4277869b01c61a04317865d008201ac14f804d01b5010e000869b003e12c201fc03f00c101060008457002a1a6c85d804100861a04000865d00d62e5402283cd04a2096a022c96b064a2502021c041058a116a020c041000b0e8400240418002115c34d8041003e22ea020c00108ae42ec6af845b0d2e1a6c0cd80430e9602c4035821f068e010400040438002115c34d819b0d2e116c50d8ca300d6087c1a3804191760b04338863e80270a7c0408013023900ce0198dfe807b0abc184815b006f3f348554035a0e2016a019d001070e05da018c38f02ed00a6250814e8023051c0084027828a004200cc439002100562718010801743a40144007953a0002002ce1702ed00060008014800710cc00840018006000400285cb0bc2001c0eb81e901c2427c08980ad0241001e00080050bc211cc8b887d70d76000c005802b0dda2cdc77a8afe800b00140008003000e13242399243213e000400584590002000c003847322e21f643c6800b0056139c3768aff16fe3a4c008400b81ea00042398030800f132423980e122e21f443209257007613cc2728011000e0f6439740078092347c6478321006a0e940694005800211cc07091710fa219840018641000a001c01d81130d5644b45a9872f1a3e0c8406e4007800a000423980030cc21aac921869f225a1a1c5a98a23213d001600180050cc2001c05886ab165a1632003c003000a000422c847303ae097c01380970006044c015815322e21f443c186610c821aac14f9243165a1a7c3978011074e04ec36a86ed2406001c6bb40058002000c8b887d108e600ac3208459022643540709257240a0e8c002872f0032347a002c68d166e445453c40038002191c002800b01ea000c0199243006e3b04018c03107b100de05f8b3e8067000c008800b00020014070925700760f640199019010d00ce647896d213e05cc0bc400380160014000803301c216b46d483d92032000a019c00b000a00040708da901ea191c0188d9f0066490c1ec8ec08067275c7d888a6801711cc0004003a2e21f4400590ef00060a640b980cf14b1002e4b68bed162d00160008473000200140eb81df2486002c07a803122e21f5c35d82950c2e2a8415388a70fa21c843238c0d1f7e155c251400b800a0004921800b01ea06d4067803115a9002e0008173060203d40188a8a800b03840a980010aea001400880331206495c1d1908d0016140c1cd8475040226bc3338aa1157900ce01980f4801745c43e88783163e05545f6400581ea038400092571206414c1ce800101c2240c03d83b90bc206ec002805117ba495c2b48a7d00162c7c27a8fab16d2229c021400b800229f434391710f9e411c01b82c505c21fe4080800a806f45c43e790470002011c626800b80ee000c19086a5008900160eb8000800728541808a128003001401b80010006038401e800b000200dc01d80b920c6013c02083b0809f001401d8c5f17f2427a020c001001600ec01b80b90dd60104850819f00fa2a4a020c001006e002c01d80b920c61bac62f803d22e21f44020921f198a1c3c1df80c119660522020c641017900f60008037000a402a005c001006e001480586530082489c002800b09b62abc1538c2a80170014001ca57054e2782000c001000a2712000c00305ee45c43e790470fae1aec11a92710e821734956817305360a3c1fd8195000204ac1964001a2e21f5c38b80050001000e01b80e106fa00148838173000a2844455800280031cac8e9870d0142017402c80010016078c10a4037800a00dc19880050e82271201bcddb000a00dc5c7804f064225d201bc0f5055a33c48b887d3000a) (ReplayFast.packedGroup 5 0x40842f78e1e800f001c00f400b80160162001c0030095002e0278000800f010c00040059ade151c0724001802600046a58d5b00a9000600080130829000600980011946473402a8cb3004a201c0c08cf9006a01846ac85948003002c0328cf9196600147008d5b0002001c0388c8702fe12dc0068fe91f6e3bf40188f5c800f019467c8cb3000a3804000801b0026008a002c00319f2356c0ef9281055e00a434480011d5a184c00380110c5a018c9218a670ade02bc34e8b0502fe006c0028b4723fa243448386450f8100466ad813119660144016800523fa0054008800d203203ea00ac1cd25020abc3448a7d18c600dc62980190699001e0248551008e017c6378a7c8003004c02a80290002014c0db40018026356c0cb8001004e001c05881b10c12119c03084f907fd001e6ad81970052014c0dc4005802a000e00f8085007a001422f803d000a115c00f803b000e01940018039225a00cc9408119242e179a001c02b009e007c1cf804f0056000c02d801300ba0134367803e801700e429b4003803e001c009804f009a1a640008371000600bc03c801d00ea02a405980b521d2311c86281f318c2005c37d40038d361a4c020802b00162a0401082b1000618fa00bc29f002e06a2001c04d0006156414f804f010200347f440218d3600ac899400b803e0dbc01d80130d36013c02086990056002c540802100d2404a010c02103ca098483a85a480af17b44a7400981f20022028c0570011012e02880088083012c004403d80820022015c03d001100060008045003d00060098001036e019c015805480cf00043678e13036e0124032801325022ac42238d5b19820504600406580260152031c04323cd017e07f90a6808f01240239156809f013c004405d8822016e002821f086a115a011c909064a2432000c023000101660cd800080af06f400040538ab60002028c0570001013e33b8000809b1aa4000404b8cda0002024c65b0001011e2d58000808b16bc00040438b620002020c67b000100f633c800080730b14004403380262ac2018c01305ae0ccc49e401f803e002200ac0130136250a009c00105e60022007c64f0ca226ba006c50300290026000800f00261974156800905d20bac018810503fa16bc24a804b177224ac794805318ea04348f890e30c0203041b7800c806300040d5801380aa00040078d5b1966420c685802901e241d40298013092a03240d6816f02e204fc018808b00b6222c33a8c388063000401485b10059004e00090831a16014c6ad80f100524a0400985b118c64a243424013800232cc8418d0b00a61a249408d5b01e2073401c8013055e)) (q (ReplayFast.packedGroup 3 0x40058689203e000c67c81df004a0014006800f08c60042007c2991b45001600f800708ea002c4b78977000a25d2006c013001e003400ac3251299003600380130bde0c9435387f51295002600680088023004c1928944801b00f40004009803e002c1a7801f002237640048e0d001a002c70f857d0bda2eb2008c01f0026002c019900d0021002600f80130dde002c0048361002a007c005800d12ed005600f80071bb20034009800b03f22bec2ea80570c9e15fc70f81df204222d2008ce1f0bde2ba2006c01f0016003400982af00663e446ec8dab05ae0a646f6902100ae387a006c013003e002c57482991bda) (q (ReplayFast.packedGroup 1 0x140018009000e004c82e40098c9e17bc2ea80091a6e1ef43df879b0f2e08346b74009841e084419f4005802600544bb40038026015400f800908ea) (ReplayFast.packedGroup 0 0x3e000c02280008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32531 : (runProg 6 (evenMask 217) (s32531,get4 s32531 0) p32531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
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
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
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
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h31 h52 h56 h63 h64 h68 h76 h84 h90 h94 h96 h98 h104 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32531 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3974 u12 12) u76 76),(R (R (R Z7761 u28 28) u52 52) u104 104),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),Z4974,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z5733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6856 u68 68) u98 98),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4371 u96 96),Z268,Z268⟩,⟨(R u71 Z1161 71),(R Z5237 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2250,(R Z5972 u68 68),Z2250,Z2250⟩,⟨(R Z3120 u122 122),(R Z6977 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z436,(R Z4659 u117 117),Z436,Z436⟩,⟨(R u31 Z1458 31),(R Z5441 u96 96),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u63 Z2411 63),Z6300,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩,⟨⟨Z705,(R (R (R Z4840 u12 12) u76 76) u107 107),Z705,Z705⟩,⟨Z1820,(R Z5609 u96 96),Z1820,Z1820⟩,⟨(R Z2635 u52 52),Z6705,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3733,(R Z7558 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4006 u12 12) u76 76),Z7829,(R u65 Z22 65)⟩,⟨Z1046,Z5004,Z1046,Z1046⟩,⟨(R u56 Z2047 56),Z5766,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2940 57),(R (R Z6881 u52 52) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4435 u96 96) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5261,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨(R u63 (R u31 Z3229 31) 63),Z7019,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4749 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5490 u117 117),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2461,Z6392,Z2461,Z2461⟩,⟨Z3528,(R Z7343 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4861 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R Z5632 u96 96),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨Z2661,(R (R Z6746 u52 52) u68 68),Z2661,Z2661⟩,⟨Z3782,(R Z7594 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1087,(R (R Z5025 u107 107) u117 117),Z1087,Z1087⟩,⟨Z2138,(R Z5800 u107 107),Z2138,Z2138⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6899 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4518 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),Z5285,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2342,Z6128,Z2342,Z2342⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨Z631,(R (R Z4802 u12 12) u76 76),Z631,Z631⟩,⟨(R u1 Z1672 1),Z5535,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u104 104),(R Z6476 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3642,(R Z7418 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u117 117),Z5664,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2740 u61 61),(R (R Z6791 u52 52) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3829,(R Z7683 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4201 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),Z5212,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,Z5845,Z2194,Z2194⟩,⟨Z3071,Z6928,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4575 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1377,(R Z5422 u107 107),Z1377,Z1377⟩,⟨(R u126 Z2377 126),(R Z6216 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,(R Z7172 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z666,(R (R Z4820 u12 12) u76 76),Z666,Z666⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R Z2581 u52 52),(R Z6620 u98 98),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3689,Z7489,Z3689,Z3689⟩⟩,⟨⟨(R u20 Z877 20),Z4931,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1949,(R Z5703 u117 117),Z1949,Z1949⟩,⟨(R u126 Z2815 126),(R (R Z6821 u68 68) u98 98),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3873,(R (R Z7725 u52 52) u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3983 u12 12) u76 76),(R (R Z7798 u98 98) u104 104),(R u1 Z7 1)⟩,⟨Z969,(R Z4981 u96 96),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z5739 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6861 u52 52) u68 68) u98 98),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,(R Z4387 u107 107),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z5241 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z5988 u68 68),Z2259,Z2259⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6981,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4736 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5456,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u63 Z2420 63),Z6324,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3471,(R Z7322 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4844 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R (R Z5613 u96 96) u117 117),Z1827,Z1827⟩,⟨Z2644,(R Z6715 u68 68),Z2644,Z2644⟩,⟨Z3739,(R Z7566 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4015 u12 12) u76 76) u107 107),(R Z7842 u52 52),(R u65 Z26 65)⟩,⟨Z1054,(R Z5008 u117 117),Z1054,Z1054⟩,⟨(R u57 Z2086 57),Z5772,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6886,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4443 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R Z5268 u107 107),Z1235,Z1235⟩,⟨Z2310,Z6056,Z2310,Z2310⟩,⟨(R u126 Z3302 126),(R Z7025 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4773 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5510 u96 96),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2475 u64 64),(R Z6409 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3603,(R Z7378 u104 104),Z3603,Z3603⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4868 u12 12) u76 76) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1877,(R (R Z5639 u96 96) u117 117),Z1877,Z1877⟩,⟨Z2665,(R (R Z6759 u68 68) u104 104),Z2665,Z2665⟩,⟨Z3787,(R (R Z7607 u98 98) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,(R Z5032 u117 117),Z1102,Z1102⟩,⟨Z2159,Z5818,Z2159,Z2159⟩,⟨(R u57 Z3020 57),Z6905,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4527,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5290,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2348,(R Z6152 u104 104),Z2348,Z2348⟩,⟨Z3372,(R Z7105 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z646,(R (R Z4806 u12 12) u76 76),Z646,Z646⟩,⟨(R u65 Z1703 65),Z5543,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z6493 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7442 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1925,Z5670,Z1925,Z1925⟩,⟨(R Z2745 u61 61),(R (R Z6801 u68 68) u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3837,(R (R Z7695 u28 28) u52 52),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4208,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R Z5218 u117 117),Z1129,Z1129⟩,⟨Z2204,(R Z5864 u117 117),Z2204,Z2204⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6944 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4599 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u95 95),Z5426,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2386 126),Z6240,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3420,Z7204,Z3420,Z3420⟩⟩,⟨⟨Z677,(R (R (R Z4826 u12 12) u76 76) u96 96),Z677,Z677⟩,⟨Z1788,(R Z5588 u96 96),Z1788,Z1788⟩,⟨Z2590,Z6644,Z2590,Z2590⟩,⟨Z3696,(R Z7499 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u90 Z899 90),(R Z4953 u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5712,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2825,(R Z6832 u68 68),Z2825,Z2825⟩,⟨Z3877,(R Z7730 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3992 u12 12) u76 76),(R (R Z7808 u98 98) u104 104),(R u1 Z14 1)⟩,⟨(R u20 Z982 20),(R Z4985 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2021 71),(R Z5753 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z6867 u52 52) u68 68),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z293,Z4402,Z293,Z293⟩,⟨(R u56 Z1191 56),Z5247,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2279,(R Z6004 u68 68),Z2279,Z2279⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6990 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4740 u12 12) u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),Z5467,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2449 u107 107),Z6340,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,(R Z7335 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R (R Z4850 u12 12) u76 76) u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1836,(R (R Z5619 u96 96) u107 107),Z1836,Z1836⟩,⟨Z2648,(R Z6724 u68 68),Z2648,Z2648⟩,⟨Z3759,Z7584,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4022 u12 12) u76 76),(R (R Z7846 u52 52) u104 104),(R u65 Z30 65)⟩,⟨(R Z1074 u117 117),Z5014,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2099 57),(R Z5784 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4456 u96 96) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5272,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2319 u61 61),Z6080,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3319,Z7035,Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4777 u12 12) u76 76),Z599,Z599⟩,⟨(R u31 Z1609 31),(R Z5514 u96 96),(R u31 Z1609 31),(R u31 Z1609 31)⟩,⟨Z2486,Z6428,Z2486,Z2486⟩,⟨Z3613,(R Z7393 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z799,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),Z799,Z799⟩,⟨Z1893,Z5653,Z1893,Z1893⟩,⟨Z2706,(R Z6773 u68 68),Z2706,Z2706⟩,⟨Z3805,(R Z7623 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4076,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5038 u117 117),Z1108,Z1108⟩,⟨Z2163,(R Z5824 u117 117),Z2163,Z2163⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6918,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4553 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5299 u117 117),Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z6172,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,(R (R Z7147 u98 98) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z651,(R (R Z4811 u12 12) u76 76),Z651,Z651⟩,⟨Z1715,Z5549,Z1715,Z1715⟩,⟨(R u121 Z2535 121),(R Z6516 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3661,(R Z7464 u98 98),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z847 65),Z4923,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R (R Z5676 u107 107) u117 117),Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R (R Z6808 u28 28) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3859,(R Z7708 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4315,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5226 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z5902,Z2210,Z2210⟩,⟨Z3106,(R Z6963 u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1393 u95 95),(R Z5432 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2393 126),(R Z6264 u98 98),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,(R Z7219 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z685,(R (R (R Z4830 u12 12) u76 76) u96 96),Z685,Z685⟩,⟨Z1797,(R (R Z5594 u96 96) u117 117),Z1797,Z1797⟩,⟨(R Z2608 u122 122),Z6661,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3712,Z7518,Z3712,Z3712⟩⟩,⟨⟨(R u90 Z910 90),Z4961,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1975 u98 98),(R Z5718 u107 107),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u56 Z2832 56),(R (R Z6837 u52 52) u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3881,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3998 u12 12) u76 76) u96 96),(R (R Z7813 u52 52) u98 98),(R u1 Z18 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z4992,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u56 Z2038 56),(R Z5759 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2933 57),(R (R Z6877 u68 68) u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z297,(R Z4423 u96 96),Z297,Z297⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5251,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6020 u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),(R Z7010 u98 98),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4744 u12 12) u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),Z5482,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6360,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3519,Z7339,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5626 u96 96),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2656,(R (R Z6740 u68 68) u98 98),Z2656,Z2656⟩,⟨Z3775,(R Z7590 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4030 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1078,Z5019,Z1078,Z1078⟩,⟨(R u121 Z2126 121),(R Z5794 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2961 121),Z6895,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4484,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5278 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨Z3328,(R Z7048 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z621,(R (R Z4782 u12 12) u76 76),Z621,Z621⟩,⟨Z1659,(R Z5519 u96 96),Z1659,Z1659⟩,⟨Z2499,Z6448,Z2499,Z2499⟩,⟨Z3620,Z7400,Z3620,Z3620⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1902,Z5658,Z1902,Z1902⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6785 u68 68) u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3823,(R Z7632 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4099,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1115,(R Z5047 u117 117),Z1115,Z1115⟩,⟨(R Z2185 u122 122),(R Z5833 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3034 57),(R Z6922 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4565,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1361,(R Z5418 u96 96),Z1361,Z1361⟩,⟨(R u62 Z2365 62),Z6188,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,(R Z7163 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z655,(R (R Z4816 u12 12) u76 76),Z655,Z655⟩,⟨Z1729,Z5561,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6532,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,Z7483,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z854 65),Z4927,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1939,(R Z5689 u117 117),Z1939,Z1939⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6814 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3863,(R Z7716 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4331,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5230,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2244,(R Z5956 u68 68),Z2244,Z2244⟩,⟨Z3116,(R Z6972 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z427 65),(R Z4635 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1448 31),(R Z5436 u96 96),(R u31 Z1448 31),(R u31 Z1448 31)⟩,⟨(R u63 Z2404 63),Z6284,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3446,(R (R Z7270 u52 52) u98 98),Z3446,Z3446⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z4834 u12 12) u76 76) u96 96) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1816 u107 107),(R Z5602 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2613,(R (R Z6684 u52 52) u104 104),Z2613,Z2613⟩,⟨Z3719,(R (R Z7544 u52 52) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u20 Z926 20),Z4969,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1984 7),Z5726,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2837,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2837,Z2837⟩,⟨Z3885,(R (R Z7752 u28 28) u52 52),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3975 u12 12) u76 76),(R Z7763 u28 28),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R Z4975 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5734 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6857 u68 68) u98 98),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z269,(R Z4372 u96 96),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5238 u96 96) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,(R Z5976 u68 68),Z2253,Z2253⟩,⟨(R Z3121 u122 122),Z6978,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z440,Z4666,Z440,Z440⟩,⟨(R u31 Z1461 31),Z5443,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u63 Z2413 63),Z6304,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4841 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z5610 u96 96),Z1822,Z1822⟩,⟨Z2640,Z6708,Z2640,Z2640⟩,⟨Z3735,(R (R Z7559 u52 52) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u12 12) u76 76),(R Z7832 u52 52),(R u65 Z23 65)⟩,⟨Z1047,Z5005,Z1047,Z1047⟩,⟨(R u56 Z2050 56),Z5768,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2941 57),(R (R Z6883 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4439 u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5262,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2297,Z6044,Z2297,Z2297⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7021,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4770 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u31 Z1558 31),Z5494,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2463,Z6400,Z2463,Z2463⟩,⟨Z3530,(R Z7356 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4862 u12 12) u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1871,(R (R Z5634 u96 96) u117 117),Z1871,Z1871⟩,⟨Z2662,(R Z6753 u68 68),Z2662,Z2662⟩,⟨Z3783,(R (R Z7595 u28 28) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4042 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5029,Z1088,Z1088⟩,⟨Z2147,(R (R Z5803 u107 107) u117 117),Z2147,Z2147⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6900,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4519 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1322 90),Z5286,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2344,Z6144,Z2344,Z2344⟩,⟨Z3353,(R Z7077 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z632,(R (R Z4803 u12 12) u76 76),Z632,Z632⟩,⟨(R u65 Z1698 65),Z5536,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u104 104),Z6484,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3644,Z7420,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4887 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),Z5665,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2741 u61 61),(R (R Z6796 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3830,(R (R Z7689 u28 28) u98 98),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4203 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),Z5214,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,(R Z5848 u117 117),Z2196,Z2196⟩,⟨(R (R Z3092 u52 52) u64 64),Z6929,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z387,(R Z4590 u107 107),Z387,Z387⟩,⟨Z1381,Z5423,Z1381,Z1381⟩,⟨(R u126 Z2380 126),Z6224,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,Z7173,Z3413,Z3413⟩⟩,⟨⟨Z667,(R (R Z4821 u12 12) u76 76),Z667,Z667⟩,⟨Z1770,(R Z5573 u117 117),Z1770,Z1770⟩,⟨(R Z2582 u52 52),(R Z6628 u98 98),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3690,(R Z7491 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R Z889 u26 26),Z4932,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1950,Z5709,Z1950,Z1950⟩,⟨(R u126 Z2816 126),(R Z6822 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3874,(R Z7726 u104 104),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3984 u12 12) u76 76),(R Z7799 u98 98),(R u1 Z10 1)⟩,⟨(R u20 Z971 20),(R (R Z4982 u96 96) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2016 71),Z5741,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2888 56),(R (R Z6864 u68 68) u104 104),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z290,Z4390,Z290,Z290⟩,⟨Z1182,(R Z5242 u96 96),Z1182,Z1182⟩,⟨(R Z2264 u12 12),(R (R Z5992 u28 28) u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3191 62),(R Z6984 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4737 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5457,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2429,Z6328,Z2429,Z2429⟩,⟨Z3472,Z7329,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z5615 u96 96),Z1829,Z1829⟩,⟨Z2645,(R Z6719 u68 68),Z2645,Z2645⟩,⟨Z3742,(R Z7568 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4017 u12 12) u76 76),(R Z7843 u104 104),(R u65 Z27 65)⟩,⟨Z1070,Z5010,Z1070,Z1070⟩,⟨(R u57 Z2089 57),(R Z5775 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4445 u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1250 57),Z5269,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2313,Z6057,Z2313,Z2313⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7026,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4774 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5511 u96 96),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2477 u64 64),(R Z6412 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3609,Z7380,Z3609,Z3609⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4869 u12 12) u76 76) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1879,(R Z5641 u96 96),Z1879,Z1879⟩,⟨Z2694,(R Z6760 u68 68),Z2694,Z2694⟩,⟨Z3789,(R Z7608 u98 98),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z5034,Z1103,Z1103⟩,⟨Z2160,(R Z5819 u117 117),Z2160,Z2160⟩,⟨(R u57 Z3021 57),Z6910,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4528,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5292,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2351 62),Z6157,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7126 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z647,(R (R Z4807 u12 12) u76 76),Z647,Z647⟩,⟨(R u65 Z1704 65),Z5544,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2515 57),Z6508,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3651,(R Z7450 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4896 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1926,(R Z5672 u107 107),Z1926,Z1926⟩,⟨Z2772,(R Z6802 u68 68),Z2772,Z2772⟩,⟨Z3840,(R Z7696 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z194,Z4231,Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5222 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,(R Z5874 u68 68),Z2207,Z2207⟩,⟨Z3102,Z6953,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z404 1),(R Z4603 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1390 u95 95),(R Z5427 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2388 126),Z6244,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3422,(R Z7207 u98 98),Z3422,Z3422⟩⟩,⟨⟨Z679,(R (R (R Z4827 u12 12) u76 76) u96 96),Z679,Z679⟩,⟨Z1790,(R (R Z5589 u96 96) u107 107),Z1790,Z1790⟩,⟨Z2593,(R Z6648 u52 52),Z2593,Z2593⟩,⟨Z3707,(R Z7510 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R u90 Z907 90),Z4956,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5713 u117 117),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u56 Z2826 56),(R (R Z6834 u68 68) u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3878,(R Z7732 u52 52),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3993 u12 12) u76 76),(R (R Z7809 u98 98) u104 104),(R u1 Z15 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4986 u96 96),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R Z5754 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6869 u68 68) u104 104),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z294,(R Z4405 u117 117),Z294,Z294⟩,⟨(R u20 Z1193 20),Z5248,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2280,(R Z6008 u68 68),Z2280,Z2280⟩,⟨(R u126 Z3195 126),(R (R Z6993 u28 28) u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4741 u12 12) u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z5475 u107 107),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6348,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3505,Z7336,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4851 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1839 u52 52),(R (R (R Z5621 u96 96) u107 107) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2649,(R Z6725 u68 68),Z2649,Z2649⟩,⟨Z3760,(R Z7586 u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4023 u12 12) u76 76),(R (R Z7848 u52 52) u104 104),(R u65 Z31 65)⟩,⟨(R Z1075 u117 117),Z5015,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2115 121),(R Z5790 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4471,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5273 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2320 u61 61),(R Z6084 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,(R Z7036 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z606,(R (R Z4778 u12 12) u76 76),Z606,Z606⟩,⟨(R u31 Z1614 31),(R Z5515 u96 96),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2487,(R Z6432 u104 104),Z2487,Z2487⟩,⟨Z3615,Z7394,Z3615,Z3615⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1894,Z5655,Z1894,Z1894⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6779 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3806,(R (R Z7625 u52 52) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,Z5040,Z1109,Z1109⟩,⟨Z2166,Z5826,Z2166,Z2166⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6919,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4554 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 Z1352 31),Z5301,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u62 Z2360 62),Z6176,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z7153 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z652,(R (R (R Z4813 u12 12) u76 76) u96 96),Z652,Z652⟩,⟨Z1723,(R Z5551 u107 107),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z6521,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R Z7466 u52 52) u98 98),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),(R Z4924 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1935,Z5680,Z1935,Z1935⟩,⟨(R u62 Z2781 62),(R (R Z6810 u68 68) u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,(R (R Z7710 u52 52) u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4316,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z5926,Z2212,Z2212⟩,⟨Z3107,Z6967,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z421 65),Z4625,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),(R Z5433 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2394 126),Z6268,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,Z7247,Z3441,Z3441⟩⟩,⟨⟨Z689,(R (R (R Z4831 u12 12) u76 76) u96 96),Z689,Z689⟩,⟨(R Z1813 u107 107),(R Z5598 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2610 u98 98) u122 122),Z6664,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3713,(R Z7520 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R Z913 u84 84),(R Z4962 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5719 u107 107),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6838 u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3882,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3999 u12 12) u76 76) u96 96),(R (R Z7817 u52 52) u98 98),(R u65 Z19 65)⟩,⟨Z1023,Z4995,Z1023,Z1023⟩,⟨Z2041,Z5761,Z2041,Z2041⟩,⟨(R u57 Z2935 57),(R Z6878 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z298,(R Z4427 u96 96),Z298,Z298⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5254 u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6024 u52 52) u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3202 126),(R (R Z7014 u52 52) u98 98),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4745 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1521 u26 26),(R Z5484 u117 117),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2454,Z6376,Z2454,Z2454⟩,⟨Z3522,Z7340,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4857 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z5627 u96 96),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2658,(R Z6741 u68 68),Z2658,Z2658⟩,⟨Z3776,(R Z7591 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4031 u12 12) u76 76),Z35,Z35⟩,⟨Z1079,(R Z5021 u107 107),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5796 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2962 121),(R Z6896 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4486,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z5279 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6112,Z2334,Z2334⟩,⟨Z3335,Z7055,Z3335,Z3335⟩⟩,⟨⟨Z623,(R (R Z4799 u12 12) u76 76),Z623,Z623⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u104 104),Z6452,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3633,(R Z7409 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4881 u12 12) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1908,(R Z5659 u117 117),Z1908,Z1908⟩,⟨Z2729,(R Z6786 u68 68),Z2729,Z2729⟩,⟨Z3826,(R Z7633 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5208,Z1118,Z1118⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z5839 u117 117),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨(R u121 Z3046 121),(R Z6924 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4567,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,Z5419,Z1369,Z1369⟩,⟨(R u62 Z2367 62),Z6192,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,(R Z7164 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R (R Z4817 u12 12) u76 76) u107 107),Z657,Z657⟩,⟨Z1734,(R Z5562 u117 117),Z1734,Z1734⟩,⟨(R Z2556 u117 117),(R Z6568 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3672,(R Z7484 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R Z4928 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1942,Z5691,Z1942,Z1942⟩,⟨(R u62 Z2789 62),(R Z6815 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3864,Z7717,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4339,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5231 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2245,(R Z5960 u68 68),Z2245,Z2245⟩,⟨Z3117,(R Z6974 u98 98),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1449 31),(R Z5437 u96 96),(R u31 Z1449 31),(R u31 Z1449 31)⟩,⟨(R u63 Z2407 63),(R Z6288 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3447,(R (R Z7285 u52 52) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4836 u12 12) u76 76) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1817 u107 107),(R (R Z5604 u96 96) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2630,(R Z6688 u104 104),Z2630,Z2630⟩,⟨Z3722,(R Z7547 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z943,Z4971,Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z5728 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2839 63),(R (R Z6844 u28 28) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3886,(R (R Z7754 u28 28) u104 104),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3976 u12 12) u76 76),(R (R Z7764 u28 28) u52 52),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R Z4979 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z6858 u68 68) u98 98) u104 104),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,Z4376,Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5239 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z5980 u68 68),Z2254,Z2254⟩,⟨(R Z3123 u122 122),Z6979,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4679 u117 117),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1490,Z5446,Z1490,Z1490⟩,⟨(R u63 Z2417 63),Z6308,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3469,Z7308,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4842 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R Z5611 u96 96),Z1823,Z1823⟩,⟨Z2642,(R Z6712 u52 52),Z2642,Z2642⟩,⟨Z3737,Z7563,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4013 u12 12) u76 76) u107 107),(R Z7834 u104 104),(R u65 Z24 65)⟩,⟨Z1049,Z5006,Z1049,Z1049⟩,⟨Z2052,Z5769,Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4440 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5264 u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2304,Z6048,Z2304,Z2304⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7023,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z519,(R (R (R Z4771 u12 12) u76 76) u96 96),Z519,Z519⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5495 u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2469,Z6404,Z2469,Z2469⟩,⟨Z3531,(R (R Z7357 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z758,(R (R (R Z4864 u12 12) u76 76) u117 117),Z758,Z758⟩,⟨Z1874,(R Z5636 u96 96),Z1874,Z1874⟩,⟨Z2663,(R (R Z6756 u68 68) u98 98),Z2663,Z2663⟩,⟨Z3784,(R Z7596 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4043 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1098,Z5030,Z1098,Z1098⟩,⟨Z2151,(R (R Z5812 u107 107) u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4523,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1328 90),Z5287,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3355,(R Z7097 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z635,(R (R (R Z4804 u12 12) u76 76) u107 107),Z635,Z635⟩,⟨(R u65 Z1700 65),Z5537,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6488 u52 52),Z2507,Z2507⟩,⟨Z3645,(R Z7421 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1923 u117 117),Z5666,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2743 u61 61),(R (R Z6798 u68 68) u98 98),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3833,(R (R Z7692 u28 28) u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4204 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),Z5215,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,(R Z5853 u117 117),Z2198,Z2198⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6931,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4595 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5424,Z1387,Z1387⟩,⟨(R u126 Z2382 126),Z6232,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3415,Z7176,Z3415,Z3415⟩⟩,⟨⟨Z675,(R (R (R Z4822 u12 12) u76 76) u117 117),Z675,Z675⟩,⟨Z1773,(R Z5577 u117 117),Z1773,Z1773⟩,⟨Z2585,Z6632,Z2585,Z2585⟩,⟨Z3691,Z7494,Z3691,Z3691⟩⟩,⟨⟨(R u90 Z895 90),(R Z4933 u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1959,Z5710,Z1959,Z1959⟩,⟨(R u126 Z2818 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3875,(R Z7728 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3990 u12 12) u76 76),(R (R Z7801 u52 52) u98 98),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z4983 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2018 71),(R Z5743 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2894 56),(R Z6865 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z291,Z4391,Z291,Z291⟩,⟨(R u20 Z1187 20),(R (R Z5243 u96 96) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2267 u12 12),(R (R Z6000 u68 68) u98 98),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 Z3192 62),Z6985,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1498 u94 94),Z5465,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2431,(R Z6332 u104 104),Z2431,Z2431⟩,⟨Z3491,Z7332,Z3491,Z3491⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4847 u12 12) u76 76),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1831,(R (R Z5617 u96 96) u107 107),Z1831,Z1831⟩,⟨Z2646,(R Z6720 u68 68),Z2646,Z2646⟩,⟨Z3756,(R Z7578 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4018 u12 12) u76 76),(R (R Z7844 u52 52) u104 104),(R u65 Z28 65)⟩,⟨(R Z1072 u117 117),(R Z5012 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2093 57),Z5777,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4447 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5270,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2316 u61 61),Z6060,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3317,(R Z7032 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4775 u12 12) u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u31 Z1574 31),(R (R Z5512 u96 96) u107 107),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2480 u64 64),(R Z6420 u98 98),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,Z7384,Z3610,Z3610⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4870 u12 12) u76 76) u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1885,(R (R Z5643 u96 96) u117 117),Z1885,Z1885⟩,⟨Z2695,(R (R Z6762 u52 52) u68 68),Z2695,Z2695⟩,⟨Z3801,(R Z7613 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4071 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨Z2161,Z5821,Z2161,Z2161⟩,⟨(R u57 Z3022 57),Z6911,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4539 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5294 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2354 62),Z6160,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R (R Z7132 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z649,(R (R Z4808 u12 12) u76 76),Z649,Z649⟩,⟨(R Z1706 u98 98),Z5545,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u57 Z2516 57),Z6512,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3656,(R (R Z7451 u28 28) u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z5673 u107 107),Z1928,Z1928⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6803 u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3854,(R Z7705 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4239 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z5224,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2208,Z5878,Z2208,Z2208⟩,⟨Z3104,(R Z6957 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4607 u107 107) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1391,Z5429,Z1391,Z1391⟩,⟨(R u126 Z2390 126),Z6248,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩,⟨⟨Z680,(R (R (R Z4828 u12 12) u76 76) u96 96),Z680,Z680⟩,⟨Z1791,(R Z5590 u96 96),Z1791,Z1791⟩,⟨Z2599,Z6652,Z2599,Z2599⟩,⟨Z3708,(R Z7512 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u90 Z908 90),Z4958,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z1973 u98 98) u104 104),Z5715,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6835 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3879,(R (R Z7741 u28 28) u98 98),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3994 u12 12) u76 76),(R (R (R Z7810 u52 52) u98 98) u104 104),(R u1 Z16 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4987 u96 96) u117 117),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),(R Z5755 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z6874 u68 68) u104 104),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4407 u117 117),Z295,Z295⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5249 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2282,(R (R Z6012 u68 68) u104 104),Z2282,Z2282⟩,⟨(R u126 Z3197 126),(R Z6995 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,(R (R (R Z4742 u12 12) u76 76) u107 107),Z484,Z484⟩,⟨(R u62 Z1515 62),(R (R Z5477 u107 107) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2451 u127 127),Z6352,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3509,Z7337,Z3509,Z3509⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4852 u12 12) u76 76),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1842 u52 52),(R (R Z5623 u96 96) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2651,(R (R Z6726 u68 68) u104 104),Z2651,Z2651⟩,⟨Z3762,Z7587,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4026 u12 12) u76 76),(R Z7849 u52 52),(R u65 Z32 65)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5791 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2959 121),(R Z6893 u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4472,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z5275,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2321 u61 61),Z6089,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,Z7037,Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R Z4779 u12 12) u76 76),Z609,Z609⟩,⟨Z1620,(R Z5516 u96 96),Z1620,Z1620⟩,⟨Z2490,Z6440,Z2490,Z2490⟩,⟨Z3616,Z7396,Z3616,Z3616⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4876 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1897,Z5656,Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6780 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3808,Z7629,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4087 u107 107),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1112,Z5042,Z1112,Z1112⟩,⟨Z2169,(R Z5828 u117 117),Z2169,Z2169⟩,⟨(R u57 Z3032 57),Z6920,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4555 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1355,(R Z5303 u117 117),Z1355,Z1355⟩,⟨(R u62 Z2362 62),Z6180,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z7154,Z3382,Z3382⟩⟩,⟨⟨Z653,(R (R Z4814 u12 12) u76 76),Z653,Z653⟩,⟨Z1724,Z5559,Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z6524,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,(R Z7479 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),Z4925,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1936,(R Z5683 u117 117),Z1936,Z1936⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6811 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3861,(R Z7713 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4319 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5228,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2242,(R Z5934 u104 104),Z2242,Z2242⟩,⟨Z3114,Z6968,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z422 65),Z4627,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5434 u96 96) u107 107),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2401,Z6272,Z2401,Z2401⟩,⟨Z3443,(R (R Z7249 u28 28) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z693,(R (R (R Z4832 u12 12) u76 76) u96 96),Z693,Z693⟩,⟨Z1814,(R Z5600 u96 96),Z1814,Z1814⟩,⟨(R (R Z2611 u98 98) u122 122),Z6672,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3716,(R Z7539 u98 98),Z3716,Z3716⟩⟩,⟨⟨Z917,(R Z4966 u96 96),Z917,Z917⟩,⟨Z1977,(R Z5723 u107 107),Z1977,Z1977⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3883,(R (R Z7749 u28 28) u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4002 u12 12) u76 76),(R Z7823 u104 104),(R u65 Z20 65)⟩,⟨Z1032,Z5002,Z1032,Z1032⟩,⟨(R u56 Z2042 56),Z5762,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2936 57),(R (R Z6879 u52 52) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4428 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5258,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6028 u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3207 126),Z7016,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,(R (R Z4746 u12 12) u76 76),Z493,Z493⟩,⟨(R u31 Z1554 31),Z5486,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2456,Z6380,Z2456,Z2456⟩,⟨Z3524,(R Z7341 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R Z5628 u96 96) u117 117),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2659,(R (R Z6743 u68 68) u104 104),Z2659,Z2659⟩,⟨Z3778,(R (R Z7592 u28 28) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4034 u12 12) u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1081,(R Z5022 u107 107),Z1081,Z1081⟩,⟨(R Z2131 u107 107),(R Z5797 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2963 121),Z6897,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4491,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R (R Z5281 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6120,Z2336,Z2336⟩,⟨Z3337,Z7056,Z3337,Z3337⟩⟩,⟨⟨Z625,(R (R (R Z4800 u12 12) u76 76) u96 96),Z625,Z625⟩,⟨(R u1 Z1666 1),Z5532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u104 104),Z6468,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3635,Z7412,Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R Z4883 u12 12) u76 76),Z811,Z811⟩,⟨Z1919,Z5661,Z1919,Z1919⟩,⟨Z2735,(R (R Z6788 u68 68) u104 104),Z2735,Z2735⟩,⟨Z3827,(R Z7641 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4107 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5209 u96 96),Z1121,Z1121⟩,⟨(R (R Z2187 u98 98) u122 122),Z5841,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u121 Z3048 121),Z6925,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4569,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,Z5420,Z1375,Z1375⟩,⟨(R u62 Z2368 62),Z6208,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,(R (R Z7165 u52 52) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4818 u12 12) u76 76),Z663,Z663⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨Z2560,(R Z6604 u98 98),Z2560,Z2560⟩,⟨Z3675,(R Z7486 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z859,Z4929,Z859,Z859⟩,⟨Z1945,Z5696,Z1945,Z1945⟩,⟨(R u62 Z2790 62),(R (R Z6816 u52 52) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3866,Z7719,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z247,Z4343,Z247,Z247⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5235 u96 96),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2247,(R Z5964 u68 68),Z2247,Z2247⟩,⟨(R Z3118 u122 122),Z6975,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1450 31),(R Z5438 u96 96),(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2408,Z6292,Z2408,Z2408⟩,⟨Z3451,(R Z7290 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4838 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1818,(R Z5606 u96 96),Z1818,Z1818⟩,⟨Z2632,(R Z6701 u52 52),Z2632,Z2632⟩,⟨Z3729,(R Z7550 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z958,Z4972,Z958,Z958⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2842 63),(R (R Z6845 u28 28) u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R (R Z3895 u12 12) u76 76),(R (R Z7757 u28 28) u52 52),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3982 u12 12) u76 76),(R (R Z7768 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z4980 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z5738,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6859 u68 68) u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z271,Z4379,Z271,Z271⟩,⟨(R u71 Z1171 71),(R Z5240 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z5984 u68 68),Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6980 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4734 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5454,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u63 Z2418 63),(R Z6320 u98 98),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3470,Z7309,Z3470,Z3470⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z4843 u12 12) u76 76),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1825,(R Z5612 u96 96),Z1825,Z1825⟩,⟨Z2643,(R Z6713 u68 68),Z2643,Z2643⟩,⟨Z3738,(R Z7564 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4014 u12 12) u76 76) u107 107),Z7839,(R u65 Z25 65)⟩,⟨Z1051,Z5007,Z1051,Z1051⟩,⟨Z2083,(R Z5770 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4442 u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5266,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2306,Z6052,Z2306,Z2306⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7024,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4772 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5509 u96 96),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2472,Z6408,Z2472,Z2472⟩,⟨Z3534,(R Z7371 u98 98),Z3534,Z3534⟩⟩,⟨⟨Z774,(R (R Z4866 u12 12) u76 76),Z774,Z774⟩,⟨Z1876,(R Z5638 u96 96),Z1876,Z1876⟩,⟨Z2664,(R Z6757 u68 68),Z2664,Z2664⟩,⟨Z3786,(R Z7605 u98 98),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4044 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,Z5031,Z1100,Z1100⟩,⟨Z2157,Z5817,Z2157,Z2157⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6904,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z334,Z4524,Z334,Z334⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5288 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2346,(R Z6149 u104 104),Z2346,Z2346⟩,⟨Z3359,(R Z7102 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z644,(R (R Z4805 u12 12) u76 76),Z644,Z644⟩,⟨(R u65 Z1701 65),(R Z5538 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6492,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,Z7441,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4892 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1924,(R Z5668 u117 117),Z1924,Z1924⟩,⟨(R Z2744 u61 61),(R Z6799 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3835,(R Z7693 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4207,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1128 u94 94),Z5216,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2202,(R Z5858 u117 117),Z2202,Z2202⟩,⟨(R (R Z3094 u28 28) u64 64),Z6934,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4598 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u95 95),Z5425,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u126 Z2384 126),Z6236,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z7203,Z3417,Z3417⟩⟩,⟨⟨Z676,(R (R Z4824 u12 12) u76 76),Z676,Z676⟩,⟨Z1787,(R Z5587 u96 96),Z1787,Z1787⟩,⟨(R Z2586 u52 52),(R Z6636 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3692,Z7497,Z3692,Z3692⟩⟩,⟨⟨Z897,Z4935,Z897,Z897⟩,⟨Z1960,Z5711,Z1960,Z1960⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6831 u68 68) u98 98),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3876,Z7729,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3991 u12 12) u76 76),(R (R Z7806 u52 52) u98 98),(R u1 Z13 1)⟩,⟨(R u20 Z976 20),(R Z4984 u96 96),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2019 71),(R Z5748 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z6866 u68 68),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z292,Z4392,Z292,Z292⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5245 u96 96),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R Z2268 u12 12),(R Z6001 u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u62 Z3193 62),Z6986,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z473,(R (R Z4739 u12 12) u76 76),Z473,Z473⟩,⟨(R u62 Z1504 62),Z5466,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6337,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3501,(R Z7333 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4849 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,(R (R Z5618 u96 96) u107 107),Z1833,Z1833⟩,⟨Z2647,(R (R Z6723 u68 68) u98 98),Z2647,Z2647⟩,⟨Z3758,Z7581,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4021 u12 12) u76 76),(R Z7845 u104 104),(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),Z5013,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2095 57),(R Z5779 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4455 u96 96) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5271,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2318 u61 61),Z6076,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3318,Z7033,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4776 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1608 31),(R Z5513 u96 96),(R u31 Z1608 31),(R u31 Z1608 31)⟩,⟨Z2481,Z6424,Z2481,Z2481⟩,⟨Z3611,(R (R Z7390 u52 52) u104 104),Z3611,Z3611⟩⟩,⟨⟨Z788,(R (R (R Z4871 u12 12) u76 76) u107 107),Z788,Z788⟩,⟨Z1888,(R (R Z5648 u96 96) u117 117),Z1888,Z1888⟩,⟨Z2700,(R Z6767 u68 68),Z2700,Z2700⟩,⟨Z3803,Z7614,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4072 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1106,Z5037,Z1106,Z1106⟩,⟨Z2162,Z5823,Z2162,Z2162⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6916,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4540 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5296,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),Z6168,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,(R Z7145 u98 98),Z3376,Z3376⟩⟩,⟨⟨Z650,(R (R (R Z4809 u12 12) u76 76) u117 117),Z650,Z650⟩,⟨Z1714,(R Z5547 u117 117),Z1714,Z1714⟩,⟨(R u57 Z2518 57),(R Z6513 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3658,(R Z7461 u98 98),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1929,(R Z5675 u107 107),Z1929,Z1929⟩,⟨(R u62 Z2777 62),(R (R Z6804 u52 52) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3858,(R (R Z7707 u98 98) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5225,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2209,Z5898,Z2209,Z2209⟩,⟨Z3105,(R Z6961 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1392 u95 95),(R Z5431 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2391 126),Z6252,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z683,(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),Z683,Z683⟩,⟨Z1794,(R Z5591 u96 96),Z1794,Z1794⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6656 u104 104),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3710,Z7515,Z3710,Z3710⟩⟩,⟨⟨Z909,Z4959,Z909,Z909⟩,⟨(R Z1974 u104 104),(R Z5717 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6836 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3880,(R (R Z7742 u28 28) u98 98),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3996 u12 12) u76 76),(R Z7812 u98 98),(R u1 Z17 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z4991,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z2024 u104 104),(R (R Z5757 u107 107) u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R (R Z6876 u52 52) u68 68) u104 104),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z296,(R Z4408 u117 117),Z296,Z296⟩,⟨(R u56 Z1197 56),Z5250,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2285,(R Z6016 u68 68),Z2285,Z2285⟩,⟨(R u126 Z3198 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4743 u12 12) u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),Z5481,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6356,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3512,(R Z7338 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4853 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1852,(R Z5625 u96 96),Z1852,Z1852⟩,⟨Z2655,(R (R Z6729 u52 52) u68 68),Z2655,Z2655⟩,⟨Z3763,(R (R Z7589 u28 28) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4028 u12 12) u76 76),(R Z7852 u52 52),(R u65 Z33 65)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R (R Z5792 u107 107) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2960 121),Z6894,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4475,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R Z5277 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z6092,Z2325,Z2325⟩,⟨Z3326,(R Z7045 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R (R Z4780 u12 12) u76 76) u117 117),Z620,Z620⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5517 u96 96) u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2493,(R Z6444 u52 52),Z2493,Z2493⟩,⟨Z3619,Z7398,Z3619,Z3619⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4877 u12 12) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1898,Z5657,Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6782 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3809,(R Z7630 u52 52),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,⟨Z1114,(R Z5043 u117 117),Z1114,Z1114⟩,⟨(R (R Z2183 u98 98) u122 122),Z5830,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4563,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u31 Z1358 31),(R Z5308 u117 117),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u62 Z2364 62),Z6184,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,(R Z7158 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z654,(R (R Z4815 u12 12) u76 76),Z654,Z654⟩,⟨Z1726,Z5560,Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z6528 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R (R Z7481 u52 52) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),Z4926,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6813 u68 68) u104 104),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3862,Z7714,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4320 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z5229,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z5942,Z2243,Z2243⟩,⟨Z3115,(R Z6969 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z424 65),Z4628,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5435 u96 96),Z1447,Z1447⟩,⟨Z2402,(R Z6276 u104 104),Z2402,Z2402⟩,⟨Z3445,(R (R Z7267 u98 98) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4833 u12 12) u76 76) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1815 u107 107),(R Z5601 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z6680 u104 104),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3718,(R (R Z7541 u98 98) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u20 Z924 20),Z4968,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1981 7),Z5725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R (R Z6841 u28 28) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3884,(R Z7750 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4003 u12 12) u76 76),(R (R Z7825 u52 52) u104 104),(R u65 Z21 65)⟩,⟨Z1044,(R Z5003 u107 107),Z1044,Z1044⟩,⟨(R u56 Z2044 56),(R Z5764 u117 117),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2939 57),(R Z6880 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4431 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5260,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6032,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7018,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u31 Z1555 31),Z5488,(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2459,(R Z6384 u104 104),Z2459,Z2459⟩,⟨Z3527,Z7342,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4860 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5630 u96 96),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2660,(R Z6744 u68 68),Z2660,Z2660⟩,⟨Z3780,(R Z7593 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5023 u107 107),Z1082,Z1082⟩,⟨Z2136,(R (R Z5798 u107 107) u117 117),Z2136,Z2136⟩,⟨(R (R u121 Z2964 121) u122 122),Z6898,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4500 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R Z5283 u107 107),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2339,Z6124,Z2339,Z2339⟩,⟨Z3351,Z7062,Z3351,Z3351⟩⟩,⟨⟨Z628,(R (R Z4801 u12 12) u76 76),Z628,Z628⟩,⟨(R u1 Z1669 1),Z5534,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2504 u104 104),Z6472,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3637,(R Z7413 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4884 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u117 117),(R Z5663 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2738,(R Z6789 u68 68),Z2738,Z2738⟩,⟨Z3828,(R (R Z7650 u28 28) u52 52),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4197,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),Z5211,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z5843 u117 117),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u121 Z3059 121),Z6926,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4573 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,Z5421,Z1376,Z1376⟩,⟨Z2370,Z6212,Z2370,Z2370⟩,⟨Z3390,(R Z7168 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z665,(R (R Z4819 u12 12) u76 76),Z665,Z665⟩,⟨Z1736,(R Z5568 u117 117),Z1736,Z1736⟩,⟨Z2579,(R Z6616 u98 98),Z2579,Z2579⟩,⟨Z3677,(R Z7488 u52 52),Z3677,Z3677⟩⟩,⟨⟨Z864,Z4930,Z864,Z864⟩,⟨Z1948,(R Z5698 u117 117),Z1948,Z1948⟩,⟨(R u62 Z2792 62),(R Z6817 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3868,(R Z7723 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z267,(R Z4355 u117 117),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5236 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2248,(R Z5968 u68 68),Z2248,Z2248⟩,⟨(R Z3119 u122 122),Z6976,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4658 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1455,(R (R Z5439 u96 96) u117 117),Z1455,Z1455⟩,⟨(R u63 Z2409 63),Z6296,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3455,(R Z7292 u52 52),Z3455,Z3455⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4839 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1819,(R (R Z5608 u96 96) u107 107),Z1819,Z1819⟩,⟨(R Z2634 u52 52),(R Z6704 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3732,(R Z7557 u104 104),Z3732,Z3732⟩⟩,⟨⟨Z961,Z4973,Z961,Z961⟩,⟨(R u7 Z1990 7),Z5732,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3967,(R (R Z7759 u28 28) u104 104),Z3967,Z3967⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32531 ok32531)
