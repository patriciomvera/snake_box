import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s32195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960223064088) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 102266124582956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 1130500272620437512) (lf 51132458688581) (lf 51132458688581)) (node (lf 59930564976683) (lf 7969741127546529169444) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1269899) (lf 1026932871938015239) (lf 1269899) (lf 1269899)) (node (lf 11879686289) (lf 900819988146356278) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 130853024735270) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1693419988264583256) (lf 127555698294832) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1286291) (lf 12214255640) (lf 1286291) (lf 1286291)) (node (lf 12819292335) (lf 9150566947541339553850) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 7969624018563054534664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 8191291228506517274698) (lf 3424537) (lf 3424537))) (node (node (lf 1564831) (lf 7822257242551085383708) (lf 1564831) (lf 1564831)) (node (lf 113812943986883) (lf 123159530176596) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181492323) (lf 1071975467697504264) (lf 7181492323) (lf 7181492323)) (lf 3440987))) (node (node (node (lf 1204363) (lf 1116978478823964700) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8265060173910305767468) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301325) (lf 1130507969470382092) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 7674728330355460833316) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 14630838362) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515685) (lf 125356540198966) (lf 1515685) (lf 1515685)) (node (lf 102762974726248130400632900) (lf 1130512369932877872) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958557) (lf 127556101013566) (lf 958557) (lf 958557))) (node (node (lf 100065692762246) (lf 13690830872) (lf 100065692762246) (lf 100065692762246)) (node (lf 5033730115) (lf 8043735289215570313288) (lf 5033730115) (lf 5033730115)) (node (lf 6241755165) (lf 6272640657369000624136) (lf 6241755165) (lf 6241755165)) (lf 3309867)) (node (node (lf 2886000675) (lf 7822338307344378200092) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 9150621005030519259220) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108474425509) (lf 7969759128750899150860) (lf 128108474425509) (lf 128108474425509)) (lf 3539301))) (node (node (node (lf 11074084997) (lf 954863185889493046) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 11543593004) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1130493676758532122) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 1026940571136852058) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651826838) (lf 7822320309438543102010) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 16846274744) (lf 48933972287513) (lf 48933972287513)) (node (lf 25636356158) (lf 972891881070067792) (lf 25636356158) (lf 25636356158))) (node (node (lf 120407060603027) (lf 1026940568519524376) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 9150593976835685220424) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376087583) (lf 7674638242969750470664) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 6778298373) (lf 123155772080156) (lf 6778298373) (lf 6778298373)) (node (lf 128107132035269) (lf 16643981418) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777123) (lf 1071967771384430604) (lf 131407277777123) (lf 131407277777123)) (lf 3506545))) (node (node (node (lf 1630343) (lf 981886982677020730) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 1116987273641803820) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 138001058660388) (lf 53331750395977) (lf 53331750395977)) (node (lf 1126035161941164210) (lf 7969930279830390702118) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1450129) (lf 10469212184) (lf 1450129) (lf 1450129)) (node (lf 1126004372998078634) (lf 8043735281518988918842) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354006204616) (lf 138004682850378) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326217) (lf 7969930296323065118788) (lf 3326217) (lf 3326217))) (node (node (lf 1286299) (lf 8412490002516081475612) (lf 1286299) (lf 1286299)) (node (lf 125907571875973) (lf 136353133035596) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025212113) (lf 7453367386077380771848) (lf 123710025212113) (lf 123710025212113)) (lf 3342667)) (node (node (lf 819750800901554310) (lf 1035913683316555804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 1117015860944126048) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394310) (lf 7305793441184017317910) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 123154631229464) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 8486340038001930223660) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1130511267736879112) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630362445917274154) (lf 1044928583044513828) (lf 1630362445917274154) (lf 1630362445917274154))) (node (node (lf 42334217805837) (lf 14227767303) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499315) (lf 8043699250522946633782) (lf 1499315) (lf 1499315)) (node (lf 6107603027) (lf 1130507971483648042) (lf 6107603027) (lf 6107603027)) (node (lf 136905775456473) (lf 7674728336952530599984) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14295474309) (lf 12482723864) (lf 14295474309) (lf 14295474309)) (node (lf 1564857) (lf 9150593969139103825978) (lf 1564857) (lf 1564857)) (node (lf 9224362949183415074970) (lf 7305586267904576503816) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195163) (lf 1044953874765119568) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 8412553052910864777244) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 136353669906516) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 1597587) (lf 918828887084204039) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1130525561656688652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 1044953871812329508) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 8412697182392592056374) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368595) (lf 138004279984176) (lf 14564368595) (lf 14564368595)) (node (lf 1711431637323710524) (lf 936856486981271620) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 153937533673480) (lf 14227767320) (lf 153937533673480) (lf 153937533673480)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 14832853149) (lf 7674593206973476683784) (lf 14832853149) (lf 14832853149)) (lf 3424567)) (node (node (lf 11476967587) (lf 8412634117704157593628) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 126458467762266) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130307766132901) (lf 7969786150348663422988) (lf 130307766132901) (lf 130307766132901)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 981884783653765174) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 8486484153190006341676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 1130500273828397082) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1117015860944044039) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 8412616119798322495546) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 1130525565012131902) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868947) (lf 1035953265466703896) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926708908190) (lf 882806691161735176) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260741)) (node (node (lf 11611185285) (lf 136349911810076) (lf 11611185285) (lf 11611185285)) (node (lf 128107668971721) (lf 9150593986731289870426) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407277777095) (lf 8191048005539336503318) (lf 131407277777095) (lf 131407277777095)) (lf 3473779))) (node (node (node (lf 4899151881) (lf 1116994970222804999) (lf 4899151881) (lf 4899151881)) (node (lf 11745452199) (lf 102266795671606) (lf 11745452199) (lf 11745452199)) (node (lf 6510223377) (lf 1130525563267301412) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 130857454321702) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 819749693805658136) (lf 1812127763) (lf 1812127763)) (node (lf 4094124077) (lf 954865382698156090) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189259) (lf 130856380178520) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260685) (lf 8191327254005001420868) (lf 3260685) (lf 3260685))) (node (node (lf 1286285) (lf 6863008536317934354460) (lf 1286285) (lf 1286285)) (node (lf 8412670172896167502018) (lf 981896876067078220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321425) (lf 1044942874816839688) (lf 15101321425) (lf 15101321425)) (lf 3244369)) (node (node (lf 8486322024707295297670) (lf 7527091331768779194412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 1117019159479009382) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 6272631660065350516762) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 109962706092076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 1130522262853320712) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 7305703376888051138596) (lf 7315742821) (lf 7315742821))) (node (node (lf 112710479126669) (lf 1008922871206674439) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 116560447045686) (lf 12550856883) (lf 12550856883)) (node (lf 14295916739) (lf 1130517867088445482) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 7969930285327948841008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237015) (lf 1116994970222805016) (lf 1237015) (lf 1237015)) (node (lf 2105535) (lf 1116994970223198266) (lf 2105535) (lf 2105535)) (node (lf 6241869909) (lf 6493992579054663139336) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 130857454731352) (lf 3490077) (lf 3490077))) (node (node (lf 1302685) (lf 7527172387765978988572) (lf 1302685) (lf 1302685)) (node (lf 1035941177349128326) (lf 9150566961834990714964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1035953273856082082) (lf 828752500785184780) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3490145))) (node (node (node (lf 872488965) (lf 981879282806915079) (lf 872488965) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 8412670155297269645356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1130496975025029142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040706222) (lf 828755801064947750) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302667) (lf 15436177510) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 8486511180285328752694) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368581) (lf 138002266783818) (lf 14564368581) (lf 14564368581)) (node (lf 2105581) (lf 130855038550084) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 1035944469373550616) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 126457259802696) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 6494019600652427411464) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 12013854883) (lf 116558702215196) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 126458870415456) (lf 110514274869385) (lf 110514274869385)) (node (lf 1062977070778040484) (lf 909828289194442764) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457387))) (node (node (node (lf 1105927) (lf 100064887128118) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 8486511174787770613804) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 1130514567479771162) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 130854233096230) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 125353654567012) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399019) (lf 112162668904506) (lf 34638710399019) (lf 34638710399019)) (node (lf 103972048137830297449857048) (lf 1130514570298343492) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3350935) (lf 130856783380574) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 6715389547731715719196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 8486457149184428113996) (lf 125907571876035) (lf 125907571876035)) (node (lf 122610177917086) (lf 972878683709308936) (lf 122610177917086) (lf 122610177917086)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 981870487788011548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769540) (lf 1035947768177016922) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608413863) (lf 882806692101259286) (lf 128108608413863) (lf 128108608413863)) (lf 3424633))) (node (node (node (lf 109960357789828) (lf 13422878792) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 837769593363054646) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 101166210785318) (lf 123709085573321) (lf 123709085573321)) (node (lf 974951) (lf 909828291207708714) (lf 974951) (lf 974951))) (node (node (lf 1237139) (lf 11543085080) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 125356808634426) (lf 1564735) (lf 1564735)) (node (lf 12765570287955625001034) (lf 16846274792) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 1071967775276744774) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 9150593979034708475980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345441489) (lf 8191246156226359771144) (lf 141302345441489) (lf 141302345441489)) (lf 3424597)) (node (node (lf 3288637449) (lf 8264961094718503436332) (lf 3288637449) (lf 3288637449)) (node (lf 927853687049044106) (lf 138002668888144) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136904835915977) (lf 828759098794573850) (lf 136904835915977) (lf 136904835915977)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 918820095219302428) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 9150485875051465343020) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130493675819008012) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 936849888569327652) (lf 893005) (lf 893005))) (node (node (lf 6346382602072256233604) (lf 1026937269984591879) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 954863183674900534) (lf 12550824083) (lf 12550824083)) (node (lf 981901281160872082) (lf 138004682588202) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121531562716496056) (lf 130857454403632) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10256632915856606773254) (lf 1008916274136809496) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2105521) (lf 8265060189303468556360) (lf 2105521) (lf 2105521)) (node (lf 6510321741) (lf 7674584199774221926408) (lf 6510321741) (lf 6510321741)) (lf 3457321)) (node (node (lf 1843345) (lf 8265042150715703230492) (lf 1843345) (lf 1843345)) (node (lf 40136939708425) (lf 9150593983432754987092) (lf 40136939708425) (lf 40136939708425)) (node (lf 107598678076771388835266596) (lf 828753600296828940) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 900819985864507399) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577771) (lf 119858310889516) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 1130514567211335702) (lf 5436465223) (lf 5436465223)) (node (lf 24696946736) (lf 7305703377987562766374) (lf 24696946736) (lf 24696946736))) (node (node (lf 1433735) (lf 16643981323) (lf 1433735) (lf 1433735)) (node (lf 7010591510958326464662) (lf 1035927976967716918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 122058139672670) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986733119) (lf 127556637884486) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590957989897477251082) (lf 15301640216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 8412697192288196706376) (lf 1613893) (lf 1613893)) (node (lf 6510338139) (lf 1071950178929688584) (lf 6510338139) (lf 6510338139)) (lf 3211583)) (node (node (lf 8338730055520019054755) (lf 8486457122796149047324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906183) (lf 15301689444) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892455) (lf 127555697999884) (lf 1892455) (lf 1892455)) (lf 3408241))) (node (node (node (lf 581639) (lf 954865384912748602) (lf 581639) (lf 581639)) (node (lf 4228259887) (lf 1026915280154820652) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 138004682457114) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 7969876236634862157862) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 837755296490422296) (lf 14026940557) (lf 14026940557)) (node (lf 11584834534455804051498) (lf 8486421110491804434490) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930377) (lf 1130525565549002822) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 7822194192156302082076) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 123158993305676) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018385) (lf 7231979435594699227144) (lf 53332690018385) (lf 53332690018385)) (lf 3162443)) (node (node (lf 6912663591) (lf 1008892085552283676) (lf 6912663591) (lf 6912663591)) (node (lf 8560262142083443769480) (lf 1026943867457142880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 135805726941383) (lf 999900282413105174) (lf 135805726941383) (lf 135805726941383)) (lf 3187075))) (node (node (node (lf 221195) (lf 13691347020) (lf 221195) (lf 221195)) (node (lf 3288702993) (lf 109963377180726) (lf 3288702993) (lf 3288702993)) (node (lf 123709085524113) (lf 1130512369261789222) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 7969930282029413957674) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 1116987273641295896) (lf 10403111059) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 8265123232001670463546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610379350171) (lf 6493884492663606050824) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 1071971073811677254) (lf 3162391) (lf 3162391))) (node (node (lf 6375596055) (lf 819740901202378780) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1035940071595622476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445746397716005191888) (lf 1044949471886704648) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227993)) (node (node (lf 1400875) (lf 9150404810258172526636) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130488177992351752) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 8191210137324945391642) (lf 128108541542600) (lf 128108541542600)) (lf 85771235328024))))) (node (node (node (node (node (lf 155653) (lf 116557561364504) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 8043618180232095678508) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 101164197519368) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 1044926384021225508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 112159515033676) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 9150485880549023481910) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322158224) (lf 138004682555430) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161204) (lf 130854233178160) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295474323) (lf 1008906378532012056) (lf 14295474323) (lf 14295474323)) (node (lf 12819292319) (lf 8412724206189379584058) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 1071933686255026184) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3490073) (lf 1044953874362466378) (lf 3490073) (lf 3490073))) (node (node (lf 1826975) (lf 102265050841116) (lf 1826975) (lf 1826975)) (node (lf 127007083520195) (lf 125358553464916) (lf 127007083520195) (lf 127007083520195)) (node (lf 7181459523) (lf 130857454075912) (lf 7181459523) (lf 7181459523)) (lf 3473755))) (node (node (node (lf 1335435) (lf 837764092583575559) (lf 1335435) (lf 1335435)) (node (lf 33538124898317) (lf 8412634126500250615852) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 1130512367516958732) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 7674737337554715590692) (lf 15906676941) (lf 15906676941))) (node (node (lf 647185) (lf 14630469643) (lf 647185) (lf 647185)) (node (lf 12349489316) (lf 126456051843126) (lf 12349489316) (lf 12349489316)) (node (lf 12544308438262711230546) (lf 1130514568956166192) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 893021) (lf 130854635896894) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 1008918473160097816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 8265096218100487585864) (lf 5033746499) (lf 5033746499)) (node (lf 15101305051) (lf 828753600028393480) (lf 15101305051) (lf 15101305051)) (lf 3391789)) (node (node (lf 3422904355) (lf 112160655638556) (lf 3422904355) (lf 3422904355)) (node (lf 44535120437257) (lf 1117009263874359380) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497681061) (lf 1044928581433901068) (lf 130307497681061) (lf 130307497681061)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 12214919222) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 136350985551916) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 1130494776270176282) (lf 14027448523) (lf 14027448523)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 1117012563684425818) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653868811560468630) (lf 109963645616186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 1130512370872401982) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018081) (lf 999913478834339920) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 119853881704472) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 1026930673317609544) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393756454942) (lf 7969786148149640167432) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178821)) (node (node (lf 11611185315) (lf 125354795368476) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 8412724223781565628506) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608643271) (lf 1044953870201716748) (lf 128108608643271) (lf 128108608643271)) (lf 3359091))) (node (node (node (lf 1122313) (lf 1008908580441292858) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 7379535399074901999670) (lf 11879702695) (lf 11879702695)) (node (lf 5436448841) (lf 1130507971080994852) (lf 5436448841) (lf 5436448841)) (node (lf 991349) (lf 8191327237512327004198) (lf 991349) (lf 991349))) (node (node (lf 1712273) (lf 1008892084880637976) (lf 1712273) (lf 1712273)) (node (lf 1126004372998078618) (lf 8265096210403906191418) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136354476007624) (lf 1130525566220091472) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178765) (lf 8191291225207982391364) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 8486276978811053899804) (lf 10537361549) (lf 10537361549)) (node (lf 125908377247941) (lf 8265123241897275113548) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321437) (lf 7674728314962298044424) (lf 15101321437) (lf 15101321437)) (lf 3375437)) (node (node (lf 1035923583015338118) (lf 1116978477548781596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 1035953265735155812) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076870068535266394278) (lf 7674728322658879438870) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 125353386082328) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 837764095804915756) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132458639373) (lf 1130512367248523272) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355929156955920744490) (lf 1071950180808736804) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 14228185172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1532083) (lf 8265060179407863906358) (lf 1532083) (lf 1532083)) (node (lf 5704933443) (lf 1130511270018580522) (lf 5704933443) (lf 5704933443)) (node (lf 141303956185305) (lf 7969876242132420296752) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1745053) (lf 981886979388424216) (lf 1745053) (lf 1745053)) (node (lf 17248542905) (lf 1026922976736215098) (lf 17248542905) (lf 17248542905)) (node (lf 9224371956382669815962) (lf 7674521149379438624776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 1071975472529342544) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 8486340029205837201436) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 8265123246295321624660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789603) (lf 6493947545257412608012) (lf 15369789603) (lf 15369789603)) (lf 3375457))) (node (node (node (lf 1597603) (lf 918828887084204043) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 116559775957036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 138004682342412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040902862) (lf 1071975469576552484) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302673) (lf 15435874311) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 981884781439172662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14295916741) (lf 138004682637360) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 972885284000301124) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 981901273039798296) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 119860189937736) (lf 15235326147) (lf 15235326147)) (node (lf 15101305045) (lf 7969741112153366380552) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 12013838499) (lf 8486421093999130017820) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 14630600794) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108474179749) (lf 1044931879968833548) (lf 128108474179749) (lf 128108474179749)) (lf 3359083))) (node (node (node (lf 1351813) (lf 1008906381418037302) (lf 1351813) (lf 1351813)) (node (lf 1062946280693907620) (lf 981879283881033772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 138001058578458) (lf 13893198023) (lf 13893198023)) (node (lf 13651122103079349665842) (lf 972878685722574886) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 2039993) (lf 900822187169611834) (lf 2039993) (lf 2039993)) (node (lf 66526426767385) (lf 138004280098878) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 127557845844056) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 125351439925272) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681115941660810297348) (lf 8043735291414593568844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123160269373598) (lf 891813890416492552) (lf 123160269373598) (lf 123160269373598)) (lf 3342661)) (node (node (lf 15369347237) (lf 8265123215508996046876) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013001) (lf 8486529214475047567450) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407277777063) (lf 828753600967917590) (lf 131407277777063) (lf 131407277777063)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 1116994971498381370) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819226795) (lf 8043618185729653817398) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 138004682539044) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991351) (lf 828759099868315690) (lf 991351) (lf 991351))) (node (node (lf 5570224147) (lf 837764092583575576) (lf 5570224147) (lf 5570224147)) (node (lf 4094124061) (lf 9150539925943575281722) (lf 4094124061) (lf 4094124061)) (node (lf 52233044189211) (lf 127558247948382) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326221) (lf 1044953873959813188) (lf 3326221) (lf 3326221))) (node (node (lf 1810589) (lf 7379517370382741323804) (lf 1810589) (lf 1810589)) (node (lf 7822338331541218279556) (lf 8412724216084984234060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890961617) (lf 1071964472581062664) (lf 123709890961617) (lf 123709890961617)) (lf 3342673)) (node (node (lf 3288653861) (lf 7822239236948668891180) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 137997837049864) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 6493992588950267789338) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 819740903416971292) (lf 1204357) (lf 1204357)) (node (lf 837765199746654346) (lf 8043681230626878980140) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130306155323595) (lf 1130525561388253192) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 7969786163542802956324) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552868493) (lf 1008922873824018516) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 8265096208204882935862) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186392) (lf 8191327243009885143088) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 30238247673875) (lf 918844280247222296) (lf 30238247673875) (lf 30238247673875)) (node (lf 1515697) (lf 7822338331533634011208) (lf 1515697) (lf 1515697)) (node (lf 6241869901) (lf 828752500516749320) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 130857454780510) (lf 3522845) (lf 3522845))) (node (node (lf 1843359) (lf 7822320292945868685340) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 8412724220483030745172) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 7010501415318493364236) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 94565113888779) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 8486457131592242069548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 1130500273559961622) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 1071950180942954534) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 1106026) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 1008906379203444790) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 114361558278224) (lf 14832804037) (lf 14832804037)) (node (lf 2105565) (lf 936857586492899398) (lf 2105565) (lf 2105565))) (node (node (lf 50031738740763) (lf 116555346771992) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 13422641224) (lf 14161633475) (lf 14161633475)) (node (lf 14832738461) (lf 7231889363602151653384) (lf 14832738461) (lf 14832738461)) (lf 3178813)) (node (node (lf 15235080355) (lf 8043735265026314502172) (lf 15235080355) (lf 15235080355)) (node (lf 119311039013063) (lf 15033253984) (lf 119311039013063) (lf 119311039013063)) (node (lf 1044961022799544484) (lf 936849886958714892) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506539))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1008900881645305900) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1130517866014703642) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7231979452087373643814) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 136348770959466) (lf 9731940489) (lf 9731940489)) (node (lf 34638710399003) (lf 8043699252721969889338) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622493385) (lf 138004682801220) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 15973810360) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 6862963500321660567580) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289283) (lf 954875278302806092) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 999900281473581064) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 9150621008329054142554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407143526599) (lf 891813891356016662) (lf 131407143526599) (lf 131407143526599)) (lf 3449251))) (node (node (node (lf 109960827576454) (lf 981894679258415176) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040583343) (lf 9150422830154240180278) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 138001058676774) (lf 123709085556937) (lf 123709085556937)) (node (lf 974903) (lf 127555698245674) (lf 974903) (lf 974903))) (node (node (lf 1269907) (lf 1008900880973791256) (lf 1269907) (lf 1269907)) (node (lf 4228341815) (lf 126456320278586) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287955625000986) (lf 6051162634893771505672) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260687) (lf 7969930297422576746566) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 8043600157037493141532) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 8486529206778466173004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101272273) (lf 1044943974328483848) (lf 15101272273) (lf 15101272273)) (lf 3473749)) (node (node (lf 162730942447652) (lf 8412535047308448284716) (lf 162730942447652) (lf 162730942447652)) (node (lf 981897982156300426) (lf 16846274677) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835899593) (lf 909828290133966874) (lf 136904835899593) (lf 136904835899593)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 7822338316140471222316) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 1130494775330652172) (lf 121510062301381) (lf 121510062301381)) (node (lf 892973) (lf 127555698196516) (lf 892973) (lf 892973))) (node (node (lf 7526974222789667537028) (lf 116557561544788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416606373) (lf 9150539923744552026166) (lf 12416606373) (lf 12416606373)) (node (lf 1744981) (lf 101166881873968) (lf 1744981) (lf 1744981)) (node (lf 1153058409375531192) (lf 936853188446388286) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 100615985488019) (lf 1026930672914726936) (lf 100615985488019) (lf 100615985488019)) (node (lf 140750240546992) (lf 918844282260521032) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510321693) (lf 7969732104954111623176) (lf 6510321693) (lf 6510321693)) (lf 3522857)) (node (node (lf 123155906789520) (lf 8412616103305648078876) (lf 123155906789520) (lf 123155906789520)) (node (lf 48933703852103) (lf 1026937270387376212) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382180388) (lf 7453232280287582666764) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424613))) (node (node (node (lf 4630814725) (lf 900819985864507403) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1130517865746268182) (lf 6376005711) (lf 6376005711)) (node (lf 202317387923504) (lf 7453277330577507614758) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1695879) (lf 1008926172627337306) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 9150620988537844842550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 138003608961118) (lf 66526963769429) (lf 66526963769429)) (node (lf 25636552798) (lf 130855172767814) (lf 25636552798) (lf 25636552798))) (node (node (lf 85232590957989897410068490) (lf 15435874328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021443) (lf 981894677043822664) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338127) (lf 828759097586614280) (lf 6510338127) (lf 6510338127)) (lf 3277119)) (node (node (lf 1351717) (lf 954848890023739420) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 136354743648356) (lf 119310502125705) (lf 119310502125705)) (node (lf 56631493189671) (lf 130854232883212) (lf 56631493189671) (lf 56631493189671)) (lf 3441009))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 44535523156041) (lf 1130494776941264932) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 7674737338654227218470) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 900805692213133336) (lf 1187977) (lf 1187977)) (node (lf 11584834534455804051482) (lf 918836585679126586) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1117015867454554312) (lf 138004682817606) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 8191246189211708604484) (lf 3211529) (lf 3211529))) (node (node (lf 1279072875734867994) (lf 94568469331996) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 125907840344261) (lf 125358016593996) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 7305766411889671651336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195211)) (node (node (lf 88859811120685952352403462) (lf 9150593952646429409308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443753096) (lf 9150612004428334268512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 135805726941351) (lf 127555698081814) (lf 135805726941351) (lf 135805726941351)) (lf 3219847))) (node (node (node (lf 352267) (lf 981896878281670732) (lf 352267) (lf 352267)) (node (lf 401453) (lf 8043681236124437119030) (lf 401453) (lf 401453)) (node (lf 1008921229322191048) (lf 1130514568285077542) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781943) (lf 1071975469979205674) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 900819985864507416) (lf 14161207443) (lf 14161207443)) (node (lf 12819325111) (lf 8412697184591615311930) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 7231754255613330292744) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 8191327255104513048646) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 9150404801462079504412) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 9150621000632472748108) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859683) (lf 1071971069650927624) (lf 1859683) (lf 1859683)) (lf 3277145)) (node (node (lf 58827831877675) (lf 7379535393577343860780) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1130493675550572552) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425608) (lf 828753601907441700) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 94560952975367))))) (node (node (node (node (node (lf 548869) (lf 1105944) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 8264979109117012951084) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132727140421) (lf 138001058430984) (lf 51132727140421) (lf 51132727140421)) (node (lf 1630362445917470794) (lf 6494019616045590200356) (lf 1630362445917470794) (lf 1630362445917470794))) (node (node (lf 1663115) (lf 1117004865827602439) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 1130500274902138922) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583256) (lf 7231979457584931782704) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1745043) (lf 1116992771199516696) (lf 1745043) (lf 1745043)) (node (lf 860289795624386718) (lf 8486511182484352008250) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029675162) (lf 828744803935240200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 1071978770661621834) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 8043618171436002656284) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 126458065109076) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181459491) (lf 828744804203675660) (lf 7181459491) (lf 7181459491)) (lf 3490139))) (node (node (node (lf 1597579) (lf 837764098019508268) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 8486421102795223040044) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 1130514566540247052) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7969885242734605287460) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 14630871130) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 12214681654) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879364) (lf 1130517867491098672) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 892989) (lf 891820490707484740) (lf 892989) (lf 892989))) (node (node (lf 48929945346057) (lf 112157300195352) (lf 48929945346057) (lf 48929945346057)) (node (lf 13356277955) (lf 8412670170690432434248) (lf 13356277955) (lf 13356277955)) (node (lf 14832853205) (lf 7231871349203642138632) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 6644129827) (lf 8043699236229295472668) (lf 6644129827) (lf 6644129827)) (node (lf 48933166948361) (lf 123159932829786) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 828759097855049740) (lf 125909316706469) (lf 125909316706469)) (lf 3408231))) (node (node (node (lf 1155205) (lf 12214255627) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 8265123224305089069100) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 765696606900404250) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1026943867054456839) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 8043681238323460374586) (lf 1515703) (lf 1515703)) (node (lf 66526963769417) (lf 1130514569895690302) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105593) (lf 127557308973136) (lf 2105593) (lf 2105593))) (node (node (lf 120407194820755) (lf 1035951066443415576) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042021381) (lf 9150611991234194735176) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025195727) (lf 1044931879700398088) (lf 123710025195727) (lf 123710025195727)) (lf 3195205)) (node (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906181) (lf 8486511200076538052698) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608643239) (lf 828747003898052630) (lf 128108608643239) (lf 128108608643239)) (lf 3391859))) (node (node (node (lf 1677795333) (lf 1026922976333217799) (lf 1677795333) (lf 1677795333)) (node (lf 12819243183) (lf 7527109351664846848054) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 1130514568150859812) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 1044953871946547238) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 1026906483658555416) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998013082) (lf 8412670162993851039802) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1117015867454554312) (lf 138004682899536) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 1044949475913236548) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 774704904928591900) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311429) (lf 8412697194487219961932) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490649) (lf 7969876220142187741192) (lf 141302345490649) (lf 141302345490649)) (lf 3457357)) (node (node (lf 1035927981061849222) (lf 6863008545114027376684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 9150621013826612281444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8781695141208057757862) (lf 7674737329858134196246) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082649251) (lf 9150422824656682041388) (lf 102816082649251) (lf 102816082649251)) (node (lf 100344827939109294114947084) (lf 1130514566271811592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 828759099465662500) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 14227767307) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466531) (lf 8412634131997808754742) (lf 1466531) (lf 1466531)) (node (lf 5704933395) (lf 1130512369530224682) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185273) (lf 7674737344151785357360) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1745029) (lf 1026922976333217816) (lf 1745029) (lf 1745029)) (node (lf 1564849) (lf 1035930175990972474) (lf 1564849) (lf 1564849)) (node (lf 1810525) (lf 828747002958528520) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 1071978771064275024) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 837755299711893532) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 8412697198885266473044) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15504007363) (lf 828747003226963980) (lf 15504007363) (lf 15504007363)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421184014633310388236) (lf 8043735273822407524396) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 1130488178931875862) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040902830) (lf 130857454305316) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 9150566945342316298294) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237829) (lf 138001461477438) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056429) (lf 999906881764573252) (lf 2056429) (lf 2056429))) (node (node (lf 50029859676187) (lf 1008922871206674456) (lf 50029859676187) (lf 50029859676187)) (node (lf 13624729795) (lf 123158724870216) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 1044926382142177288) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 15235063971) (lf 918820093004709916) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125765) (lf 136354072559706) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497435301) (lf 1071953477733056524) (lf 130307497435301) (lf 130307497435301)) (lf 3391851))) (node (node (node (lf 1613957) (lf 1026920779927552054) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907596) (lf 9150566939844758159404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 999900283486847014) (lf 2056439) (lf 2056439))) (node (node (lf 3288473609) (lf 1117015862219309152) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 9150485882748046737466) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 138004682752062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 130856380727384) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 1117018059967332376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 112713432342723) (lf 8265096220299510841420) (lf 112713432342723) (lf 112713432342723)) (node (lf 1008928926708908190) (lf 909828288926007304) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439)) (node (node (lf 125905692565637) (lf 8412697168098940895260) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 1026940568922259546) (lf 128107132035209) (lf 128107132035209)) (node (lf 135805324288199) (lf 7231871356900223533078) (lf 135805324288199) (lf 135805324288199)) (lf 3375481))) (node (node (node (lf 79174032212100) (lf 918844280247222279) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 8264979114614571089974) (lf 16040452267) (lf 16040452267)) (node (lf 114912858317001) (lf 1130496976098770982) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 7969786166841337839658) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 918828887084204056) (lf 3422773267) (lf 3422773267)) (node (lf 4094009373) (lf 119859250413626) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 130856782831710) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 7674755370644922777670) (lf 3162383) (lf 3162383))) (node (node (lf 14832345229) (lf 7527091322972686172188) (lf 14832345229) (lf 14832345229)) (node (lf 8412634141899923931268) (lf 8486511192379956658252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101305049) (lf 7674737322161552801800) (lf 15101305049) (lf 15101305049)) (lf 3375445)) (node (node (lf 2617548809) (lf 100067101294636) (lf 2617548809) (lf 2617548809)) (node (lf 120410416439491) (lf 137999045009434) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835916005) (lf 828753601236353050) (lf 136904835916005) (lf 136904835916005)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 837755301926486044) (lf 1335429) (lf 1335429)) (node (lf 837764100167843978) (lf 8265042159511796252716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082829) (lf 138004279656456) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742765) (lf 1044931881579446308) (lf 7315742765) (lf 7315742765))) (node (node (lf 112711552835717) (lf 1008922871206674443) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 8412670160794827784246) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 138004279935018) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315186360) (lf 1044953872617635888) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 30238650343447) (lf 13422362648) (lf 30238650343447) (lf 30238650343447)) (node (lf 17248493745) (lf 112163608428616) (lf 17248493745) (lf 17248493745)) (node (lf 6241869853) (lf 7231862342004387381256) (lf 6241869853) (lf 6241869853)) (lf 3211559)) (node (node (lf 1286289) (lf 109961632350236) (lf 1286289) (lf 1286289)) (node (lf 44535120453701) (lf 8486511196778003169364) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604257418382426180) (lf 7969732107153134878732) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 954857686116761644) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1130507970141470742) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 828759099599880230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 1138794) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 118759604789336) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941725) (lf 972886383511928902) (lf 1941725) (lf 1941725))) (node (node (lf 85231410240267290920763402) (lf 14630469656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 136352864600136) (lf 15235375299) (lf 15235375299)) (node (lf 8265136760400524181660) (lf 7305676339897124077576) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244349)) (node (node (lf 12013887651) (lf 8265096193911231774748) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035271) (lf 136354475212896) (lf 128107132035271) (lf 128107132035271)) (node (lf 1062975421309026468) (lf 972878683977744396) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3285391))) (node (node (node (lf 188423) (lf 900822189384204346) (lf 188423) (lf 188423)) (node (lf 3288719403) (lf 9150593961442522431532) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1130525562596212762) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 7305793449980110340134) (lf 2056419) (lf 2056419))) (node (node (lf 1187981) (lf 774704900767711256) (lf 1187981) (lf 1187981)) (node (lf 34638576115755) (lf 8265060181606887161914) (lf 34638576115755) (lf 34638576115755)) (node (lf 136904298930389) (lf 1130514570432561222) (lf 136904298930389) (lf 136904298930389)) (node (lf 3514795) (lf 7969930293024530235454) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 7379472334386467536924) (lf 1286173) (lf 1286173)) (node (lf 125907840311491) (lf 9150539935839179931724) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690051161) (lf 127555697967112) (lf 53332690051161) (lf 53332690051161)) (lf 3342663)) (node (node (lf 3691307043) (lf 8412724189696705167388) (lf 3691307043) (lf 3691307043)) (node (lf 8560226109437932765320) (lf 1117012562409242714) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407143526567) (lf 936849887629803542) (lf 131407143526567) (lf 131407143526567)) (lf 3473785))) (node (node (node (lf 1138699) (lf 109960491778120) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 7527172402059630149686) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 1130507971215212582) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 130854233129002) (lf 7986798647) (lf 7986798647))) (node (node (lf 1466515) (lf 1026915279751708696) (lf 1466515) (lf 1466515)) (node (lf 4228309039) (lf 12483117114) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955624935450) (lf 6124949611188743929864) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293455) (lf 8191291226307494019142) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 8264961085922410414108) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1026932872340865100) (lf 1630279) (lf 1630279)) (node (lf 17248821465) (lf 7969930263337716285448) (lf 17248821465) (lf 17248821465)) (lf 3490133)) (node (node (lf 162730271342600) (lf 8486322023603420708908) (lf 162730271342600) (lf 162730271342600)) (node (lf 981896882577490058) (lf 1130480481410842632) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1117020816129425608) (lf 936849887898239002) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 981870490002604060) (lf 1335431) (lf 1335431)) (node (lf 33538393350187) (lf 112161729380396) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323589) (lf 1130496974353940492) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 130854233079844) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 1117009265149542484) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515699) (lf 119858981978166) (lf 1515699) (lf 1515699)) (node (lf 51132995625029) (lf 1130507971886301232) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056411) (lf 972881985465417790) (lf 2056411) (lf 2056411))) (node (node (lf 819742003734659206) (lf 109958276907032) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1044925282630533128) (lf 6241820749) (lf 6241820749)) (lf 3195179)) (node (node (lf 1335331) (lf 900805694495195164) (lf 1335331) (lf 1335331)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132963) (lf 1071947980174835724) (lf 130307766132963) (lf 130307766132963)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 900819990360948790) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 125355869110316) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1130525562327777302) (lf 5302214727) (lf 5302214727)) (node (lf 202317387923504) (lf 7969786164642314584102) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 1433759) (lf 1026940568519524359) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925142) (lf 1116992771199942710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 16846225592) (lf 53332287332377) (lf 53332287332377)) (node (lf 25636552766) (lf 936859785516154954) (lf 25636552766) (lf 25636552766))) (node (node (lf 102815008792731) (lf 868376) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412161093) (lf 9150566955237920948296) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 7231916385199915925512) (lf 6510338079) (lf 6510338079)) (lf 3309887)) (node (node (lf 6778298403) (lf 9150539909450900865052) (lf 6778298403) (lf 6778298403)) (node (lf 128106595147913) (lf 15435907174) (lf 128106595147913) (lf 128106595147913)) (node (lf 1612353544697692230) (lf 7969876222341210996748) (lf 1612353544697692230) (lf 1612353544697692230)) (lf 3457393))) (node (node (node (lf 1237127) (lf 12483387450) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1035922479409578028) (lf 4228243499) (lf 4228243499)) (node (lf 5436465229) (lf 1130496975964553252) (lf 5436465229) (lf 5436465229)) (node (lf 1859763) (lf 7969885243834116915238) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 918820090991050776) (lf 11879456905) (lf 11879456905)) (node (lf 11584825526706189451290) (lf 9150503897146556252218) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123159866671304) (lf 1130517869235929162) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227913) (lf 1044943978355015748) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020038606860) (lf 8043555121041219354652) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 112713432342661) (lf 126457528238156) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 7674701293364533772296) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244363)) (node (node (lf 127005875298467) (lf 8486529180390187106332) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1035951066711900256) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 130854232965142) (lf 131407143297191) (lf 131407143297191)) (lf 3375485))) (node (node (node (lf 614411) (lf 1008918475777507404) (lf 614411) (lf 614411)) (node (lf 401425) (lf 8265042165009354391606) (lf 401425) (lf 401425)) (node (lf 8265082710607389065360) (lf 1130517866820010022) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136356019617974) (lf 891813893100847152) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013756563) (lf 918834384642424856) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 8486484160886587736122) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 7305541231908302716936) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 1044953874094030918) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 7379535384781250838556) (lf 1302683) (lf 1302683)) (node (lf 12027736546106405347334) (lf 1117004865827848268) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6913040483) (lf 8191327221019652587528) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 58827831894059) (lf 7527109346167288709164) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132727140427) (lf 1130494775062216712) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080093896) (lf 7231871364596804927524) (lf 136355080093896) (lf 136355080093896)) (lf 100064618266648))))) (node (node (node (node (node (lf 286739) (lf 123154362794008) (lf 286739) (lf 286739)) (node (lf 96218878664867) (lf 8412553061706957799468) (lf 96218878664867) (lf 96218878664867)) (node (lf 59928820162629) (lf 1130507969201946632) (lf 59928820162629) (lf 59928820162629)) (node (lf 1630362445917470762) (lf 7969759141945038684196) (lf 1630362445917470762) (lf 1630362445917470762))) (node (node (lf 1155085) (lf 1117004867103031372) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 138001058709546) (lf 1728595) (lf 1728595)) (node (lf 206716307144792) (lf 7305793455477668479024) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1286277) (lf 900822184887795736) (lf 1286277) (lf 1286277)) (node (lf 12819308721) (lf 1008908578226700346) (lf 12819308721) (lf 12819308721)) (node (lf 9224371956933029609626) (lf 7231799291609604079624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162395) (lf 8191327260602071187536) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 8264979100320919928860) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 14227947604) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504023779) (lf 6051225687487578062860) (lf 15504023779) (lf 15504023779)) (lf 3277151))) (node (node (node (lf 1335443) (lf 900814492802809900) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 918828889097732140) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 1130517865075179532) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 7969930278730879074340) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 15033491552) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711230532) (lf 1130525564072607792) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 761917) (lf 909834889216999492) (lf 761917) (lf 761917))) (node (node (lf 1261056275853262856) (lf 1117004865827602456) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13624713411) (lf 954873079279550536) (lf 13624713411) (lf 13624713411)) (node (lf 14832853197) (lf 7305658325498614562824) (lf 14832853197) (lf 14832853197)) (lf 3522861)) (node (node (lf 11208532131) (lf 8265060165114212745244) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 125358956118106) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307766132933) (lf 7010555458514021908492) (lf 130307766132933) (lf 130307766132933)) (lf 3424615))) (node (node (node (lf 11074117765) (lf 12214951990) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1130496975293464602) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 8265042167208377647162) (lf 16711622839) (lf 16711622839)) (node (lf 53332287234073) (lf 1130517868430622782) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105569) (lf 130855843856464) (lf 2105569) (lf 2105569))) (node (node (lf 120409073901723) (lf 123152416636952) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926090784102505085681668) (lf 1117002666804592712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160269373646) (lf 1071953477464621064) (lf 123160269373646) (lf 123160269373646)) (lf 3227973)) (node (node (lf 15369281699) (lf 10469851164) (lf 15369281699) (lf 15369281699)) (node (lf 128106595131529) (lf 1008926170412744794) (lf 128106595131529) (lf 128106595131529)) (node (lf 135805726957799) (lf 7010456384819777716246) (lf 135805726957799) (lf 135805726957799)) (lf 3424627))) (node (node (node (lf 1677860873) (lf 102263910383674) (lf 1677860873) (lf 1677860873)) (node (lf 16040468655) (lf 7822257256844736544822) (lf 16040468655) (lf 16040468655)) (node (lf 6510223433) (lf 1130517866685792292) (lf 6510223433) (lf 6510223433)) (node (lf 958549) (lf 1071975469710770214) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 1116978477548142616) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 8486457139288823463994) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794139) (lf 138004280311896) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1071971073677459524) (lf 3244301) (lf 3244301))) (node (node (lf 14832345243) (lf 9150359765465805717532) (lf 14832345243) (lf 14832345243)) (node (lf 125908377182341) (lf 8486484170782192386124) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101321433) (lf 8191237149027105013768) (lf 15101321433) (lf 15101321433)) (lf 3178833)) (node (node (lf 1035927981531652230) (lf 7379517379178834346028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813212455107) (lf 1117018059967381604) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076843046387410583718) (lf 8191327228716233981974) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 7822320301741961707564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 1130517864806744072) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893035) (lf 7010555471708161441828) (lf 893035) (lf 893035))) (node (node (lf 81000834017446539126980612) (lf 14228217940) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466515) (lf 9150503894947532996662) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 1130514568553513002) (lf 14698586323) (lf 14698586323)) (node (lf 141303956054201) (lf 7969885249331675054128) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 116558702723204) (lf 102261695397912) (lf 116558702723204) (lf 116558702723204)) (node (lf 17248542897) (lf 9150620990736868098106) (lf 17248542897) (lf 17248542897)) (node (lf 6510321755) (lf 6272631650169745866760) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 1044957173836922968) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 9150422815860589019164) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 981901274113589332) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15504007331) (lf 6493992581253686394892) (lf 15504007331) (lf 15504007331)) (lf 3440993))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 8265096202707324796972) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1130494776001740822) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407076245678) (lf 6494019617145101828134) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 8412724203990356328502) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836821) (lf 138001998348358) (lf 14832836821) (lf 14832836821)) (node (lf 2056413) (lf 127556503666756) (lf 2056413) (lf 2056413))) (node (node (lf 50029725442067) (lf 1026937269984591896) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161600707) (lf 125357748158536) (lf 14161600707) (lf 14161600707)) (node (lf 15101304989) (lf 1071947979906400264) (lf 15101304989) (lf 15101304989)) (lf 3473723)) (node (node (lf 11476983971) (lf 9150503880653881835548) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 125359358771296) (lf 128106595147973) (lf 128106595147973)) (node (lf 1062977070778040516) (lf 882806691430170636) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 1035927979182309430) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 8412724198492798189612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 1130512368456482842) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 127555698212902) (lf 2023651) (lf 2023651))) (node (node (lf 5435957257) (lf 125351439925259) (lf 5435957257) (lf 5435957257)) (node (lf 34638710399027) (lf 7822338323837052616762) (lf 34638710399027) (lf 34638710399027)) (node (lf 12691900407449987383320) (lf 1130512371275055172) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3252619) (lf 127558248497246) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 136347495776280) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111478853827) (lf 8412670172889455689804) (lf 117111478853827) (lf 117111478853827)) (node (lf 123160269275294) (lf 936849886690279432) (lf 123160269275294) (lf 123160269275294)) (lf 3211591)) (node (node (lf 15369281669) (lf 8486484144393913319452) (lf 15369281669) (lf 15369281669)) (node (lf 128107668906121) (lf 9150612001129799385178) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805324288167) (lf 7231916392896497319958) (lf 135805324288167) (lf 135805324288167)) (lf 3408249))) (node (node (node (lf 900799099506311300) (lf 918844284475113544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 8412553067204515938358) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 1130500274633703462) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 1044931881982099498) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 954857684640038936) (lf 5570256915) (lf 5570256915)) (node (lf 1423171021246398492) (lf 123157785346106) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 52232909840411) (lf 138004683014238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 8191264204709729747014) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 7822239228152575868956) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 1008918473831350348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 7969885227341442498568) (lf 15101305041) (lf 15101305041)) (lf 3391829)) (node (node (lf 3288653833) (lf 8043600165833586163756) (lf 3288653833) (lf 3288653833)) (node (lf 8043708269824413548682) (lf 138001997799494) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 828755800259641370) (lf 128108608659657) (lf 128108608659657)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 900805696709787676) (lf 1597573) (lf 1597573)) (node (lf 837765199679471754) (lf 900814490588217388) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886871749) (lf 138004682309640) (lf 130305886871749) (lf 130305886871749)) (node (lf 893029) (lf 891813892295540772) (lf 893029) (lf 893029))) (node (node (lf 112711552966797) (lf 1008922874092453972) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824099) (lf 8486457137089800208438) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 130853293170730) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315055288) (lf 1071975470381858864) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256524826167014998022) (lf 981894675969933336) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 2105529) (lf 8043699260418551283784) (lf 2105529) (lf 2105529)) (node (lf 6510321749) (lf 7305649318299359805448) (lf 6510321749) (lf 6510321749)) (lf 3424553)) (node (node (lf 1843357) (lf 8043681221830785957916) (lf 1843357) (lf 1843357)) (node (lf 48933166964805) (lf 1008922871877861460) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382426148) (lf 1044925282898968588) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 837769595577647158) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1130512368188047382) (lf 5436465227) (lf 5436465227)) (node (lf 24696946768) (lf 7231916401692590342182) (lf 24696946768) (lf 24696946768))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 138003206307928) (lf 1777753) (lf 1777753)) (node (lf 140754267504860) (lf 999907981276201030) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 85232590831888008332066826) (lf 15033171992) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8338874188302428700867) (lf 8265123239698251857992) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 7674611221371986198536) (lf 1826911) (lf 1826911)) (lf 3277117)) (node (node (lf 15235113123) (lf 8412670146501176623132) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 126459138850916) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062977070777794724) (lf 999900281742016524) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3375473))) (node (node (node (lf 319495) (lf 918836587893719098) (lf 319495) (lf 319495)) (node (lf 3288719399) (lf 8486529189186280128556) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 138004279803930) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 7674728331454972461094) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 819740897712504856) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 8412634134196832010298) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026697) (lf 1130517868967493702) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 7674737355146901635140) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 7527046286976412385308) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377182403) (lf 119860458373196) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051153) (lf 130854232850440) (lf 53332690051153) (lf 53332690051153)) (lf 3408201)) (node (node (lf 3691372583) (lf 8486511165991677591580) (lf 3691372583) (lf 3691372583)) (node (lf 8560262138234951729288) (lf 8486529217773582450784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 127008828350631) (lf 972878684648833046) (lf 127008828350631) (lf 127008828350631)) (lf 3506553))) (node (node (node (lf 106507) (lf 13691314252) (lf 106507) (lf 106507)) (node (lf 401455) (lf 7822320307239519846454) (lf 401455) (lf 401455)) (node (lf 123709085556881) (lf 1130511269750145062) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 1071961176327831594) (lf 16712130791) (lf 16712130791))) (node (node (lf 1728659) (lf 94565113888792) (lf 1728659) (lf 1728659)) (node (lf 4228309023) (lf 136351925076026) (lf 4228309023) (lf 4228309023)) (node (lf 12765561280206010400794) (lf 6272523563778688778248) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 1044949476047454278) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 8412535038512355262492) (lf 4228112407) (lf 4228112407)) (node (lf 12027628456416746422278) (lf 9150611993433217990732) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 17248821457) (lf 8191291192222633558024) (lf 17248821457) (lf 17248821457)) (lf 3539285)) (node (node (lf 162730942431240) (lf 819749697295401004) (lf 162730942431240) (lf 162730942431240)) (node (lf 981897982089117834) (lf 1130485978969063432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136355080093924) (lf 127555698114586) (lf 136355080093924) (lf 136355080093924)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 85771235967004) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 8043699245025388494892) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1130500272888872972) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 7305793448880598712356) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980976582794) (lf 14630469639) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466533) (lf 123157516910646) (lf 1466533) (lf 1466533)) (node (lf 51133264076869) (lf 1130511270421233712) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056379) (lf 999903583229689918) (lf 2056379) (lf 2056379))) (node (node (lf 86871553228934) (lf 954875276826345496) (lf 86871553228934) (lf 86871553228934)) (node (lf 4765294659) (lf 116561655005256) (lf 4765294659) (lf 4765294659)) (node (lf 6241820701) (lf 1071946880394756104) (lf 6241820701) (lf 6241820701)) (lf 3260715)) (node (node (lf 2885984291) (lf 9150485866255372320796) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 1035944469642133588) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474425541) (lf 7453250294686092181516) (lf 128108474425541) (lf 128108474425541)) (lf 3506533))) (node (node (node (lf 1122437) (lf 918834388870463542) (lf 1122437) (lf 1122437)) (node (lf 130303739125901) (lf 126455380754476) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 138004682424342) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 1044931881713664038) (lf 958563) (lf 958563))) (node (node (lf 1695903) (lf 1026940568519524363) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 7527172404258653405242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 15973417077) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640521278) (lf 127556906319946) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 102814874558611) (lf 16643981336) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 1008916274808094792) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376087631) (lf 7305703361494888349704) (lf 6376087631) (lf 6376087631)) (lf 3350935)) (node (node (lf 6778363941) (lf 119857237147676) (lf 6778363941) (lf 6778363941)) (node (lf 119311039013061) (lf 136354877866086) (lf 119311039013061) (lf 119311039013061)) (node (lf 1612353544697692198) (lf 7969885229540465754124) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3482023))) (node (node (node (lf 1368199) (lf 981886982408585274) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 9150620983040286703660) (lf 4228243495) (lf 4228243495)) (node (lf 6510223439) (lf 1130500274499485732) (lf 6510223439) (lf 6510223439)) (node (lf 1728691) (lf 1071965574105972774) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 954848888546885656) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354476007636) (lf 1130525565817438282) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260681) (lf 7969903274725300846660) (lf 3260681) (lf 3260681))) (node (node (lf 1279072875734867980) (lf 8264916049926136627228) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 125908377215173) (lf 13691076684) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401323098192) (lf 7305793433487435923464) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3260747)) (node (node (lf 127005875364007) (lf 1026906484061798428) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 9150621011627589025888) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 8191210135125922136086) (lf 135805189808295) (lf 135805189808295)) (lf 3391869))) (node (node (node (lf 1155211) (lf 1008918476045942860) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 8412616117599299239990) (lf 11879702701) (lf 11879702701)) (node (lf 941365585509941392) (lf 1130525563401519142) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2039929) (lf 972878686393663536) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 954863182198259736) (lf 14161240211) (lf 14161240211)) (node (lf 12819325087) (lf 981886980462428218) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 7674476113383164837896) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 1071978770393186374) (lf 3326231) (lf 3326231))) (node (node (lf 1302679) (lf 7527109337371195686940) (lf 1302679) (lf 1302679)) (node (lf 12027736546106338197510) (lf 119860995244116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181475939) (lf 1044953869933281288) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 90067113590792198824411146) (lf 7822257251347178405932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1130496974085505032) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080077512) (lf 7305658340891777351716) (lf 136355080077512) (lf 136355080077512)) (lf 100064886702104))))))
set_option maxRecDepth 524288 in
private def p32195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4162835c69f010608d410a50698dba1b9a833c2d703fd3ef602f8fbca0cb2f2c1ef8b72a0c701ec0ff50438cc6410a82cc69f20b1417e3f7872d8fc21cb281fd03f17f2414e02d8fb7807e3eda81fd03f189207c4829504180b6410281fd03f1f8a1964326905f20c30b1415e505f9f8a1964326905f058a0aea82fcfc50566312a82ec76b20b71cfc3755053a0a6312a809c07f01ae09048095059835e09a410b505784c6078282ac68320971aa43e787e10fbd1c663df87189f8b3f1482582f31549414e1508c40a0a302ac05b8ff8a09f099c816504d817a02fc3188c3ea0971a7c57a46858cc6122426185110d091b5636a87749f7b098c7de5049890a1572631c1eb18c5410e33586829f8b410c1508659054641247eb8fc5060e310462481eb1faa310c62b82730b96079a824c6590546313404090488eff1f843bf5049a0920c2462650498d3a1a7c079816102a1410e8218cac8fa31f4c3e850478dea02927f4c30d1fd141167e68c4a8edf1f843b750439fae312a820c0dd1ff140fe1838c4aa07b05f47f64fcd830a3f3281dc28705e60b6a7e5c0d51f9540e6139902d889218c262ecfd518ba09cc81c8c7303d607bc6308c05008240b27a4cf4917f140e61398c5d0c5a172c65e503788aa18c281ac449018540ce12a825718d93fee02a8c931ff605e408c5021888210fc81042b18d3e062c1588304a06307c462d500d81a64032817c2730c613f5e0798fd6a05b016c03680af0c6140ae21a863098bb3f541398c5d017e18c262ecfd504e61a7c16283049833317460c8c1c9ef701047bd50298d3a323c7bc8c8ca04f07ac0f78bfa98bb08a410f8c5c8dbb1f2c36e50258d3a30347bc8c0aa047034c036502198f63de463c4ff380aa02947f981188e571fb4395501f817e0c1260cc21b1831407634f86590c9a060418482bf06091b963ed86e49e7b192c3548f3d0f85406e35f87eb8d523cf43f550199e3e1e5a80bccd72022338a80ac0d92027011c04c47158e2a1f6c38e501188a2400a807c6ed0fb21b8a806c07f007a02627e9c4431fa51b463aa80a50da21bda367c6cf20171bc405250098f961d42803c05700b231e27e9c07f0d3a3f4a802c32306fd400e34e8550a003009c10b4fff99463de46504fcd81023f327fecf7919b13fee07380e91fae311a7aec0411eb93f760b08fdc9ff300fc0364ff78886030a7fac7cb0df53fce37d87cb0de13fc60b8817518793fbe03c807b188d3f2e03f81691f951be63ec86f89fdb058c7ee4feb83de32aa7f4c6ad0d3e0934128808304d63f9e0d482169fcb1a747bc8419082a336c6698ce5063e0e547f08cef1fc711342a8474d8fb21d327f0c43900b205d405286f10d9e1d441bb4fdf8fb61bba7eec69f0d3a053e040814e9fb71964326805d00be0afc7e24fd983de320a7ebc1871f613f5634f818119820b147e28305015a09bc1328c83195607bc0f58c1718d601040364fd3882a0fca7e8c7ef1f9f1f843d64fcd8d3e1a7407c81529f97011404c4fc98d3a110421f8fc799b63de46704fc58d3e02dc05c83049f873ef46354fc1815a0c127dfc05f04de3ef60d381e080e3016c0384fbb80be09bc0d381e28f7b1fcc31c86d38da61ef27dcc66b0d7a3c843404fb58d5e195c7da4fb781b601b27dac35f09693ece22c84289f631a7c34e808102a53c8e3358f228f1f1314233878e9f5f0d647d6c531096906ce0d881b30cc13eae2f886928d0b128c3ba86850dab1b543eb4fa98a3615727d3c0910865056e098815a9f4b1f3436bc6d70fd63e8e33586be9f3f19e47cf4fa18cf21b147cfc2c90d2d3e760d5802c9f3706a402381d09f3319cc35f4f978182153a7cac55b1f271dbc3f0878c9f23149c35b47c78f8e192a387c70f0ee31f4c3b847038daa1c0a7c7c76d0efb1fb43be4f8d804e00a42c84f8b8caa3d027c4c26904213e1e35d86370fd61fb43db478f8d02156c242c7d10fa61e3a23dc47b015e12127c2c5af1f071ad425a4f81802600a41b54f7f85c60b9c04181a904d608427bec05b01ba01b27bdc05b079e01c27bcc08508960cb41fb4f778d861a6a173c69f05cd3dd605780bf03350e261cd8d72800701841c44001800a000c000843907360ddc08b8f738ea61bf63da86fc8b87170c2e686609ee30a2c1514f6f816a02ec0164f6d8d521e6c3e987e2835706ac0d686609ed7018422583889ed314b42174f678d8a1a6a34cc6770d313d9606d8f6380b601b27b0c0f1021d3d7e29684329ebb016c1e6806e9eb7136434d4f598c4e1ada7abc5691eab111c24146ab8bfe17e433b86970d5619827a9c05b1ea30f1c0374f4f84ce18ca7a6c5770ade1ada7a4cc0d09de304a2b1c18303361b1c2b186b68a9702141938f488a8f152c05f85469e97060c2b484470a993d26208844307dd3d1e0e781c700593d1633784c90d093d0e32b8f418a661ada79fc6a90efa3cf63f687dc9e7709b4109420f835e083a79cc61307be182279bc6630d06165c79ac7cf0f331f843cc4f338d521c943df87e49e63195c797c6271e5b14b435b4f2b8cbe19440c2818705793ca628983df09ed3c9e28784f29e4b11c423c80c29e471a0c35e8f218f9a3c7e3f687ea9e3b03fc0a64f1b8cc619bc3424f198922124c01641e9835e09a40f44f1783b207ca340c6630d013c56231846716e1) (ReplayFast.packedGroup 6 0x329a634c00b08a633641ce8323016a10dc067807900a605cc09a8c9304ba029437887cb0ea21b3e1bc819d8b7218b209ac69f20b231a2005c19d001609c41338253018202cc277817500f21a7465d8f7907e63f4c20883f7063a327c31585b9026a014c22086cf18ed327e06680c7183d31de029875106f20e6463b81ef193d40a66428fc383de31b265dc27104ce022a658c21d1e790676005827104ce094c06080b309de1a740458f7907ee0c740ce8c6598fa07bc652419da17204d663c81ef1941022e65181ef18f5002e81686310016022c277817500f2044434f8435089e33148538cdd060a42fc06782a501d23fcc12a8133861a328a045c4ef0c621a7c05a844f0116323a005d02d0015006634f8083042e007465d400ba19604cc12e819d09de05d400c807900a642fc66e80e9019e10ec05286ed0dde1bc43ec87db0f961d9c384871d0ea204d43188cdd0876033c05a80bb015e114c66a839d001632c40ff413389de1a740998c65010a113c00f83f6833b40b40ce4cbb8d5a1a7c0418213042e030c0d490c6833b017400c8c6504ba432c318807909de3374067817500a610ec05286f10f961d4437787db0e3a1c2437687d90ece017408880b5015e114c66a839d001607fc658813501ce047a005c053033a002c0d0837920fa31ea658c1550d5e1ab410c8cb10132027c02484289963337421d8c25011214e42354c6589de04cc86290bb205104ce34f8c8f0106022e82c9082803300648668cc9061232ea00cc131026601e4029801918ca1164658825304ce09cc1368fc31912413464e80c70062087c807808a9fc3007c0614c65803201e4357869d0d5a3194042844f07e60fdc18e83270866021c658825304e63f0c7f090b69963432c632c01909de33141848cb0803313bc34e869f05ae319400e8019003e02e405d821721410ac61588cbaa19b1a7c16b8c93010641641368c69842e31a463f50cb889e18c2853ccc504e6429a864c0d50185429e1588cb098cb13bc34f82d7214e42d4041905904da085c0d490c518c9431e06c8250a18b1a7c041826d042e00ac34e844f07ed31966328c7aa14f0b5c2778131026601e408880530d3a1104853845901c611248618c8f186e02141f980c70062030c1fc808d04a6403a853c4ef02221abc34e86ad214a021422783f307ee00ac18e83270866429c06a90b9018609b464850c3889243061368630a17713bc08886af0d3a1ab434f90a5010a113c1f983f700560c741938433010e429c85c8c3704da085a85cc0791fc3033c1ce8fe0a14f1a7c12982590186085c06b8c84a14b1a7c647808320b209b4841c21718f606a4632c1ed18c9044605e80bf022218c4853411182221a7c34e8aed217602f405f863103024302088d08d0222033c063909321063382849cc2b1fa63392841c183211a3fbe2778cee9f8733246638c2109de424a61bcc93183a32442778fd3191d0446088817d017e02f47e18c37189e42048534c379f8605f4088906d1fde05bc05f80bd00a642e40bf81810306429484180a50dde1f6c3848c372102326461f90c3199930de61b8c8d1986430e07482d7027542ee84690baa1830b5c66646f78dee029285ccfc3030642e285fcc3d09de30e2852d0a504ba330c8408ccca14b41b46448c8d2102429285ed0a5199942ee088909ba0da3262841c0bf017a1a743188fc919b2420c84d50b9a11a33bc2778fc78d3a3f1a85bc69d198633247bc84ef198942d681484ef19253f0e8468fd51f86423466650ab89621392851c3f907e53f0e088906d211a326484690a702fa04448368fef214605bc02990a5014a1bbc3ed871d05ae42ac0ff82191f8542ae84690a705ae05f4088906d1fde428c0b78053214a029437987b50e7602f405b819d20da429485581e09f873f0c859c0ab216302f414150af80a6029437987b50e761bc43e5875107320c7c1bc90ad8b72079c855c2a505f142a600a81e2a14f05f462c50a584ba3262851d08d0882060c67750a187ee323a84fc6dd0ed13f0e7e180bf017a18c4655509d85da3cf21f1c25d05ae0024005813b07c608127e1c0bf017a18c47ea8ccd022241b47ea907f02fa04448368fef02de014c83c818319de3f2405286f30f6a1cec17c81f11f85426e7bc8cdea133336c21e8ce0a12f1bb405250939fa6331283fd08504b23222654cca90b923282826c69d087e11046628f7919854076641825f19993ff67fe8cde98d306a40f68c689fcf07b47f34c61988607bc624411182fe413432c864d022241fc80e82f1058605f40f78c6118960c4c6244c6183da07bc15380bd21260b5c7f38313190e41ac630501da0fe40740f78cad0626327280ec0bd022240723e2c7e10f8a192a84ac1a105ae08640ff50938d3e29a2848c6311fa9423e16b82f8a11b02fc05e8630a117154c2a350898b7218d2843cc9920d631aa842c25d04aa3272841c0bf017a10f466c8cef2103177431a507f817e02f43188c82a0431a748104fc3854a02f405b8fc2a0fb16e40f1507b8f6a1cea7efcfc919dd1b2e00680a51fbe1b2a37ac6f503fe1c863c487209fcf1a7c62f8c8501063f9a83cd07918b141ae0d4906aa0f30b5c64c47478f961d1a83bc73f0ea941d603f869f046e084a839c2670c61403e80780a4a0e31bbc052506f990a0b5c64e506d8106)) (q (ReplayFast.packedGroup 6 0xb5c0d08aff027204ec0ff8afd0d7203bc076821905da18542dd8f3d02b23f2c61550058dda401480e90d4a1af336c2228ce4a1ab320c0b9807900a6029437787db0eb61c74384800b0d3a1a7c6778bf319ca420c2218ce105ae06841f18aff027204ec0ff90a387ca180430186b90a4203bc076909ca00b03040b986ed00f2014c227844908a6337463e8cd704be333e05286f10f961d440ce90048ddb333c37681110d3a428c2a850a58e9e42563ed875a999f333c21a8439086e41cc7e34ccf8dda044434e8ccf0aa13ff6041826101850fce04283f2999f1bb422a901d08aa02ec03c817300a6029437787db0e12002c088908305ae04ec07380e9023e30fa63cd0731915308e34e843b086e3ff2376c6ed20e60c4c660475581c2066a376c7550dda330c2298c8a8ddb10d43aa800b00f2014c0b986ed203a0294610c6ef0fb61c74384817300f23f1c84183e30dde1f6c3ad870902e610d405780b5001601e47e3908307ca0b5c1fc83fb07fe04e46698c2b02aa012404d46ed82e610d406080b500f21a7c227845319aa31e412f80a50dda1bbc3ec87db0dc61c2438e875b18420f9400283e3191a04d41098c230432023a610c25f015e02d403c83f907f60ffc6678c23026a0124646909501391d563aa907319161d54839901d073a10e403c805302e6029437887cb0ea20ddc18e8323217633823aac755199231d40ba8c8b018210e4005807900a6113c66283231842416e0ce82b098431d3c3a887db0f961d6c37883e5014a0ffc12d8c21026a32223aac43900f2014c0b98755203a029437887cb0ea21bbc3ed870902e60e7421c800b00f2014c1bb800902760b5c8414755889e05cc06080b5073a10e403c80530d3e4354052825d04be42946368323026a084c1bb8c1b04321d541ff905b1fc9435602986ef0de21f6c3e587090ea243441bb50d3817603c408f50d182e6002c03c8009064604ec16b90a4811740bc645400b80161a74088808b0aa1433e34e8f4b198d433631882731975431e15b8304a1831a747a5830d198d42ee34e90b9810a0fda7edcfdb018542de0f78c78a16b07bc63e408b8116002c851c4551915022e005808b019e033485a90a30d3a41cc7a58ce4a16b1a747a58ca4a153309c09a8c90a14f326409a8c2aa147022c067908b00153f8e83a8fc698cb1a7422690731e963192045c69d001604447f1808aa1430e8c2355081810a1a741fb8327003e0fcc35682631fc2030c06b8f5e8117002c088869d011610d42a84feb84e24202045c08b1fd5421e13186309fd71a7400581111fd61542654c62b03de32a27f5c45108aa336a101c0af01820a0a045c00b0116080c670845520e9080e00581110d3a4134101408b9fd6428404547ad8f5a1f843f786ba9fd7002c8518263040640dc670420380be3fac12e807902e6014c05286f10f961d4437787db0e3a1bb43ec876705ae002c088869d0d3e424c15890870b720fe41ef83ff2152219c1018551043202bc22a809d1855428e00590a1186e3382850cfeb04ba01e40b98053014a1bbc3ed871d0dda1f643b382d70016424c088869d210e0f7c102855103421154641509382221a742a8908b888e115467250878d3a0e74845846aa09b03042a84feb8016413464c808320b2320c7f590839932020c82c8c8303da421a826c455209a41d61388630a09b115461b90c120513f4e7e98cd5191a10dc8618cd69fa710f421c8c8f21863372666c25904be31ba61bc45520e504d613090748017002c6778c37001604d48268c8b02ea01e484182631fa6420c1318ccca107420c12e90a1199b3f2412e8053014a1bc43e587510dda1f643b386e30d3a3de466d8cab199a021434e909319ca087c22190a31fc942860888fe11f92014c05286f10f961d4437687d90ece1a747bc8cdb199a3392826c00b026a4134042869d01820fdc193831d04a63de47e4817500f2014c85090830149428637887cb0ea23f240298cdb19a60e641bb504d801641346454fe1810a1a747f0504d801604d461b817500f24134841c0c7019e424a826c25d1f92014c05286ed0de21f643e587670ea241f434e8f7919b602147e48111199a33947f0c44301ca3f841fb4ccd80a60e74042869d0a720ddc235831d07f20fd261bc00b186e322a65dcc7503de3272645cfd5199930de09a808500163f240ba807900a61a743568cbb0182094c1f983f707f200ac00b831d064e41348368263216a322c64290b9006a0e640668c37014a021c376824d0fb21b8c3a1808f069230642c981d0a09b32ec826826121053f4e06680cf193e3f4c6525083801641f67f58c82a09b002c64c4cbb826a002c826909b1975413604281110d3e031406680c7019e30dc10b801d0186110c6529075184d32ee00582f1203a04d47e4817500f2014c05286ed0fb21b8c65d4fe58062023a65dc08500f2044434e869f1932084c10b8219005606a41fa8c6b07f23f94019808f185504d600584ef19c104ce0f781328017002c09a8cbb219504d60058cbb205a002c09a8cbb84ce09c463bcca718d307bc63f4135826a18c2158c43700a60c8c15846cf80a60ac61ce8378826b002c66f8ce3016a114c66c8c69199204d464986cf05623fc2367c39d0016337c191843700a61b3c66f8437019e01e402987510f961bc40528255061a) (ReplayFast.packedGroup 6 0x1c7438482710dda1bc466384490c6a172c66546f184e203b400580790d3a1a7c16b8861027604e4003815503fe086410f821b205a309c6339075009602bc04c46ed84e241b464884490c6a172c64a41fd83fa320c2a5c1ef011507f607681fd056705cc8678cc883fb0acc0fe8159210a022c005807900a61a7434f80a50dde1f6c384871d03de31d416b8861027604e4003815503fe086410f821b1836405462d42b3811607f48618fc283fb022c07690b48117056465581fd05e203b40ac8ca50892022a0fec1591956056464e817301da329486182b3190903b60ac811101da10d421c843718463f8c0779011087242da099c2d7054e29aa077c69d1ffd03b60768fd501dd04668088ca681df03bc076811920da42f4645817300f2014c05286ef0fb61c74384906d01da1bb208cc0ef01da3f62077c159195603b608c81110d3e03b4139830501de41d4157873a81df0564077854b205d03be6508453205d03b608c8159001601e4029869d0d3e04cc0fe906d20ea41fc22a844f08a633245f78cd519b2330c64680a505ae1bbc57f87db0c02180c35c87090e3a1d6c1f1813b07ca001c07780ed07fa32c40ff41fd823204cc088869d0a96308408c81330a9605640fe8ca918e907f603c8053023204cc12c80a50dde1f6c38e870903fa0464099854b0c6209b47e1454b88a642da099c1591942114c7f58ca918dd04660998fd50232044434e8c210266322c099854b20da42f403c8053014a1bbc3ed871d0e12056465586ed993207f616b81fc8a97056483e8133823240bc0ac811920ea04cc0b990cc8267056403c80530266421405286ef0fb61c2438e82b303fa0b5c0f78c74856701e40298159210a029437787db0e1207e400581110d3a1a7c837885f0276039c074811f186504ce0ac81330566333412b8c74856704cc08c807900a602947e190c504da4224662413382b2327464290c504da1bb208cc11917e20564099906d02323f5465590bd00f2014c05286ef0fb61c2438e8c9903fa0b5c64541fd801601e409d800704f607fa08cc1330182044434f8455023233248638ff08233113c22a813320da03041ce800b0222014c34e869f05660c1415282b70a9604645d581fd15d904661ce807900a6029437887cb0ea21bec08c454b991e30c41918ffb0dfe41dc1bb42b3889e03040ac807900a6152c227813320da03040ac807900a63224642825905652fc60b98c8a8267056483e815908aa04cc0ba8c76826705645f981f9026640cc12d8c6e826703045f8844f186a04cc63d4c3580f2014c05286f10f961d4482d4bf38d3e030405a815900f240a410b81a9186a2fcc12b903097e703040ac8bf2986b03042278053014a1bc43e58751186a18b42dc81ef056231ea61ac0c117e73f9c6374bf1889e03040ac8cbb0ddb056403c8053199a0aca2a5d08505673f7c05241598222056413182b3086a152c3188fc9022233bc8088cda8a97152c21a826306ea10f422086ed1fc241cc84c46ed8d3a338c66e90810a99152e21a869d087210dc6118fc70a9a3fac8408cd485670acc2a58173061a4304664454b8a960acc0ac826320da017c005811117e218c46458c990d3a1a7c3764bf1a1ae11242298cd68a97152c63c854b02b20444131869f060a0adc15282b320da002c7ea80790d3a11246488c3b0d9e03a45d581fd1fe5152e0ac82630a9618c4645815904c60acc2a5863100be002c088869d0d3e420c376c2d710c2030c0728ce48a97152c15986ed211633ba376c4550892338a2a5c2b302b241b4005805317e242f4645807900a6029437787db0eb61c7438482b302b2098c02f800b0d3a1a7c84182d715fe42bc09d81390d72334c004800701de03b45f98ce50a9607fc67082ed0c2a180c37683e497e301e434e869f089e112466e8cc717e23244191825d05ae029457f86ef0c02180c35c87db0e121c743ad813b200a04e2610c55119910ace6108c8b05660564131906d00be002c09581110d3a1a7c07080c320f22182610c2b3210e056239dc453195d04661bb80090646046461c42b3861a0aca367c69d0d3e2bb2159c2b30d9e05cc664845119851b3e6438c8b02b241b464390bd00f2014c0528c210567056408886cf02e605c41598c348d9f321c645815920da321c85e807900a6029437987b50e761bc43e587510dde1f6c384826300be002c84182d70276002485686ce856732b402f82b320ae009c0914c8782b241b4005807900a61a7434f8455089e114c6648c8719862fbc6468cd919aa0b5c12e8aff014a180430186b90dde1f6c384871d0eb604e409d83e3200b0f94290800701de03b484e81fe999305cc0ba8cc8990f01e40299005014a0c4c643825d1959321e0ac906d0626321a802c44f02b2098c7efc19d198b1bc43e587510dde1f6c38482b10d9e43446624c7984ca42422ddc6631e45056618681590b7631e2376c5211e7916ee3768159198e1124645415982221a740ac84350aa23f7c21a907282b30564376909282b340148398c8302e601e402986ed200a41cc80e80a502b20dd40b9807900a6029437787db0eb61c74384800b0d3a1a7c67290831f8e039416b81a107c60f94430813903fe0fe404481550432027c6154159a03a195432685eb19b61bbc3ed871d0e1205cc00580790d3a1a7c6778bf32106))) (q (q (ReplayFast.packedGroup 6 0x31d464e800b180e04e4631400780ce001c0058c17195604e464181eb18d5001e3568067000e020c136869f0426085c0d48251003a005405290230d3e09b404182170352022a052c00b20463002045c00b204e2ff2003d08d00ce33340b980790016001c6068c7b191e015c0d082d7033a323c651800b181a1abc34e86ad0d3e0934612821f0192280c0ff871d0fb61bbc052853f19be3d2c66e842f087227f466a845b081227ec1d88cd0800f019c34e808b1e9607f41028119033a1a747a58067199a05cc03c800b17fa04cc7a48c1300ae068421f80070fb61bbc39c80a500ba0b5c0b98079211e0a9408e80e702761c2c3da871f04f207fa08cc2d700ce33340b980790d3a1ab434f824d0232054c10f80c91406208c50584ef07c231fc05281a10de90466005869d0d3e3d2408c8bf4840b0b5c34e8f4b00161ab434f8c01194e13bc09c824b18be280c1108fcb183d07f6005905317fd056637980a48117019c045815908aa400a0acc159033b00f402d902282b31abc34e86ad0d3e0934217815905ae054c0ce8ca519c6087c2778a0282a71ab4126869d0d3e307c61484ef02a6280a0cec69d0d3e0ffc4fe8ad3043e13bc65341598d5a093434e8c85183a324c64884ef07fe287c0a9cc19027301047b2408b999a05cc03c800b17fa303c5ff8c0100ae034421b82d70342029437787db0e3a07fc10c821f1f962fd2036c0411ef9019e033806d20a20312036d08d00cf1a7c033808304c2085c00e808b018a03740364135888e030a045c69f00ce020c1308217001604d4057808b02a62fe2045c067026a114c057869f0106098410b800b0116054c603413584c218c2045c0790116413c033808304c21a7c1098219026a41ac0fc90071fa604e483980af0d3e020c1308153042d04e600581391819054e00e806d802a01b209cc00b17fa303c5fd8bf504be00dc1ff80cb0223403c047408b8222313461b808a822330dc66440678016019c8208c0680cf044467081390222316432c864d00ce0b0c0a99003088e0b5c34e869f02b20674535415985ae03140ac819d99060a9c61f4159815e02ec35786ad0d3e29c41ef8a65085e10a4678803d1ea1054e16b8fef0d9d04e664c81118cb2193403382c3022231346288c47188630b4153903f0c0618045f6869d0d3e30dc62a8a69153a1ae416882d50339044603381110cb219341618139062632b209ccc370d3e0b5c36790bf02a604e463d41538d3e42fc2778c7f02730a9c53441338cb21934161800b0d3a1a7c5fe8bf7180e3d2409941118cb219341618c89191e31b461882a70d3a30dc64984ef1539019e03380c501ba03be02e8ff8818b002c60b40078eb61c7438484ef00162ff46038beb03420b5c1f18205000e04ec851813880cf434c839400783fe001c0d0813b18f613bc63f400b80ce3f5c03380c502221a7c1378305055e002c62540c5856203bc033800b02221964326869f04ca0c141839045057d019e00581110d3a1a7c0ac8067018a054c34e80850222152a0a9c44f20e9031606280670d3a0214088869f01de054c01482b707ed019e03381fc833b13b42748f3c80cf0ac40339075018a03be0058c6080cf0314088869d0d3e02d4077800b08aa022c224819d08a610d40608c4918a2314c627825900cd0ac634e869f01020ac2368c2f3120d031606281fd82223f740fe454b8d3e03bc0fe42b78d3e02d434e82b1822203ba0fec00b18b1031600581110d3a1a7c062815982b23132062c267209e06740628630833b002c08880c7019e309c7f68c52818b002c22a808b08a6113c21a80b5018a0974827826702221a7434f819d03fa03bc62941fd8016044434e869f00ce03bc628419d8016044434e869f01de313a062d04f0016044434e869f018a41b46238159810203be079815281db1d3436c40c5a0e60674133800b016a113c22a845301de0314076808b04be05620cec0c7019e42a20acc07d086a099c0298cce818b002c088869d0d3e313c0628c8c81df002c088869d0d3e310c0628c6c81db002c088869d0d3e314464780c5a002054a045c17702f630f47e68c5480cf0674029807d0da20ac2005c1110116031406680cf0016019c64f8ca500fe3f54139844906123f6a033c30d0017019c645800b011603340338cab0116031c853806780ce1124839808b019a044406781fd00163272033c08b019e031c0668ca5198e42a4005c2d70116002c34e869f00ce242a045c08b0d3a03b47e482b71e9633ba076c08b01da09c481540ed81da1a747a5815918d203ba0acc08b01de07bc8104119843e280a076c08b01da044434e811919ae3de466e843f202d0466045843520ea03b421e844119ba319467140ef811610d483a8159011604442a58ca101de10fc08c454b811603b40ac843d0882328c6328ca6856f03b467241fd994a32141368018811707f40458fd485673de42f5408b83fa09cc07681110d3e0c1404582b304aa152c81682a500f231f415b8c3b01d205c47f942b3811603b40fe90391922020c82c90b483fb1bb464586f10dda03b4159807900a6022c0ac81fd20da41fc05286ef0fb61c74384800b0d3a1a7c16b8861027604e4003815503fe086410f821b19ca30ac80a8c6a8de31bb484d81fc8ddb03b4159807900a6022c0ac81fd20da41fc05286ef0fb6) (ReplayFast.packedGroup 6 0x32c6079814a995f19cc35e4cad896a32ae32d85ae9953123c7d74ca7891e12d2652c59519471e6c3d74373992a129a1b4c369002e0dca650c6c50d6d327e06c809c993b012420c832706d5326632e85b4992b1dd43ef4c938d861ada648c5390a1e1572625c6111895323e3b787990b2a191425046098c2a1f243d18608991b1b1c2bc4c8b8c46320a644c5371f45321e1b185b4990b31b42514c838a461a7461f4c7f85e20b8a63dc52918f531f63c6855a98f7050c2824c7986be3e1263bc58b005931d63e68c6f9e3e1aea636c7750fae1a02635c4890f0231a63b884a298cf149c35c4c658fa2128c321868098c7162c2c4802c98c31e8c3e44c5f8976128a62dc48f0a05315e03e807b18ab183c30444f78a2213da629d04b0d01313e14582e0989b06a41084c4b80fa01ec6204c498fa21eba621c7d10d0131062bf860a987f1b1c35b44f7891213da61ec07f219130ee293850898730c941d680028c9716fc3d4864a986f012404d4175986e05c40ba4c37986e371c0bc8df8986f05dc0b9817b1b9105d60ba81731bbd04d60c180e3026930d6823827905f130ce6188e8f074a3a1a618c399073e3a2a617c03d013530b6313843089ff13fc3ad4c2b815e02b431840fd81fa0a2c0a540dd81ba010c7a94c2981e605f40b0814a97db0c945f64c27819600e4204808e9847052c0a780ff0a05308614180c108fd307e2b886b687970f2c0394c1b8316047a60bc4470a9d305660a843b08823bb260acf0108723bba2e9c02901ea03dc15885d30bb21982609c0f1023d090618980e11f9605a402282450482026c5f98531181d0cc615883d4865f0cc4197866088433f2c02282450842303a608c32906d5303e18c86b6981b12242784c0b85120a8a604c3bb00dd301e01883a3081230160358c01a0d202325ffc3150d6d2ff60088f6297f7099c1414bf9808a0262187c30f0d6d2fde29886b697eb0bfc0614bf3821e03d41514bf1863e0dda5f7c451071d2fb6228800297d710240464aed888a000a23ec44508f9091e12386b6884303640b68421013529c639587c894d300ac1b647ed835607423f4c28b05cd1f9e0208f628fcb0c7c1bc47e3888a0ac23f0c6170f251f763b3846a8fb70d6c3118f8b0b5d1f662d5836e86570c941b7432986560ca4330445b808e091c213809c858301140b4845a85730ae432982c08e3f1c7c83d82f8822301dc08847d380f6419a3e5c0cf21411f1e34f8f7e8f7f01dc7f247b580163d221c4c3a7071101ae029806a8b3319942cc408f80ee023a100c07b040104de03c813686f701641bd437980b20de21bbc05906ed0dfe02c837e86fb01641be41db80ae076a08bc055022d0f9603e83e4811b01dc04644a78cce129a252c6670949128e33384a28d07198c34146878cc61a1a250c6670941166e332859a8b2b19942ca45978cca165a3d8c7d30f8d1e9e3e987a68e531f4c39447178fa61c5a380c7d30e011e6e3e9879a8f271f843ee47238fc21c8a386c7e10e1900363e5800c8ef31f2c3bc47598fb2425a364c7d90d911d063ec87588e631d0439847278e821c9a38dc7410e351c4e3a087128e0b1d0438247918f261e423c2c7930f091dd63c987748e231e4c38847ab8f7e1ec23d4c7bf0f511d963df87648f3b1efc3ce47338fda1cca3d1c7ed0f551dae3f687a28e7f1cfc3b5474b8e7e1d2a39ac7b50e691e1e3da87868ef71ed43bd47458fb61d12354c7e90d511f7e3f386a88fbb1f7c35447c98fba1aa23e1c7e50d511cde3f186a88c971f2432547338f86192a177c73305dd1cd639b82ee8d9b1cd4177400d8d9a0032364c6c90019242e16b817304ba0be242fc05f20ad1e260418f888ec3038c7ab43ef810a0fba050c07f0141027603f809c83c3017c0f043f1810a0fc21fac08507e9079602f81e483c7017c0f141e780be079a10bc083042d084604182108427020c109420f8106083a10ac08304290b8e34f82e28a0b1a7428245078d3a141a284c69d0a11140e34e8502871701841c5412380ba048a039c05b00e5026e03f809a813301fc04c409f80fe027a08fc05d023d01be02d806e85cb1a7c17242e18d3e0b823adc0811e390536040814c829702040a5415181020542285c69d0a150e36030838c871f01841c747518872308a39ec00b20491cee1968f6a8e73037c7ae41e980be07a2392c00b18251c760058c108e17002c60747098016302a383c00b18111bfe0058c008df7002c5ff46f580162ff2379c00b17f51bc60058bf68ddf002c5fa46ed80162fe2367c00b180d1ae631186b68243017409046038f7e1c92300c05d01e204822a5c3170d6e188c0e8445b81aa01fc04d809907c6066a21ac6c71e590fde313824a87c71b1c79743918c4e10a2161c56d056f15d435b42b180c20e4213cc7890e790816359831a83ff1cfc3b041fd82660c1c003413b8dc61f6438340078276001a0a9c02906e104ee0be8fdc8267002c602411d80b63fe208cc05500ae30ba003c00702323164138862d0b96315a08cc119000e002c60380db0239046608c80db000e047602f8ff88233046416b80c5000e002c138869d0d3e40dc7a48aec8233001c836805f00163edc5ff40e781c2098c14140a5834e0742033c00b1829001e0038067188631240058bf9027207ac620408b81063cea003c067000e)) (q (ReplayFast.packedGroup 6 0x3f0e05d80a909053df61e780729eaf00540f04f518cb6197c0dc4f1b830a047a738c31f072e0dda037c03d00dd1d7621b83fb07ca0d1c3a3875c8717114c1c54e6b8366078269bc219043e084469b4df186120b826f7c3350cc1076e12d81da80df034c0374dc58f861eac3024da58f561e0a6c6c05d023e00840614d8791d2022446b4ccd8f9e1e642ca4ca58d3e1ada637c66d0d011f8e1eb87e307b5233601f80709177135c7d748b18682218e2bf8594909f060466e47ad8c1e14e442786450c861eb430248619faa09cc316484f8a72183c3fa8840909b1914251440f85da103a3b2c58718dd103e31080890f861d9420748478c2e15fc65286049083143c29c84f0907b160430248258c4e025c126481586a20d8401641538026054a182c85d044620543628825109e211c42683050afa185c03f80831b8e16540dd824f0c4e0a8c41f8653067e0d0c34b883d09ae2102182c815104a211c42686170d8a1e643dc885d016602c418288598636212e13a8638908f369c11148379d62355c1cc8eba904b2094458482f9a46390c1cc8e44904b2174059802303c202d4059862f03b2394240ac223102a369c2fb48158166217405a862f1da518d63cd87ba85bb19dc112c6c50d29088e112882f10d6217441b866f0d060b7433188251b0e1f3c3c988250166029c03f8083050609ec6d282231cd50b7631a8863032e205428a851f05b918d628b850f05bb21646f58860844b217442382dd0d8e065c112884b0d2e02d405980b10cee18d418282f31d45212e26a8de8844b211c11280b5016602c40418835060a18c442588d285bb08944178847050e22ec46688d31bd6230c28788350c2a07ec6f588c305d20b74098810b104122ee112882f106a233442388bb113931be2f785ae9177234c424c5170cce2122452c5b10cba0a8a44dc0691a91225e0df859a911f118c31b482f8d8a217405980b1014e0c14141831a9027021404085290a0d1ffe66f855c844b089442347f998de1f22112cf511fb2217441787f90ffe223c6f58813112e089466188ba844b198c059807f0106008c040851502620a1c1748def1b1a371411286a90e620b6c15381e11bd9225e41787f91ea221743ff8813050e0ba4331807f0102183444b851502621aa416e8d8d1b8a1cc410f82db1be20a9c0738dec912f223c6f588a490930a1c424488f905e1fe442e87ff1bd121fe78f86bc90970bcc666484985e606da40ec5951013191425247ff8216065c04280830ffe14cc294887f1176231c0fd83df1ce1200e3ba84a08fff065c44b8809109619bc6c5868511751fe6417885d1fc21ffc4018deb05d2198c085881d0ff2143c7a287cf0f26185440f480390ba1ffc42488030a2e223a401c55305d2200c25d8f1a9007200c30a889a9e370ba4331808500fe3f0c3c8855f08b23c6c3e787930c1a18847e98f238a6610ba424c85d0ffe204e05a80b30162020c182863105e6333440f47ff8aa60ba43318f7d1026042c7ab88410a2e1f7c3ba87910ffe145c042807f0abe157429b8fe30a6614a441f884909123c8c2504fe38a2e021404085071f9221227f0c1550aa602c4053819a9fbf1f3c3434fc385d2198c3eb87df1e363df27c4c76f09453c8e20483fb1b61217642e8fc3105d38be35487312075383e3358fdc9c0b148428a887a9b4f01fc04186251f11348626984b490bb348442e4d878c2a219a690cd87054234841898e049a4302cc01181e10432029c0418bfd1b4e34840f882831c5d369e04183131c1d2ff60538bfc9b27198c1798f229b0f02cc10c80a7050601fc1848d8705ae369c1508d929c1f07b40f58d309b4f088410d8da69c0b020c13d8e049b1702d405880850102153c2834d879b160a846c34d8b80fe0204110821b1b15364e6c9821f1c1d3f7633190549fb715fc2cb4fd9816602c40428305000d319628b8c649faf1cdc3e8868698cb198c25d87df0e6e1dd463248038cc6200c420889720963d127e9c61511053f361ef86049f9312f47e3c489094537ae04280810a4a3f1a6f4c0210022043a6c3c07f010602046c38de9043e37aa7e3c48f0a113f0e150807f01060c4c1244c458b821982538c7c30da618da16ec08301020b746228a708e5f1eac3974fb78f861e742ca4f8b8f56181a7c4c1cb049d318663086068fd71fac35e41b785d206da468c6170c1e23427bfc13114e20b6a7bec61510a13dae241842e9ecb14e42794f5d806201ac83487be9eaf210425d884a9ea71b542514f51804202c40914f498166029c1414f3d8da61f0a634cc690e6d3cee64a84a098a7198c6294f2d84d206bc0f141b78c2a07ec3e4872b05b106d60da81b70cc13c8603d8255208d3c760d381e29e0303942404eef8ce21af2776c18101853a1e0708e778306030a6fcceab07463b026efc453071d37260148cdb1e32043a6e3c617198d33c62cd8cef9e6a1a0a2ccc57f0b31339631c8ce38da61f52670c03107fe023266fc7910fbd3376041826b0185336e2c68cd98cf6198266bc2810c4e024c1264cd58b6a188c31280a099a7061407c812299a3181c667c2f103f20b823fac7850fea1e0c3d586050c821aea666c1fb1ced332e0b586b699930bec14882e08a7f14fc35d46bf85e63c6c79086be998f15f42cb4cc58b7e1dac3cb4cc38a5630fa65dc52b0969) (ReplayFast.packedGroup 6 0x109c8188dbe9acf34dc44980611aee017c72e8eb503da359a76dc1ef1d1d358605d80a91ac135de69b83a50bd2224c6bb85610d8e002c1c980bb017202a4030847f1db63bd46198efb9eb20a0a77ac06100be07bc72a4edb81520e4c05d847f0bd2224c69b8d770ac21b1c20e800b0d6d35de363800b072602ec05480611df60e941d38edb1dea408c7f54d678542389269bc8930bd20e4c030805b1ace35dc81390291a6e35bc6b68d730742357c363805b00c20a8468b902b003e003c35b85a706260db469f84270c4e33f4818c229105934de814805b00be34dc69582a11a360c4c0f58d429a6f40a402d8d671aee0e4c1cd83971af2358c3638d369f4b3e948214d37a056016c05c801f001e007435b85a706260db46a084270c4e20b469b8cfe9dc7007c0078ee2a057007c00784b30a5a0daa814c06100b6352c6a8839b1a9d409e2f488930ad2359a801cd73072e35a27f7c1eb1a7d35de05d80b7200535c610f82291a1d359e1c9806100b635f46b8839b072e35dc6b390230d8e3fba811c01f001e106c259836a9fdf016c0308d711afa0e5c6b3839b1aee1c941c980bb01523fae35b8d61883a11fa449c5e90ae6224a699c4b11a65224e44985e90726016c00f800f1fd635843928d77072a359c258836b1e0e1b1c7f74d618ace17a2699cf071fdd027621c805b00a2408c699807b04b61d6437185ff017602a402d801f001e188c31285a9013a0fc468a8cfb1ac208841ff808ea04702e400e82110c4a17fa783c4b11e0d404605d805b003e42ec0fe4fc78a223f1a7f5c89300b601846a58d730d2222dc63ac66b18ea410a449c5e900c2017c449833907460e642b990111cb6388e15081ed1c45385e1c9806100be0e7475c8e450fb2385a449c8930bd13c1e00f800f06de188c1b54ee386de0dac3118fee9c4311fc31185fe9127002c1c9801f0036003c44984b106de0dac08786230aea3d02449c06111260e742b38eda912715cc2b38ee28bd33fac2f4487d8726138a2f4c5e9072602ec05b887d073a153c783487d817602dc02d8e210a9e35f2403cc750d0117a640388930bd2019443e806100b635cc1c985fe90fb018402d83931a9635cc05d80a9090635b4231887d0c46232e1509016912717a4030805b2046116444984b11ffe3884813489388b20194465806100b6224c25f9029204e3ffa814c3932155408e0328d19204538862f480651c41408e1c9806100be016c7598e5b1ada42ac81150279ade3ad4811c2a103da408a7ffc06100be39747ff8e5aa04738941d38e229f873bdc1d38efc900f17a403488069c43201c26588ca9a330e4c7e145e98aa6408c23385e91c420e4c05d80a900b6120c1508d18a04b15fc3088596a04702ec054839300b617a423384831a9d38862f48393017602a42418e20a043161c2d84fef8036003c7a0810e9c43119c032805b1c423fbc6ba50158c6635ea710c05b08ce06ec1c98065215635e47108d41202a405e2ff85fd0b0e16d280ac0b9015217fc31282829c43016c02f81eb1a5117a623383930bd2388480a839900ca42ac05d80a900be120c0f68e56a02b02ec054806100be120c0f68e5a9c430e4c80a84671c420e6415080bb015201842418e229c4317a41c980652156119c71082a12029388605d80a909063882713c57d0b2917a62f4839f202a119c1c980bb0152017c2418e61054207b471345e980ca3fbc2338393017602a403084831de517962f4864f0bc94056233901708ce0e4c05d80a9202a01842338393017602a41cf84831d6540761cf8eb8a02f0e4c032806109ca12c47e19010a02b120c76050119d66403e1cc8ea88fb3007c00787d8a00319ac35d4fef898a131c407454d8a0215327f5c3931fd53fb6313809708653fae03284e29fcf0c8c1f24fe58a4a1ada44bc1371a95200602d8d5480cb0b2c0328fe68ffb00d403583490e8a1b6a317c61f112d01960328fe5017602e402f88010be21ff43178e508ffb019471c87fc9003400440040659c720192752c10b033501967f6806509ae3faa032d00f00ca3fb426e85f1115915263cc813b8f7218e209bc39d07463a92032cfed201e1a4402f805b1a463fbc05d80b70a92139c7f6900f09ba0f1402f86911fca01746e580cf016e02a402f8e4300ca066c0b0816902aa37b46cc8beb01d205c409d8136a01f0b2c7f3cfe71d9d401e33c82c904493fae4388fe500c20b2c7f38feb073a3ada802c6250d6d400623388069fdb0b2c7f688049c7319e41638fd29bff37fc0f88e389fff018402f805b07360e9c6934ffb83d607b46a14ff9900a229c26388709fcb0b2c7f24fe38e8a0d1a3fecfe30ff93fce09288049fcb3f947f38ff29e0f018405d80a909063c1c77a839f10e13fce02f8e4d1fe619dc33c88ad915a07644214ff38d8a1a5a7f6c0bb016e01747f68ff3024a153c6ec4ff3817602dc2a78ec89fdb02ec05b805b0a9e354a7f2cfe51fcf02ec05b854e9fcb3f941658fe69fd7016c6a94fe5816e02ec2a78feb1fda3f944564fef80be0b2c7264fed817602e42dc86331e253fae34883c91d853f9e7e18ec29fcb02ec05c806100be19dc31885e89fc707644064fe18a521ada706c1ef03da38327ecc6250396326664c82a29fa7017c02e8289057d385e030805b1a9607b470b4e7d80c2016c6a581ef1cf9)))) (q (q (q (ReplayFast.packedGroup 6 0xde01b86d49a6f34dc6b34f5b8a223f22458c61111611fd630787f497d7032c5f54c078196301a3e9c25d0fa534862958d209cbb06c472e4789886e1e222a6c1890a991a3e0c4868e9e8b14cc7f64f1b82fe047a62cc0f91e353146307883c8f7f031c3df46c38d863d6a623c07900fa314403d8c47218a31620a7c69d0d3e0544014814f017e42e40c38006912702dc02d869d0176224c2a887249e67198c7a244ff831213fa107c269041d3c1e0a185050cbe0b9a77dc6b50d623ba277ac45504da030a774c4d30af13b8e799822e9dbb1ad435884b50ca21a5a76dc4d3091e32ea73fc1bf0c3e331a73ec26303cd397615681e49c4b069c0f24e238c2e1652710cc490d01386632e85e69c2f18f467186869c23197c15f4dff85160b8a6e9c0d9013d076e0d081da9ae314446b84599868616626dfc60f0c32185c5ba4d778c3628d26b8c51f0a3a269246dc8df11b612fc47345e98c2e371c2cb857f16f10dfe1ce837e871317a46bc83891afd17a62f48fc2985f2e841a18b7a81a7034c6174d61835207426a2c48f0a09056e28a815a9a8719841948d358b1e00b2699c66b100d34b61928aec8f130c841fd83e4871717241c5462d835e1e22028cdff03de014206dc0db1ef91536226854c8c5718ac060862c8c8f1af43f887290f4e0aa432385be998b15f46628dc69a3b0c7c21c8c270dce40241bb4d19987e066a68ac61d0b293336336857d199a1a0a685c88b0976229a680c61d1e6d337e2888489094120066968d4503d634723ecccdf0abd1a3e280814c8d1b418c3908f208933126433045718c463d022b5c4d50bfd15861788fa4895b15c42b586b682f305e408b437f9dba0e8c77b42b78a4e10ba028c1ed1c2100661c980bb01520144241868d095a018402d80191a9635241ca8d4e803312b4346809d00a21a3c00c4257817602e4319409d80c2016c6b98d69072a35e2028c68d095a00642b080b9016e018402e805b00a200743ec8d01013a1c246af8d090ae605e46b682c1087633f401c80cb08120c4c69f82570222086410f82111a6902762118393016e017402d889306fe341c0bc8573056e358c16088011ad233ec065809d006e345460fc5a90bfd0dfe2b9831f072a224c22080bb017202dc02d8051183e05e41608cff06263504685907706fe16e480a4d0b80ee095c06486f69a031a34256801900c2016c6a58d49072a15cc6a74c318d62232a60fc05d00b6341c60cc3951a15224e29b80bb016e016c00f801b0d3a42ec7d887b5114121f63438ce30c6d200602d801b001e1a4436184d51ad2019c445810f06820cf429788a90d7221da3ecc68d095a00641c9806100be016c6938d231a4a0e546948d2d0ad615c4348805b00be1bd435b80bb0152388236ac229011d1a3e348887c8d1b01a440244ad80320e4c00f800f095a12c41b544ad895a00641c9801f001e12c4783836f05421a342d8869109c11a3625886551a661a3c270468b8daa1a1a256c68b072612b402d8133003202ec05484831ac2307a345c0190962016c1c9805f0d16353c7248ec50fb207b470c468b8d1a0e4c02d813300320e7434588008d1b01843468eb28d17007c007836b1a6615d434584e48d1b016c0308e171a9512b61c9801900b604cc25686b31dc5152e00d800f021d006600c8423016e02a40b5819a8847006c007852f0a56043a00cc56100be016c6e980191b7e108c2a58d431a560a840f58d1a8a971a3444985370726152c7fc468d80c2016c29b8d6d1ade35cc2ac88a70a9715e434688b709962012211c0611aee3ffc21183a703de3a32211c0611db63ffa00ccc190726374c211854b1a320e641cf8d01072602ec054847f003207bc6184d01817602a402f8d011cb130666e984230a9634641c980bb0152018402f8c191cba0e946808e549833374c211854b1a320e4c05d80a900c230646198d01803211fa60cc1ef0845152e2118dd300be152c725882d83de39fa2a5c06100be0e7c73e8e4488470e4c030805b084604cc6a58d51072e35246b08f4d1a31108e68c8dd3072602ec05c80a900b6003c00e8c190e3a350c23f8d710c4e108c41682110a9634026b8c05b0e3a30fa60ccdd3072602ec05c80a900c2016c007801d08fe30643848d3f0d8e1adc3138423105a08442a58cfc983302a41c980bb08fe016c1cb80191a7a1b1c02d87070172003c00e86b70c4e108c416821119f6152e2a58d70803302ec05c80b700b63584150841f04a220b436386b70032306437f4dd3a0220e4c05d80a900c2016c1898dbf1ba6352c6a883971a92388c2414dd39b7e40441c980bb0152018402e84831c4a3ad47f98dd29c4b36fc1c98399073e3aac711cd611e9936fe03090291b7e0e7c1ce8ec09b7f3ad41d38eb29127016c2f48893073635e26b3cedd074a3bf269bc399073e3baa2f4c39f0bd1224e02d8d7e8bd30e747844561872617a44498d371ace0e741cc839f0ac236fc71183131d81388e1c9839d07320e7c2b086c7001602ec05c80a91df611fa2b0d02b1dd215847704dbf9a6e359c2f488930d8e35dc1cf839900160e4c35b8d610ad23ba26bbc39f073a017c73081ef1d21359e2f488931a6e1b1c0308d671ffe35dc1d38e231d6535de0308fc300160e4c00f800f1d6a3bcc1d18ed920560a8471286b70b4e0c4c1b68e8f0c4e) (ReplayFast.packedGroup 6 0x1e2e13d8ccf0c71156e33585390f1e042c8ac912f162512e68b8828b222a12e452a827b0c72440c66844b9a22a0a2c29c917b08ce334431b409d8a1e446c3118533051612e404e8c6b07ba156c19c85ab19be3dc43b6830b0efa37fc0958f648ab714e4287901708521f1c22c812b0ab61e2c7b24c6b8a1e31aa8bdd1150516286488cc27b223145e68978b54a29f453c7b251598a72145c33584bb18861e043f88f651f46453e09582f11bfd44fe1ee83390851027625c85390a2e0a2c083914f22b204ac7b287810efe1dc43c68cdf0ab60ce41d184590b5e027489f446188c22df27c4c4891f1145de7e78f1f225945c68b886c50d3e0a2c16582a30f8e16a40b386b6a2eb130449b5173898e24a28b8c10b0d8a0b2c7cac4dd0d35118619e846109723e5466f47c18f221f028b7c8150b5d0abe15782e0966319c4598516d86c216ca8b5c27b1441446631c8cd18f721edc7e78f1f0d761b043208cd0999f1ee43db8fcf1e3e31546679118a2d319cc35d5167889a0fc2637c63719c631ba8b2c5870b6545861ff863aa1ab43548b05163802a00ac1b55161a2c214642878b4aa2c32d342898b8a9f1f3e3c7b25159a2b21f1c2d84cd98b0e33628afcb130a322c8a7b2c4891ec945768ae86130c2a28828aecb6f0c42294a89fc58b0b1244fa6bbc60f1aed456e13d9122a2b319742c590fe9793145c2888bc8a2a72f242448b98a06711342a74f6b80fe021405380b51ed53df68a98f7d20662e22818c5172061455e89c82e0a2a72e048a98bb4a2ab143c5c85153897e2cb28a8c0030bc9453e040802321fd20b6725882d1aa1451e8a38432a29b42f417d813d2297047c15c51498b02181a8a3c3e70905451617182e5010644e28a1c08101060b928a0c4c9098a245289fd139005a44f609f90fea27724dc2658b2ca2730a5c14c802ca26f162c0dc5087a10e10c289ac261042144ce3378a9ea2630c9c1f8512f87be1eb2886c60f221944b62c08cd11ddd44ae307861b149544563079114a25344a43098615145144a6530862116f9434e32182f10c0e3c9c0fc90d2a24f0f7c79c91190c0a07e4178864505ca04ac7945125890e12d2891cce5208544862f385e3223f114c001511d8c46416288dc62321b91fd63fa84f0a233181432086bc881b1194044840ca22f40341ea51158c362982889c5170a1e2e3a888c51b0a3226b2887c32707e9443630c861b144d296630d861714b1442e28d850f13a1442629c8ba6a20f19ec2c78660a20b035c04c51038a722ed2880d101179214544ed51018a1e146c4e950ff85ce0b8c1358210a093412434050fd9e6a1a0287dc525091e12d4193804d06d943e63318fd6a1ef082c12750f5a1ea26bc28c89daa1eb148428d8b70a1e743cc28c851b135143ce5b5852113a931fe7d1812b18fd43c65c98e7f145d43be41e8fd11ddd40ae8158210a1db28b42878a2ea1d743ac2878515136943ae5c5851b136533be3088cef10c543a641e8fd12089200e30f87928f3f200c3cf50e789122eb286fc51f21bd3e9e2998fa6a1cb194c0f085eaa1c70d0c1a08b1aa057162c81550e18a22145c5e350df8a22145c4e550dd8d3e3d0286dc1f905cd057e244815ea1b30d0c64750d7837e3cda86ac5110a3a145c5b150d382560b92868c0d501311dd63ba879ea19f18b415d50cd8a3a1f0a864c51712e9431e3b587cca18b15f43368f3698ef16dc2d8836518ed3cee33d82be82bf199c79d4087810e057a3bbc7770e0a04a2861cccf0d79430602380a09e0f14a47834def866637ba85fc4bb175d42de30890b6a17b0a4417d82e2a17742ec30f861d144d42ee52c862116e942de30a8613144542d624384a2a15f42bc85a89a10a3226d285ac51b0a422d32857c51d0a2e147c4d350ad808e026a855c9bd0a422d52854c4430af1429e309861116ed428e06c809a8eeb1dd42534fdf991e3f7a2c8c3350b21428624b81490a09427622183f0a1370cb422583f0a1330f4402183d8a12f15fc30890939eda165a6e2c57f0c223712848c4430905423e33b85eaa11702bc85c50898262266a843d0b9088610ca842cb3f09922472841c7af0f36218a840c0270052085c06090b8a0b702f405f905aa0ff185c7eb507d88ce18da83cc475018531063088c40a0eb1e8c3db5073866a42e2837c4590c6d41b62c0866d0f8a4152835c4a50eea1e7a834c44f04da416a833cf3f09ed417e19a83270b5d416e10b802b217138863368e2118a141661ad8764830b0af407cc18501f2053282bc0e3090541563e7868298d712e46358840992b325425247d988ce1f62827cfcf20971ee431b50458ce21aea81fcdc70c7207ac2df50398a722dfa6b3c4bd1acd40ce2628b1e908312244204df99bf235423c5c77d0f1531b663684a6a06312ec2534485890a1a1a3d8c7b10f5e182a815c1a90b6940a61ad85b4a04f1eac3f986bca0470d940e6c1cd0b6940563c987cf20851aa630b86a8a02315fc7f94fff9946165a7fcc4b909762d1a7f9c66b1e6d3fb63e786809893312462a4feb88ce18f27e1c3c91f853f260d78269042d3f0e1d985e49efb12e425d8b349acf12e448a46478ce207643234be7a0be1af23aec61717cd103e290840e8d7f19cc35f42c18d5a0b0236ac3210eb9174e22985d28b3318442cc437f88b20dfa0adc2eb02b5)) (q (ReplayFast.packedGroup 6 0x18b61a08b1c813b12245c4400d801a027443f44b98c2a456a04ec10b1eb62cdc2a3809d001a1db469a84b918fe137c66991091bce18b47cc87f10fa225047999159125d18b617882a7189e18b47314fa3899224e269ad0bf170531fe54a9159155125065548f3312810036145800c956f163469a4227a20e00b2006c10b001a089c5d9478f82860b8a113c76d0cd6003411386cd145e130c47942278eda0034113866b0d021f3c3b7878f1f8e28ba113c76d044e19ac006878f1489089e33581430a520b8c17382f103f2089a4a7c3392249253601581d08edb042c3b648318f9e1f343bf8f1f18fe13ca3c7c611037e433a366c57f0c22435a113c6810f9e1f347e78f1f18823e8c1ee85370a0d0036085876d044e145c25d9159129a3d6c0068a4b12862aac79987cf0ede187c25d85170cd606fc4268f3689171844867400d8a2e12ec4a691590cd6055416686110f1e433c34087cf21063f3c647848b091a312c1a281bf10621b340de800c929b19ac0a182e305e21a043e787cd0ede3c7c25190971f45089e3b68b371eb6089c5c78933153214e4799868d8f9a3c7c8004227966e434c3b6868d0992089a346c57f21a619ac86b88ee844f19ac34087cf0f9a1dfc7e78f1f0d1a089c516476d813a12e44a78b9d17b62cdc5e78f5b129a1db455b494fa03612e44a78be114aa2cdc5e4821c929f12e480d8b371eb6253c4fc88f90eda29327adc28b216e446a4a7d01b166e12e48938bd5157a253c3b6d13d0eda3d6a0fbc27b03ed44f629c85171e3e1df48a78f98a24f406c28b821c8b330d0c3ba8598a03712e45cc828b216e2cdc5c8901b1536446e66482c50c5a453280dc539174615fc51b90d320360bc462781f9223345a47e88606a03719cc29c850f0cca41f480d50978a6e121c63d50838976145c262421d8c3e199410e87930f92425c3dc87a30c72086c7c74fdba1063e3a346c1bf1fb61a1a12ac2550d19434e30f86111469433e3408fdb9e6a3f6a78bc4c3126d1c6e3d0871b1e2d21fe04e8bae8f0f21fc3db454382b21e1c2a150bb858e17c434c50b7804e44f283ec6a5043b06fc7ed86350439334e6698121004e41e614c90fea0df3e3c7e886c09fff190c79342278a7215fc36090d30d7508762bf8639043a089c7ff8f8e94b3183c52c50598ce62a827fcc51721d93fae29c8a389faf14e449a4fb3a04e3e3e2bf86069edb3db44314f8b87d644e23cac5170a1e2e32382c7050f29057e1a0815e9ecb1f0c2bf8f8a9ea7160476fc67503b216fa710c44f1bde42e26dec46d20f113de27b8da59b4a181266fc32906d9334685b90ba98fb0cbc1584c6f8cca425a635c33d1dc23b7c1ff8dbc988709c47354be9a2e62c7a5c5d1751659027604e8b378516050c3e38f7112570c246ff478f8cce145c7eb478185e207e4627409d8f02188c04e905906b624ac3c78b3714a62d3630d915a966f042c3078c6b0c4614cc8ad88f314a2130c7108c6f07ba3eca3c0c92b22ba1e3c3c0915b14891e06495810b0f1e19ac3c0878b972e1a144a3478192564574145810b169a1e3c335892b22ba0a2c3c08c430986248c1ef878b11e51e063c087af0f761fc48938f64925724ac04e878f02162cdc5c58a4b2256456a5c5c53922b224cc2648d32966f188c82c8b3722562e2c8ad8a2c971744ac14584bb0d0e1f3c3ea87cd1f9e1b4c78f912d1426292259bc62306b614cc145853922b235dc59b492b8f1e042c495910d1716292c5b48bdf12852e2e8869159146a2d4c5ef89329257042c3c7910d17162fa45168b4b17be24aa5f4c4bb22b6337c50f4b8b82162e2c3c74bdf89921a2a5c5c53922b21eb41ef8d330992247a3c7c78f17661e3c04e8b8b2236188c82c86c517d229845ea8539222a09ec3de904497171e3c5c58bd50a72042c5d18b7d222611944a784bd1f1231f25c5cbab013a042c5c3828b0be6444c24482cb05463d9c3e384b702563e3c25147f5897a24f23c7c78f09722eb23c7c09d0f1e1fd43119059171629545ef828b0c2a333e13d86390f7245dc3db4b8b8d8a446a3fac78f0216435425c8b7122a60f7c88187f48f1f02743c7828b22361b1488a862306b614cc29c8b378f5a0f74668906f08511e3e08584b922f212e429c828b0a1e1eb41ef8927097a3e243f791690d761b04547866905e2332416290ce89730a2c16582a302c21f1a230c44d07e502760859171097202742308bc7171e2cec5258ff90cd61a043ea86d322563faa230c09d0972042c2308b3f172e144424484bf098b3d4c34344618cd6143c29c91590f1e2c9a04ec4b922e2042c5d18b4717aa2f8428b809d0a72118225cc4b9199e042c2628b37148a2e2c30a84bf2231284e13d8638898b042c2628a129fd709ec7f544c5a256131434387d50da641f2509ca131642185425d91198d0e09ec6724cdf88ca21f2667c4b922e22eb250ac44307e51a2e232855b84f6385a25cc10b0972156c311868b0c1e2854635d15b145d285650a860f0a6619ac25f8c430f021eec7dc86370d020bc422c87cf1bfe1dbc0958cdf227e13da50ac60f22b62852345c66b0516143c29c91591aee1e3c88c8a0e8ab70a2c08590d50ab645743458b4d945e31ac5a6468ba2ba19ac66784bf18861eec25f8f65067a1a2c66f4f65a2d618e2667d15d05162c6450a8c6b87be) (ReplayFast.packedGroup 6 0x48d65ca84c9126148ce25d84c3128948c62618938a45f19cc17982eb0fd548b635e90192049417e82f83f09bb7393c6ed82a71d4148ae0be8754a36709d48d941b184de3efc0f081b1054548a68f685ea9cd706fc81244fd84de39aa0c5c33309fa42e207dc2bb057e062c07d811e84570ba411546918d223b82912cc8f1fd906ce33085eb03664892913c20b05cd29a600a8a68a44b09bc15a81e0a4470114050522190be3ef490fc28d0545487631281cb20413a1e31285b09c7f0e8c7454e038a620d8c25a445588aa3a1a0c7c189031d20064008e0303de07b470a4e039c0607c471f521b80a6015402c8d089fcb1a747f252198a724002297c5230a5e053264fc047193d485e02684b4a42b0bcc14382d8a42719bc341521188aa40ba907c6230b6d434e07990d2a343020c13691a0a41b09b410b4fff888a0e3a35dc5391e3e1df47ff86baa417038c2bc52098cce147c3c951b7a36e18f2019c03300d5481e012836ca40b03a408b5131882244c2901c4e70299480633f85fea3ff097c3ac4d2d875634b28fec323087a0de28fdc03100d547e63378a78a3ef02ac05f847ea263110c89843cb80260f2a8fac28705b547ce7fe8c4ea3e306240a543cb80520db206fc0df079547be31285aea3db06bc13481e08897112c19682b0a3d7012c05248f391e6142428285b323d30c9c8b351e78c6e1e246f3453b8a761aea8f2c27103cd42a62a290a90a051ffe28d87fea3c7147c25348f38cb61414284833522cd1dde3bb84a687df11341f748efa3c623cc25d88ee91f328dc52a84bd11f1478e26484c3145d47868418a42a3bf40048b48ab4a3bb2cdc81251db998e418c3cc885985e21ee442c51d996060bcc55751d78b7646bc89151d58d7a46be17891aea3a714c42194c3582f610ec61a51ad85e2074c15d506d8f521fca831ceef2032371a80ac2eb0f251c7e33182eb0a424052276c2c518150b5633586630b02410c2dd8c7522462d343e787d502f609dc13e8fcf0f521b4c62b8c510c0e16f42df8637087e016419181d90dee46b40d181ff05a241b480a84ed07fa0f920d1c2d503461c7c83151b38afe1e743d591b30b2d474613a91229f231a747c8504fa09e18128e7c04f1b413d963328f6496fb18745be51cd841200327fbc17d0102038c7fb51cb82fa052a8e4c1650299471e2208e70a38b10e473851c3887a0c8c1bb4c05874a100c60251c186221ada6a2c5251a891d5e3b787569d3b392c1538e9ca37f0d7c3128764a37b050c32f82e281d703ac2514ee587323b928ddc8a70a7222828dcc01910e1412628b84bb209146de6718682a36b017c02e865d0c9e0afa8d9cf8f037607e412551b1895219827e9c67b1fa546be13a831aa07f15f430b87ef0fe21fcc3cc87a70da640fa8d6c66d0c1e31442c086070c6e448c21f85bf0342034412a519183e207ac69750eb8cf617aa86fc35f0ec933163388cc4985b025c6164de78c22379a7adc5291eb53e3e3088f8ea047437c8754c878c4e408a431c61110c503263118c86806f032401b41418a52050278dc6252321329e2928ca69b9303c478d442d80563722215c42d0d6a10aa8d5c3a3006a01aa401c665100546a6140827f0185469e2898736a34b01347c0810ea34701341b551a181c640d28cfc1bb0b351c3e28a848909461c3c0ad4e8784ce3a1a8cec251049e09fc10b519b8a723e628ccc07f010a10c28cbcd371afd46562c483570b5d457e32e864f0579176e2ed86609633457c28b851d1631464e33d85e6a323162c0e285b0a31f440c5d6413f805a04fc8a24e659c5235fc0f68e64836f06dc5e0518d8512336a115c1fb0455317662e86fea3170d8c219517d8102020c1734e079c0e2e6428c8b549c0f145c28e8b709b4302148be418f831e0b8a6cacd951cda36a41108e129b2b365410d82291b4136566ca821f1c0d462628b855ea30f1cec2f241418282434a8c2c2610425460e1508ecaa3030bc42dd4beb80722faa8bfc1a9042935f65d68d7d178145f6193802ca2f707645ca426b84d6085a8bcc2f31581306e15f8c1b057545de13781e2a2eb40cc2844e8d87d610a26a0cd411d120e647465173a2ce14228a0c1011e8d383633d914d0cc134ee192915c9a2734ec6898e0d1bf544ee8a0913a81f70afc07d8660a2e316c42c4858b22d70404016515d851a0a3c016514d8526457269dd14d1a75457614a802ca2a7190c250514f9aae04946ee5039a0722e0286bc53721ad45360f881eb1a453a066aa8e81227b07bc727512783960942791c0971e453f5e3388aba9acf3f5c49b4be99ace2fa269dce351c1a34ea892c67d0cc1446e07a80f70cc121fe335887e985b14cc61650d78a52140a348c6911d51434e24b8504a19f18647ee4bf585fa2fd285fc66b19dd127e335866519de127c80a50b785e21af284cc66b0d99425e5c384c31279412e8258b8689832e2449f84c1166912fe25f84cb1251420e51584c311e1412e49e84c11665378e6268c4e9bc3378c683839d1bc13a4e08481431d25406e1ec90991ec53e2e2ff8eca9eb7050c2844e938cbe37ac7c585089cc70c941c64de78afe18126bec3df16c1334e67286868c5b0d0c316415f8a22057a497c6c7125d31fe3ce859a966f1e6482549419d26398c0f78d7c925f18a435b487f8ce62a9a3b6c1970019))) (q (q (ReplayFast.packedGroup 6 0x97e12f825d1c6106d632e86530cb2197c0da8fc9241a178a8fdd2bd0a11436630e90d89cdf038c73751198ce24b4261dc3eb1875441e30786068457185411550a98a4642a27f3c43d1fcd41be296927c9ff310e493a4fdb8c4e3e427cdc23b1f353ece06391fa98b7149462d4f9d82d24aa276cc1612555036606c9236885b0094216449f8c22127a68ec3951a393b5e3088fb29d6718448374e8d8c1e4462206c51b08191a2e310868a8b3314742cc4bdf8c362f7a260c5271d1912fe25f84c09c23154c7fc4d6f8c223f6a6b6c293220d358e06a8c3688fb0eac23e4d5f80963e7227cc1712409059e0c480f302ce13e2136c26d1899238e3288e1087430e84471839f07360e5c6b143a19ade357c1d283a11ad9357e76b83a71abd35be6b78ed8912f225c75952a58c9e197432a92a4a5c714b4311847325c30d6c21452c98d8a4b2296fc3cd078e3d12137c26f03cd489628c834309764892242c4c9090a3ea2931c51924c5437686e800c85531ca415450dd8c4e437296ec2f31f714b6e2f882dc9eab135c65444479eaa111c96cc0ab0a9d4a460c19290a533186494c4c698cce31a2672cce50d054b5e39d8390a5ab17fc1c450d98a3a4362969c57d1dbd3dfe176861b0e6d39be2248e6e9de70a1c7bf4d6f9ade3bca3f6c69d091e012c3f6520b8bda401a23fd20b08fe15e2669c60f19a5452e22484828247452c09152d18b0216fa2a4c27b0a912fa6332866716492cde30b8b3710c51e1e3c38636897f12fc48a84c3163d2e2e5f48b8b1701343e0268d0ea59f079c13782e0a59b0b1c60552cb8b4e17e2964c2cb0546194c34b52c789aa3dda962c51b12b128361798a0c8f8b0a1c3e241278f761e9c76f405580aa014c09352c389921a1a8e4d1c90bc51ef63de86c0a5830f2423d51e58b96479295fc35b241d34ee17682eb1419342e0308d3a86e7199c1b9480f9b46342c40752bd829605440c48502a5770cbc00152b9802a009c0874c77804e00ac8b18c7706dd4ade0838101156d406680c8862a56b10cc29390b908554ace3638ca4a56307ec8a4472f8c0e1cbc16c42278512463411352af98c6072c82a52ad81e60532851c04521454aae079817d02994aa606a92a7808a026a952c32f07194a8e24b84951e8d49f6326927ca543009c00981d0a53f010403845498c36152473f529d85d6314a94dcc630b654a6623286369ecb18447b252979cd238b40f68d82a46b0d0c68a516d8b0e17bc8b652338d6610ca78bc04b09d9039e14482c50636039c15d4e778a3e265a6d5ca5508ca28a26d1cf17098613245c04d97a46648d2114c085089a39da10dc2291b56365c10d8da2a52b1ac418d4f179e2e2ed2949c4731ebd3c5e25e8b88925b24fc9498f1712594a4e25d8928923f247c49184bb124d4a467ba854ea51f194432f82bca51b02f40f14d6f91c60e8c6b7528b98b20af2941c62708fd3f569088fd4a293183c8a450558c4a16d2819c10b0cd241548198b8125060bcc78b8fb8a5130ce41ee8c2ca0672e043298651251240cc57752899e2e2e94943c5111f114a160fd828705e60ba416c488f8c32223a941c67b153d40ce63d8f5b031e40ca87bc1c321ed494e929851f0a362e628aac62700192f265e4915517314a0635986b1085210c493fc0d901313c8e3138f22a393197432782ba82db0a8c07a804502da026c298810e9ddb10ec0bd87589cdf09cc7764e158832443a704c0f32391302601f8c08845308a473782211c2908a6114821f1c110df62dc837c89f313e40a6527d8c4e30fa021c0431ec549ee13685e48fcb10e41ca87e487170c941c5503581ca40d293cd0b907e2149c28245db85c6085a2ebc5d70bbe19822eac5d50bb549de1da8aeca06b099c81a43798e7e11aa002c06b000a0de293ac39517e149ce0da82169aeb01ec12e900a988b02b40578632831711340c545c78b8e31126b2c5ef0c4a405a1c5c3af0715238e4718d65073a3b82471c395073235d246fc8df11c612ec4735271854649be025810ea4db2bac25e8b089c5307c471448f991de23e2617c53308512f966178be49ebb031c7ae526b828e37fa934c00906ed386e70d8e4f03da35520c3c2e7030e0b82933ca0f0a3e25526b4c39d072a35a2932c51f0a422d42931c4650abd36963118da49b3f07ec6c4c08500fe020c04080891b3e36241ef813110cd36962988363233113c61ef86131b4a13c2930c69d0a461ada6e2c6651b89497e3138f40a4bb194c32e85e09a23134c7d74cf98c463dac1ad919899ef1fa41824cf399ee3444679821b19f1344610f82211a2138663298e189a63148c2844d0f89620dba3f4c08301021fa267bccf71a1e08a46984d479a06351c1148d1e98ef188c63b525b8ca60a8a92cc6230b5d48a62c39228a4af184c2908792a4ab49544c385171301495628d851f15c530ee0148495187647c428150fda1fa218a929c9bd0a2e276a928c51b0a2e26da927c433085e0ce41ee8846a49b49341059156a49b00b40a491449d271a7c0a18e9323820b8a925c625187d492628c8521130d073631283670399491e127924581ae026a885d10b13b214545e3524385da146c3c952418c2e18e291fc61718a548f610482e099e3185c678523b828642f2076c0ed238548e63a68742a46f107c61b51ab819e46aa7b6c6111ed9) (ReplayFast.packedGroup 6 0x2ca45a28a83159a2cf44cf87a10c2e3bca81aca770a2229ea53aca770f3e29d27fec51f0a2a2c827dbc6651f6d1c6e38d8e7e8f6307ec3d84ff78a363f727f6d2ad0f8d3f4e3cc90249deb1e5c3d18f8e99e30ce46784ea98cbe32ea58bc5150a422c5a753c4a9020a3a9a4c8c51313213a9e55b86608b97185c3078b428b83172c2e080fa9b6736cc6d7cea707fe0fec6d74ea79d4e10246d84db39b663af42018ea889d313a436a409f81ae027a007c00f1de93cae0078f2a9f9b003c9844f77801e4c1a6afc00f1abd3d6e007916e9e8f003c93a4e6f801e39ba799c00f25353c9600792a29e33003c9574229801e08a263bc00f18ed2ade0078ab69e0f003c95b4227801e089a770c00f239d3a9600790349d3b003c9264e0d801e3832749c00f1d25318e0078c629cef003c8f94e57801e468271cc00f22ad388e00791a89b7b003c7fb4455801e115209fc00f027d368600791709ae7003c6d04d43801e45025fac00f17e93456007915c99c7003c8a64cdd801e36f263dc00f227130f600791449683003c6a14815801e2052427c00f109d26660078ffc885b003c2164941801e3372471c00f187904d600781349167003c7a340c3801e030a456c00f1e4900b6007802c914f003c78c48939f9e1e92115c863204a0ce40dd822a900b11ec1b48065963a01944028b409117147c28e899090e3147c28b899890b7308c283479f8d4e0d0c3e086410c861e7c711480d8c4e3282405c51d06863a7432086430f3e3452402c4651dc11f0686c8fec8f43144473b40bb8176409231ec9e724be25aa12bc6d30c2e46cc31c422b9e8a30b491280e5212102ee11587a081730f7c42340b785d23f72054d1bd1eb50196594862d1689017e083801e80b71f0494c401f801e3c1c63d820b260d00763118f5e80370d4c7d64019801e041c8b5400f803a006400792c909aa4c3a007c01d00ca14dc8dc805b0032003c96482a31ee2135c32f8bf3185205ac42d4019803a0b2c00c8871003a38e400e801b00be13646b980bb016e46ec2a7801d0d8a224c05c80b70152066c29486b702c2141c00f82831165017e00e92db00be22b4725405d8732395a00dc01b114e02dc0548805097a066c085888a80b70b2c00e401b803a0b2c25b81bb003a1b14449801b001e3ddc34b86510cee065c087852b19761adc2d5860d04ae18f402e805b229d18f600e86c5101a476c40543d787aa0f5c22c84b70c7a338c34048b7863e0d1a452c1cb0c4a2292450c617241121de31184348ac314dc2b0484382160262407c7d50da64a622aec27b19c900768dc801d116d152e3098fcc803b152c00e850d114e201426492c30fae1e4440791bb0ab9203e05b80a90a52066a2b7c3f118b5152e054801d016e3a942b7854a803f02ec00f862707e115be43b856f003a02ec05b880f09be153c45091bb2476210a450c94106263b2243bc8b7003a229c2b788051e6613243eb87911922137c450805f00b6050c92e892b061a20b22b7c8051116007445388b70ade19ac82488430a6e017c02e82c511c630a442dc505237515be2b782f310b515be00e88a7116e13247dc442386161ada030c62325c1007643b82c510ee1b1c449805f00b6007421186b70c4a01847e98e80803b1b1c44980b90152017c02d800f003a0a0c68988b303a215bc35b4fd39fa617da030d1b5017602e4030805f00b6090c3188e1b21d617da79ac66d0d0921de43b88428adf018402f805b1d0216ac2b6856f07a522ce02f805b001e00746898e810b520742454c27b236d21de43b856710ee224c054806100b6065c2b4856307b20f4c19c85a7116e22a433786831e6a22ca43bc8b70d8e21dc774930e90ef484c3ea86d308b211cc43b86190c6d4c3e00d800f261d22ce43188b2a61f065c087530d8f32218a1fec3fd108d4c2e336860f19c9489604b862704a13a7630e92249baf3a746eb525d85161e3a77bc6770d2d3ba62958ee89dcb14ac2bc4d798c1e18da6b9c4d900c9250602f805b128135a628a9014995b07c46954c4385d20bac4b349e586fe35e47728ef68bcf197432986590cbe179c621925c92ab0ba4175895486ff0dfc6b48d7292d3279417689688d2717cc1af84d70d261ac43598caca5f34be431b4c798c9e194426b8c78a4730ffc3df4ca39946379a393cf7d1d9508ae393822aa0430dbc1b5862320410d262048039072a0c7c3f2923906913cae0408f2b26124ab282ec6650cce2e72047c43707fe11ac82e808e9b4719fc496cda312594c2634e8661260f125c24a802ca31b0ccc8c653058c621782981cda3123d4c063139292a5ff060c2bc4fd59faa001a97ec425186d08060d0825b04014b6605792d8a5f7426c2814ef581063bd297cc40707f6181297bc5210a3a264a97ac5f51d9542ae855851f0a3a26ba979c2ed13fd4bc6548890109862a9a977c34d09813dce7b984f8a14b03942414fe79fce42948e152ed8a3a0d0c3ba9234a5d744ec49f8b35098e2ed22f1c6530cba178a974d2e916ee188452d52e98c3e187451452e79c06196c0644f6d897a1c3a793c6650c2e4052324c6651ed90b6e396877f05b6192479352e588ca18f2968c4bb1f8d481e0089206a55717bc810516f9e3645ba954cad50a3625fa93ec60f16a549d632e829522dd48de1248f2d100148162da83af0b61)) (q (ReplayFast.packedGroup 6 0x14844b750498a3e14744b64781a4a21e045c947b1850e1ec281ac66f15453ff6289851917892fa65f4824a9fb70304001436786ce0d5c0164917a002315429b89169f830d5c146888a9513148428a8a889f23273428989a896cb14545b24f8d8c463e42685cd0b0bcd285e307861b142d378e05e82ff1bc53e2629191fa9f07147c86445b7839616da708ce1121da14445224f5b86aa496206bc24f0496035c95341e39e5a078a781d11b021d3bf630c927c9de7183c30d8a5c96532ca45b6851d17293a4e31291269c7316cc2db865b1f052d162c48b449c5f18947ad4dc3815a30da0f1c1e304c6092a6c6c0ad01821202655c1df0c61038e071848098bb30ac8a54c358a2a14845b34a7594ea001a5f4d0ad04992d1e1b18cab1c052d162c5888a967f3e3488d4b3da4622e0a595cb85098624ea4d5c51d13552ca628b851916a12c968328be28fff0bb43ff4b219eee142a58bc02b002e074257ccd45089a2afa566c51d17252b266e482b8958f0a2416284ed23d60aea562c4ed1e2e0742560c28920c12afe247852514ff47ec079850894fb47ac53dcc13057d29e628989b2823719ec15d82bd03be046c6c64a778d3a123c3304a7583fa3172531d05307a9266e81c9000885b005c216488b821a222a4cbc54f1327062428449918a56196c2c6921706da32ea4bec29125160b8a4b5c5110a2e2be248dd257234e26ca48bc3dd18b5241e0cc80c2830b0a4417d81852179222e082802c90e3147c28889cc90db19ec1328267239120ee0ee91929073146428b8b4e90133ddc113480381e20afa3f2c30301851e06928851f13a900ee821803b165e19ac20b875f169a285a3afc7cd1e3e1f3c7e78f8f0f021af23a4c0f3021d1cd6453801a8dd335fc7328e2910be3a52274c8711006264a115cb171322265a038c88b25ee2c4a01dc03b20861f3478f87d50da61f3c7e7879904322cbc20b86630d3e0b3430b883900e21e4c115862704ae2674904851b164e2cfc3638bf6845713a458d8521133901c659790430faa01c43138257166501c63538417165e410c3ea86d30c2e20e43eb87910f9a3c7c3e78fcf0f32086416684e9163608ac0388b3f123a132493144e98c2e19ac63a8cef204a3e3c35e8de7248218dc21d819f05ee03441fd886d04a901c620b852b2566410c3e68f1f0cd604342ff807109d242dc62744e9847a08e4272d1ed100108ae3e7876f0f322c6c59390e3101248d201dc4e520861f5436987cf1f9e1e6459784170cc6185c3c9850d032e08ac24d803b167e1ba428786271d262cea01dc6170cd631d467790250c6e379c01d84e88dd32cfc28c8b1a84572c641158b3f0a2e2c9a272c10b032e3df482187cf032e20ec2dc85ff0d4e055410c8417059a1394083873500e21d4c37487490ebe35fc3f283f9012e1efc6e147e586d211ec7758f090fca00d477e909b1e060c843c483fb1f120d1a41dc5f50c5613947884839859a20e441d92410b7631d431b825901a230d247dcbf51c71236e2618c8485b70bac179919b0a7204c416d87ee914306047e0819a900721c428d8b228da30bb4401463d85d2200a316cb2b0a722cb220bc4171669172e1798f1f0e563e6429b91f50256351220bca790c7a2b0c31685cb05e62cbc7dc84b70da21a742478525194e041419c91fb07ba43ec4238417187e4212368c6170da1201609885151c5d1b468218fa51c1e1f3c39691f509d62caa316c62d1b262b0a31ec10b0b9518b62e5810b1679172e59a863d0c5a1b445f485cb0cd63ff44028b2514ee0bcc30b8be711411fde3fb86bc9143264c90a922f25ee146c5898b230d8e2c9c7ed81fb24cd201631e862d165e185c4ca851f1c1d172e402866b0d0e1f3c3e68f1f0b96228453b82f30d79228634387cf25ba22822e5cb251336172c90448a1914225aa402cac9158225f430b851f21f118f625f863d0c5a236c58f861721f2145c96e819714f918f63168ac91582241c53186730c2e314c28b8197158d18b6316863d159a0bac4cf463d8c5a2cf431e82eb132640d496e463d95922b044be8ffd0f3e0bb43438abf13f61f543138257159518b6368863d159a12fc1748a1915060bcc3398b45165218b45418673168a13944028627168e1af43d0c2570fe518b635386a50d8e3f6c3168c8f0fde1af231ec6d10f42412446d86870f9e1e6417492dd02aa1a7453a89e70c7a1b1c1158a8091b74b7453f47a195922b044838a630cde1a9c34387c10f9e2afc3cc81971596087411589fa8da31b443d08a83159a267c17982eb1de51e8656286d10f422fa453d907f11f6246c46d8b211326185c0988e2e91b7130c17987a10c2e1f2439591f5122e04c446d491b964a130c48d48fb8da22b1447d8a7aa0ff2b2459cc6171c1d29ee3d08a7b0cde41fc629868705e61f3c39691f50c2e2ce283fd23f15912b163688ac51ffa0bac4c990358986236a7fecac1120f130c4834ac58da22cf496e86d1167a19bc3408ac50f9d2cf653182eb12d529ee5f48a7f206a41fa368c6d115062b3459e82f3195e1fbc824928716511b4682187cf1ffa29ec47d86d1098645e247dca77098623ea53dca7b05e62b163b78ac11f8e2b127fecffd2093065c7be4ffda0861f3478f87cf14f619bc35e4a7b8ede29dc7e38a7a9673422459c47a18f423ff44c94ef397d2) (q (ReplayFast.packedGroup 6 0x4432601c4b11fb1168634f828b1ee216848d84ab3a3e6036c5598c0300d224f25bac0fd09b92d0e7ec81cb242d2ace3e48f1f0fb22acc5ee8eef160d1c16233806923121c14094494b88ce118c5b740fd8d8a0b2c07e86918d2e19dc8ca448985961b1434b86770ca23d9c2958cbb25961ada0afc9df23b6278207ec4d5170e0b2c07e815f09aa44e43488bb90d8a252c4528695221a04248f9864f24b6073c0878f810b5e1ad42b390d30911252e07e82cb02be135489c869117721b142b6856701b6064c09990050d6e443408491f30b5232c4151865f0a0a1226634848917551a462c990e30bf20da4757415f89aa0b2c296815f0c4630fc3158cc082bf1b1416585f90d2a194c837906481fb13545c382cb05ba17b426a80fd2272057c4a58b751686118c03483a882bf0b2c16e80fd21c617b426a83690ae61a445af8463166503f616582dd0bda2ee430b852d0cce0b2c16e85ed09aa4bdc362856701b6064c0998f5920ca197c14580fd23e614140af8af5154a20145d5415f933a057c4e852f7859613b41448679247e401c7bd92b901ee03c40998ac1057e19842e29176824f049c94c47578afa4bb21d4c33d07521d5c2535141a18e1a0a7fecb570a2a268a5b3cffd16ce143c5b649cb8a32144c29089ca92371a9c48d914113414bce4ac852114354b9e97385210a262572973c9570a2a287a569cad30a42144c4c24ad395a614544bf52e18052052a89fc7991f9e218c89f8de690e321c45c68515136d435e5c1851f13853b862479173064e14224d3c5150a26269a66dc2911876338a544ccdb156e383241ec6a3107a41141ee90d6827f48944128f451e4606a4041804f064e3b8409f8141210125b6544896d0a2625ca8d9c44b085127c64f5851713e127668d985170a3e2762926d24d0a3a145c5b74eef85e63bba40ec7990ede20728d0c08300fe093a48dc61312351e568d087950a222f0a961c0af254d4ade5e1851513a94abe05685da9443147451052a3819e01aa037c06f01ba0942567c519159d4a6e0e58da71fb20a8c1a883611a29253e22583d28e6715fc2ca894f0e650a5e14b820b25170b9c0c392aca41f188c80b920ea50f205482a5173891e45cc6a2527d8c1e383a93ac00d15c545366d292e7229a380a5d2c9c10a2a2e9205cc343017149c61af8c04a4cb0ce4932526f8c460d5426052679a2a0a8a932c4871a41497e84481c30031042695c828b1ee243fc0e78748820704240818c62a4bb3efc8f68c4e9ae73d146b98f22a4af146c87c5251808a1d22926cb530a322e5a8e7d1cf13bd490659f810e96172c2c3e08adaa32b18ac7664da19b4e18946d048dd8a3e23726d0c1071b4142de30a92429e33229c1058f50968b03246d28b44934b42dc4d24c05820a043478c486d9b4e18948ca8f1b1115204e0638c0484c7098c436403b8cfe00ea00fc813003d017e409805e901712ec4054c77804631da16ac60f05a931e62f98c789877149c61d4f5b8b123d6a82ec66320b9479e30b91e69cef2fd473b523f851249c2827c60f209d301601c8c0498ef005463b44f18a2613c212ecb2b177d068e12e81a2a3bb185c8ee440d8c42103278ccda71e313a768a18e9c9a87350c844523d9d5e3ae41ca8ec4a4630bb451a5217809a2fca4c0c98105d64bca4c0c98105d225628f9d1f305da0ba44c651fb85d625428f9ca0b05d625928eacadf098624228e7c9ad0f8226ea19fc341067e2d228e6c47b1bf12be655f83f1017e32c457c51c9925a3b2a8dec04d06e146ee82182570fa9337e0868cdea37345c469051b58672218a8d9cb970a3626ea5bfc9b10a2a2dfa8d4c50f0a3627328d3ca950a2e2aba889ca4f0a2e28c2870d0e122252b86570850f15c546863ca8b92a227444c5cb519b8f721fbc8ea8638a2f34bc487c5133a222274428989aca22314542908b68920343e47ee866f226613244805061a22241842908b6ea2e30d3c445516f896a45ae248888aa2bb038c09c83d498db1a9c63650b593aa0bb45274a07a16a26241768a06a16b0ba417589609f4728c417689b691eb42d433048e591ca0bb447a4a15942a298a5d7cfa3175d455e5d7851b1385453e4e1852116b5453608284911165452e2698ca71952123c8548abf069e0fc28a2c60d17ee36fa7c8c1cf22d9179e2f383831a292d967c8852116c9237628e88dc96d7149c31384330852025404983e917ea3a7247fcb6b0976132447f4b478c462d1a53ccd7114f214848a0c5151695275e8a085170a3e275a8a0cb950a3626e285bc50f134d26ae85b9265135544e689c89bb0a3a26b289cc51f0a422d4a53ccd7114f2268a893c2eb1009445e91e80c2a1f744245d7413d9bfe313c09e91cd018543b61ec83db07060dc2875c3f10a1540d6336903496d7240c2618a92959b2ea429c8bb0907320e45668b6aa19327741768a56a16f49944dc498b8896445a4b1c98b12c60bac504498b85da0ba44c54ab1956212ec54b5079829241e27f6cf7105163fb2856c029002e043a542ca851516147454950919566145c54c4a858a32145c54250898546041c68a497592ea146c2908a8a9f073e0c549851b12dd42161768a009b0f361c47e5065a0ca0a8a83fc4c313690bfe05e821105fd4196950926e85ff0bfc627497592da14644ba5061a2222762824d049150a) (ReplayFast.packedGroup 6 0x40142d4810d09520a7405085c707420c4c2b38837112e0f7423183df18b6350413d8a4c906f0c4c41b81f9112e315483a888e912f249c51480691a8d20de189883708c63be46bd83991dcd20de4938a2900d233ca3bac52b0b4e30fc258871c8bdb0ea42f681368d2b15cc25a46918ae6465a2f6c8cd026617042b98eca8b831b1c29586b70bfe15cc34a4137919a0ea43638137106e1224263cec51aaa0e8c7574489864a000c22884b11dc904de1d486c70a56233409986b70bfa17fc43b90050b4e04dc39d85c9021a3b1c0508daf16c104de44b8137201e353a1d4c3a908a72ed4263893e8753138c24488cd0e3a22c42e085c507123c4422985d90751171662e8f108b83138c45885ff0b0e17142d085c08b8b0a8406445c188f63c54785448989c6465476585ff119a35442448eb50b923b32244c39d07323b04755836308f50ea614e92ba857f10745fb40fd85961b1407e84b71f3e4b2434b8f670c0219443268677091218ac46683a9119a17e42d58e0308f623741d040fd8d8a0b2c2e080fd0d22170415f85a1985642340cd42bf8b820b2c36282bf06364a44070819b02fa35143168ed0857f0b2c15f86c5059618ac3078cbf165a265428d8b3123363b4c80a86890bf2168456145c18596135465b848881fb1b1416585c125921a5c7b386510ca6193c07e86aa8b831b1416587750cee233409985c106363dd407090a5033602c405e908d02fe0d041418ac12442423c39d8c39095e09047ac8db316b2119c76345c185961dd415fc67705ba23340998ea70bda235c45084ed1e2e0a24181842d18260afc0e184a9020a17047b780030b8a06ca3bac6c505961dd418d8f7501c242941c7819b00e602f41418c030bf220de6aa8ec5073a3ae23bac62b05961dd47b8929f096220dc46ecf75071d1dd63ba88a091af0b2c46b8ab31141235e2768289060629f23bac2cb09da0a2433c830106063c7453d47058cba0cda1a0c58d0b1e222a19ec7050d8e0cf425b84bf1f3e0b2c30086970cee18ac4668341075337746ab812512290d065ba8d56867b1c1419e8b350e0a0cf43078775058a0d0449f8b890cce2724553851f00d248bc1d48af716c21a7c43b48b18c5617f4788434186822e223bac60f0e0a0cf42708cb7232a3e2c5a188770b0e04247668c2b00e635443ba889ba47e19ec88d4775a15632d403488e7120a48bc488434193920d045dd433d85960cf42b6c2dd06d718ac769433d867a0b2c363836b0bda23340998b1f165e26542bf851f043a4bb45088f2f16290dae1658eef0c563b3466085f9119a4ae46ab81e51ca215b465085a9067f07b470e433d85960cf416e8f67044a18ac326865305464a7c025810f00520e3441b836b10ee343a19ec6c705960cf433b85ed0d2e2334099833f05163dc4832804b021e03cc173823d05850cfe1658eef0d8e0cfc19e85ed0cce183c3ba919b0f3222c457890d7154248bc4e147758ce641641a08970867b0cfc1658eef0bf24ae45a181e502120664039813310ee0cf47f68774867b199c30788dd067a23849178908867b199c46b88fd067a23a219fc2cb1dde1b1c83785ed119a04cc494833f1e5e41941459144867f0da45c1833f1135451656f8b831456438e13d81bf017541be2fc8b4302122a4456f8b85203f0bcc323477592e21dd45434fed80d23fb469181d913893fb603483a91a4607645ae477580d20ea21a0c51f06821dd44584eefa5ee3e82382cb8b1dde0b2c59a8b89127e1c145da4eef9dde2cd477784dd17163dd482b8ec108ce2ed27bdc6271a313bbe5c584dd0d8a1a422fac5f51da53aa60fd8a369967147c28889d296eb0e941cf8eb11cc63aea09bc137072a352258dc0c1203d2b1690881b28d73103c35c494b9ee20a2c9568ac51fd91fd61af85ef05424592207cbc105964b6c362840f096e4b247b385f30d2e19345de81bb0fea45144a547f58ca62e1c83287f5176641bc6df894ba3b62ee2207c2cb25b6465416592db09b2135c97b86c50596252c18d80e1033605f46ff8bbd081e2a941798af492974bdc1788bbd081f191c552433d88c60cf420746b98d72252c5e04ac5847a0b9a4a5c4b705961b147b392c90d2e412c3268677091217e434b810d0cee19442d485ab0396380c94f8fe508f60284463cf75071e0fcc1d08db316351ae606d8bc08753147c23183a88d2b16a42d38ea90545111e60185fe81b71b1416580db0d21057e7ba905681fb16ac701929f2399036e59982cb0d8a2dd407e815f09da3c5c1448679200e3dec2548105095e04cc0d586b70b522b1411e85f919922a2406d88c682bf0b2c3628b7501fa1ae416e86950c9a194c65982a3037612bc35b894b02be3bbc223851b17653bbe35b8243253e1f667128e80888f0b2c07e86c50d2a194c1518b750962193425786b7129604340828cb305ba1f6431487c71bc6053422381d100560e3491e44478826111c62d494b8c4611ec4a58ec48fb30b2c07e91f30fb22eca659d145180631a235cc6b90d122dd42fc8cb30d3e3a9e3f4828b021a3a9a659c0fd17662dd416580fd01b7119c9488f7501b6415c7618d4f185235140348d6695670a2c7b887c71bc604143f6814c8fb33dd482b846719661f6235cc68905961b145ba80fd0bda168460180db026631a4559850d0d724182634c60d17ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x412c34387cf0ede07864ec8339094e2e1a055c0112096036c8c181e101b60044825871d015617fc0e588770d7204268869139209643e452082ed138d02ae0f086c701b60044825871d05961a5c32886530c9e19dc355804b021e072c2d485ab021200a461f8f4d071a148c1d080aa83c3004482580db03c2460a1b4c2cb1ecd0cf68f990f883c300440f080db166617fc2d581cf021e00a44b841e181b6004416586c50d2e1944329864f0cee1aac025810f01e62d0c2d485ab00523dd40af92911f9649e495a850b118d036e00884b701b61382055cb3b133a2c9c3878aca80e33ef47df831a8023233400840499dd635fc8cb83a31ffe3c22008c07125720cf433f84bf09c2004438e80ab09da17141b780ab067a19fc27084bf002201c495c84ed0b8a485c0248ac306d207822e2d16503ca39921b7c87723490da62e28389064a447c788407191d6004419e867f09c212fc38e836f09da00ec0388369086a14b420e85de91fb07c470b436f91d61b1c19e867f09c212fc38e8071009e0da41b78f2f129901c619e867f09c212fc0088eeb1afe01c447e803a80e30b1403848eb867a19fc25f84e1002235fc05584ed007619ac4758eeb11fb465c1d18f09215a2bb2475c6810f9e1dbc19c90fd0f02129c5c1489b9afe3bac1d1815f1e11223e1d18aed1e1102ae150807180220cf433f84bf09c23b2a008c33d240219fc27084bf0e3a02ac43b86c711fa00442fe92b900e20a2c8d290171aca1ad46f88211018211fc29b8d3280e30cf433f84bf00220b1490084e10e3a02ac43b88fd0bfa161c95c8955042a443433f84bf0cd61a043ea86d30f9e138418992231b2a226c353807120924bcc904888f25ba25fa44dc67f097e13846ca86810fae1c0c3e8889b11d601a409448eb91aa4a744754955a0aa18946b1919c81570044184833d240219fc2fe88fd01564ae458f8211189e3dd418984bf03c218c434387d113f619fc0af84bf09c2198c80b920f0742183485792230e7625546ca8c6b1b0201a44764ac3851643fc026874893f71a1c3e7876f06720b144fd86a3094e35da4fdc6870672198c4fd8f8325ba49524fdc7cf0ede1f44253895491eb0a7447a495593021cda482c2f11f7102ae2c3905500930ce4312833d0cfe138425f871d0156108c5ff8e930496012464e89050e9237fa482c67f097e1a1c3e7876f0cd64ae410b80bd0182153c61185072046129c4d8860f253a2b7a055c62511d24ae4055804d021e00a40798f81187a10941838e9281574674024842525fa32747c0853501564b640a58b2091fb0a84008489b8cc61cdc274c9551585078633f84bf0d0e1f3c33184e9142e1e4c4aa8b4d13f5004619e92010cfe17f42c384e1097e1c745a1889b021207841518bf30022197c329828f002e013480b920f0d621ad447e92ff0332472c64691670a12241494a8b1b00062b1247ec2a30ca6197c38e88fd252a13f441641e1867a480433f85fd0b0e138425f871d11362cb40f086c706363efc33f84e1097e20b20f0cb2d067a480495c867f0bfa161c27084bf0e3a226c58f81e110592c7e0568b1e965b0cf49008b430cfe138425f80e117f63b3258fc0bd0335178e17588ea870f178c70c83870c612ace060826722a129f62c685e521960cda53dc1d1050600ac0578c2b22a125c67ba815f00060e82494c289124f19ec15d8303051219ec53d4905a09a0a0a47ec0e1036742c40cd40118546194c32c865f0b0e2fcc5a18011002e01345768c99241e1ac4072831b1cde06ca3bac5cd065f0cbc7b792ba871f0e3c69443a9994640921c7cd25072a349a02ec05d07460e7472a405d80ba396a160ccfb19fe0e5467e421b87460e646f24137867a03f41d486c70a560e3c25b8137058a233410d8cbb0cae124415086b70eea38e41608aed11af34dc80142c1991a062c1604775896e0a840868cbb0922196c32888cd058a17f42ff8d65241e33543488aed01ca47dc34a8a4319e6395c9144695896e0e941cf8c3303e2387a348ccbb0cb6195c32888cd11620e8210dc4b7058a14ac46685c10bbe03641508313100247b4124821b1485177e6468bed0711170629586c70bfe0d8c2d38c3f1fca443c46b4137896e0ea44668137026617042ef8cbb09222bb42f6cd371aa9177e4668d2d203a35521c7c33d01fa0ea436385ed058a233424486950eea019c47482a1053a23f479791f721460e3c34884452576388c2ef8800871f0e3c91b84491cfa4a5a47ec7750d2a23a4082852b021a3ccc14e86c7119a019c35b862908de0e3c34892bb0bb2177c94b438f871e1a42474c2c50fd221723bac695119a0a843ba836310da039425888379afe38a474a47758a56233436380670d6e107431484b103324a0c2248f108d2b233416285fd0bfe1dd41508c05241e47dc6e980e50d2a194424884a91486365472b8aed24511a56295869481cb03946104489867a03f41d4852b0bda233416286c7106e122403389e50d6e0a8414e88dd22ca279439d82c091cf18a4882842a8583064c18982c10856139631484e50491237616286c717de4a94772867d236112263638489119a12c41c448378bda17f42ff858707521dd441b873b0b9a22c446bc309000d22c6295829d23624aec44bc451191920de41b870b0e0e0e543844837874214ac36386b710ee) (ReplayFast.packedGroup 6 0x15cc02440e98022012426a80c90d8e14ac7e581050ae605b4300856b038e16a403892b3187e3f948bf822302a2311c37687070e161bbc37881190dea1bec44585671fe200e4065875101d2096c0d0831d0d9505b62ff85930b5217f461f85b912521c1c38586ef06921744384404980220124151828d019213b47b88223111605b425883251f820d4c964841708f64b520b6c04902da4b2400892eb0546197c7d6847b096a1ad432e85b51ee213b440b436da02e0da67758d7f07463c2207ecc191a1103562a383a110dd01260b6801101fa035406485fd0092398c1b681c7168e0d5c23d888b071237ac3f4836e82bf0da447340d5802205b442a92eb019203540af85ad038e16ac1ab83630836222c05a8deb0fd2000c1c4836e82bf21547c540d581aa05b40648011021a041414f8387038e161c0af85af1f0a1ab42ea415f82da032406a8387038e0044086829f10aa057c1e592eb10590f2e2c38ca70ba2173c1d092eb0e3a198445387e91b4a0dba1c3c011021a21542ff80a51d0103560b68855019200447a480d5009e09fc187c1c705030d5c445427f8bfe0744052802b156629ea06ac01101923d241a0901302da21546538281021a0354072827f038e229c7c2428182da004406488552026043406a8ca701ca09fc0e3829f020a0a041d092eb118d0a0639d81fd0ee909fe2ff81d1014a0c3c4f2802b1fb629ea06acca70a623eb4328865b0922421c31185ff014a4482064c01101aa13b41518659051a03240f2827f0d8e14ac80285f91c3509fe151828d09da3dc4182888b04fe4b242fe88a50092105c731835308f60e2213fcc0309c617e441340c98022035408682a3051a19647b884ed01921b1c2958f2f200a0a0426a8447036a09fc16ecf9d049109fe32e865304fe217c1c391208193004406a810d0546032435a86250c4e05b4140c65f09da4b2425a85ff240e342a0b6c4e301fb19fc00880fd0d710326151828d0ca6196432f8f71233a03241258b1f24e50326151828d021a01fc445865d0cb213b413f828110be49140b68387019220342ff40d580220b7406a81cb0bf2019c6618243252a3eec74043698e76279216ec0d50386072c00885f906d2021444583270092138c16e900704861f621b4c0d5039617e41e5845306d21186975862b1e21114e00884e305ba401c94a81812522228462d894a80930da402442dd89c60b743268224879700440e580d50bf2090c0fe82dd06d20db697592f48093329c187845300910c3e975862d0a8e3c3a16ec8eb09c5035600880d50e760b740e481c3010a222c0148327114e32ec26a86c7088e019c661822704864a54038918704e629f216ec0d50022070c042888b064e0c3c80982dc861f00440e181c9010a222c19388a706da0c3c356929503021ad444d436d994e3eb47ba83f285bb0a0413f82430386072404288a706821cec0e5829f1116432c16e847b06da1aac2f085e50cf63ef21b6c3dd09c612bc3628ca11fca1cf4383870b08c20e54316872485bb14c48a340d585ba07240e181cb0022035426386ad0d62189c94a920707960db44538227064a01c42d084b110aa17fc2f28e6f04e640dc77245a185ba035426386b100221ab40e481cb0c4e0f2c0e19207114e089c03885a110aa17fc74045a185ba035426386270d62004435681c903960f2c0e19207114e089c038836d064a0d0427185a1211d131e0e18011098e1b1c661831b1fd201fc6b183531115131e0e181cb00220c3c42a85ff0836019c42a81c90386072c14f84c719be0db433d83250712238e01d8b34898f12cc4b840d585ba07240e181cb0022035435686b50c4e4a540c0889b020a0a7c2638edd197626442ff85d58ca21244453832f1ede02cc98244c780224a540c086ad09aa159c2b985ff18b6252c254829f0baa131c20b45d592521754769489b8392070c0cd80a70682229c14f84b50cc219dc27140d585ba070c008889b0d8e14ac661831b2566195c7f480d504d632ec5f485730851226e16e81c903860044187889b00fe229c7d68f9c9137072c42a85ff00ce0a7c08281c90386093404188a7151247b474048558d8a3bda187c01109c61b1433b831b163e3dd40c088e3049a3fa4753826a85bb070c00882432026253416e80671986138c44d841b048608d40e481cb09660a7c187842f189e337c1b6867b064a215220dc47b083625c61a98f6b1115226e00882dd09c6404c4aa847b1b662c5444d8453a276114a4aac531086125360088243039617fc36286770d2e07f4475c4af1941122624486b8918f151c43741259c9604946e548979b523a2c1a48e8e90eb173c38748739c8a0e74724486f8c5a3b2242ac389082d209e165925b0449205e6fc84168e1f1c3c7fd8d1b03de384a387ce3d195a38022e2c04d1e05138600188971ee90e3e71f8e9084430884695436f90ea21bc42a8827102e367c43942219cb20e8c73041e19efa37e2084cdfb1b32088471840db9d0607bc6ab40ab9d3e37641538e4c80232334008405d80ba0e3a008c01101b6412c05584ed25721ba400880db01564b24276904b0e3a17fc35c836f03c221dc08441e1a0961a1c3e7876f13b207844e390170c1a2904176890086df036c05592c90bfe17f42c3801120961c7482a836f01b602ac96485ff0bfa161c82a80110d72)) (q (ReplayFast.packedGroup 6 0x162c2fe80110b6a1ab48d885cf037207e41628d650006005425485cd0cd2171c5a28cd50b72164c0138313142e088c07e84e3096e159c0c98c5b255a04da07ec4b704461a043e78fcf1666285c1ee81210b06182a064c2ed1c1d000e02482a10022012407382cb000612cc25880fd02be0324534841d00ce10d45ff92eb106d0326001815f08b203f400880e7096212ac1468f1b06c6162c2d880e5221a032435686610cd220dc26591b704f623c20afc0fd002201240738003096212cc255828d0596177c1c492eb1cc61c742eb8e6481fb004402480e7000612c425984ab059617fc2fe85a702324bac07e41198596170207ec28d004e0054474871d168201765ff88748007039c01580490596004402e800301424bac46b852b15da13841c440a19dd6465c4478d7e8007017402482cb01ce23a40338011051a138c254816d000602843138067002a009c799857313ca057c12d400380ba0124165806709c6000c050c57306d5000e02e804901ce005447480271e66019c008816d0c1a12a425b828d000606bc2eb89e506fe428c314824906da0322001c0e7051a0174033858f005605b40dc88010472098414180e5015e000c4f2405d81ce005402482cb058a00442ff85fd1aca2d1405080c900ba03f40d785d123ca0e8407281190d2a132c67988f08233360461981f11c5503f602482cb202e1ad4008805d096a039c01585ff168a17f46b2859d051a06e407e8aed00061a4406080af05064bac38740fd8ca20e842f591f71cad017602482cb0bfe00445a280e7002a17f46b280a1202e1ab42dc859d0b260a3427184a92362171c2e785cd062615cc02e80fd00a204640f7839d1d1103f602e82c11a3e07ac6a08d3d069234fa073c0e701fa086a13fc91308ca246210dc011009223a416582c5020a0d9c47140fd80920a84008810d04fe004402488e9020a039c07e821b00ce0b14016832506a60e2406c847b09660c4c2728c3e84ff004425880e68437004402480e711d20a0207ec8e905960a042ff40e7809223a416582c5002203f408280e70612238c07380490596004447480fd00ce0b1413f81e522d6086c7d6816d096e138c306836b01921164400836d84ea385a10dc0e700920b2c00888e901fa019c162827f03ca45ac10d84e306d647dc1b68ea5252d0db60f2880086d70124008829d059623744f24309821a3cca13fc011009223a407e916b01ce0b14165916500ce238c184829d1f5a138c13f8011009223a416282cb01fa039c8b288e30612019c8b5810d1f5a12dc064816d0c4e183413a815f08b2385a184c04906260c22187c5210da1086e00884b50d6a086a184c049002223a48b580e700920b2c07e806700220a7410d86b5096a138c033827f8ae6279412dc5d71001086e02482cb002205b465d92eb08f60db20b6c0490596004427184af187d039e00880fd020a012447482cb058a17fc2fe90170b262d146b2859d0c1a1ab435a810d053a222c453877501420c742e386610cd2173c0738313096a16e4090c2230356138c25b81210612159c0c9821b02d9088e50c8b1d133e09ec0448dac84370c2424d8681026e1f3c3e687d7185205347e78f1f0e060b840fc821b0252245c48e421b806a0d2c3a1874d06f601420d5ca8313ce12e4540416d82da34946ac82a71a0d05b60b681ab1b9e07bc6e641ab854e37f40f88e3682db05b472941379256351411584e918a5039e02482cb0bfa004447485ff01fa405c35a829d0d5a167408688a70cc2173c33484b509c612dc08287750b8e2d146b280a1058a048406486810fae1c0c2b9805d01ce0c4c18481ab02320b0409b8129054e361a0d5c3090242039c6b5816d054e01a40f781ed1b0e363a0b6c1ef1d0904de6ad83951ab904661cc805081fb0a8402440c9826e1ae2024c8cd0091013e23384631245012602784ed002203240d082a301fa3f04024852b0cb230fc146888b06a618a207ec04f023203f468941198192012402784ed00220a8c32f8cbb0ae6135432e86590a56090408c85b304b504660648049009e3dc40cc828304ce030400882a30cbe32ec2b38c291a8a1964120857309aa17fc5a283f302322c546d78ec68233012402780110546197c65d86590ae609d425b852b187e1834891848881fb012402782a30cbe196432984ed0d8e488427e831a81d321cc69140e79bc2086c07e404f8192004407380e903420c3c06480e900220124073804f09621b1c03881d1053e12ac0d686ab258e019c0d5867d04fe3a02074c0e70022012429580e90b5616b40338c3e81d30044064804901ce12c43638f9f02d9039e0088049019204147e580e91976124407381a1116604620d0c7e90445046665d84910ca2196c36386970a56195c61f80e7183e01c4890838d021a07446b0825b0c52008c23b846f11f617b420b40e78d8e32ec32884910cb6195c653852b053e041408680fb01ce069c1818f6f0aa211fc43b81d081d3046400881a101d2012429584a909aa03243638fcb053e01c412d81c706d6019c61f85a322490dae06480490d8e0044295825b0b0e16bc35686611da617641b590cb04ce09cc18d436b866e222c7a48e8084b7019c61f862908561cec4f288e2834303a400880490952032414f81a106d6161c66c86ad0b5d068626a816da3d624a431585f48233) (ReplayFast.packedGroup 6 0x2b7458881d907be022471d809f1b3516862c081268b3f4434857892d206a1a043ea87a918a6258c8f985810b7e0764985827b13d9160e2c087b08ad702245bd433d94f240d419e85678ace478219ed10d206a1a043ea86d30f521f3c3b7833d18a626044b18f5314263f1c4f745678c3602dc8ea44ffa3524ada27ed03509f90dae87a836b21e5016e02d926289fb1a043ea86d319ca18dc13d84fd08ca287227eca05253a257a274cf0711e9130631387e9189e3a74935820919ba1302272c60f0eb910c66f7843089c7439c25244e18c36199c3e487a3177e2bdc9588bc0865f0cbc5e543498cce0d2464b44d5a1ce3252263caf91bde2afa25dd2b906f512ce3338b88893325ec5568abd01120f7c6e0427f9452297c51b875714b5013e027827e8913421c022927f013210a4057907288ff44e46b887cf0fa2246a23bc329093111be022810e88cf043439a888a88c714dc759436781ee148c1b3446189be4722229c3c70969111e83191ad1989107632081aa883749fc21444178c6e116489f438f871e147c28a8a2c87cf253c21443cb95be12ec57743a18cda19bc558439d891e14940858a7e87332434572868515f50e3e4ac851112b90e2628b8b02870f1474571437fa14e2df21bdd0ff04224ab21b7c35923a5084605e8211030d0db61a1906b24690dae8628b6686d3025c1a6930086cf434c8b38a7e86c704340dc43538a22147c4df434997463aa4575432f964a2f8c3d68bd686232ca4926883d21a90b06328864f066d0aa632f870485031a747f0425d8ce61af415487f0845708ac30e861f1435096e923824a845728c43108b4e844732cc5c885151379088641a81fb10d506de57b81b71485086e43f87ea83c3186430b8b768373229c8dc41af8a362d8a0d5c665212505b653082ed13c505ae61d85271b1600b2073c25d01cd057e3398fd6826f030c456838507b104862618b48823345d428240fd93720bb451940e797a63f1c5d040e589922d6206ac2ed05d22362050ca07043a47ca048cc431a76263a034cdd51d360a9c7244065853a318c330405d8f8e378c956403b896a1ad42da400f919a000c0cb8003001e042c26e400f8006003c16586c51ece4b2434b864d007616a4024c16b194100ee00782cb10aa17e47b3400f800601241508003021612fc007803b18ee13b43744049821600ec25f8eca8077003c0018049032e00ec29985ff0b560d5467c908880770124001819708f64bac01d8915009e3b0201dc0490006003c2ff85ab0216458c2768f710b4e065c975871d02d63e746078e93042a365450892eb0075012600185ff021612fc38e8049062e15c2024c00f0bfe169c001810b097e1c742d585fd00920c54083829d10ea304201dc0690e1e47946c0400f8076000c08584bf1d96003c01d800311d20a842d980198b16162400c403b8006042c25f800f007613b42d485fd0092372433d83111581012638e8ccb000500ee001810b0076065c7be800f00923f640d08d4300ca1ac402e8c2f09821cec06a40658006042c0cb8f7d0e3a003c2b8805d80ba000c085803b032e01247be8eab1d823e746da84091629017600180490076042c0cb81e0809330c4001810b032e3df438e800f0ae2003c2fe85870006042c0cb8f7d0e3a012402e90050d6e16a400181971efa17f438e8b3500ca173c189870e80cb2c648fc86810f9e1dbc47a8b2316261a2c507405d8d6a232a024c00f0bfa161c001810b0076065c7be871d074217442e68049200a1adc00685a90202041c14e92bb065e030410981b88093042c7be85fd0742174411085cd0b921c7435a901703960a6c95d80c1015e0a0c6c081ef071d00ee001819708f6003c31188cb000611ec311853319f2350c02e801182d210c2007c5ff0006042c02486c71efa01941b480111efa105c01d800f1e8a0032032c003021601243638f7d0bfe1ac43598065232e238c162872680cb11ec39d844508620244241405d88f60f9c82b40498006065c0248003021612fc86e85ff00ba0da420b806509d9017602e80658bfe000c02490dd021612fc38e85331eb22c5c050841708c20b148f5892880bb0124001810b097e17fc86e84ed082e465c22290a5106d012600181970006042c25f847b0bfe0da4007803b00230b14765400f88f60192001c8cd001e000c02482c501ce0b2c4718f1b16662cd425c8a10801f003c073828d00920b2c00885ff0bfa071c2d3859f095612cc258811925d61c7402e8660801f000c0738049001e0a8402482c5004e005447482cb1e66238a007c0030022012416280e7051a00ac16585ff0bfa071c6b28b450b1616d450b86b501fa329c25a822b0ca20394007927723ee1d6c09b81af05ce2cd48fc8120801f0124165801125d617fc2c581c70b6a1ad425a8651168a329c11586b10d5a17f46b28a17002a335414682c511623b9497f84ff06260664495800f23ca06ac111866f024313a47ee40e581ce012416585ff0b16071c2da86b5002203f425a865100562d1416280030bfa359450b801519aa0a34090845924ee47dc0728137035e47947158d951b0223f450c41378372395c2f5412181ce012416585ff038e03f42c582c50bfa005466a8593062616e438785d123ca38ac6c081f1112e3a42007c1b9001e17aa07ec0e7051a012416585ff038e))) (q (q (ReplayFast.packedGroup 6 0x27a2033c5390909000e04f806701ce000c57b828520ba42ac55382f3036d039e033809f00060a3432f800f23724ba404880e70cca2eea073d0f50f922bdc16d85cb154d019e04f8067215621fc0488003051a003c2f391290d720854315834915ee1f0c3d580e705e61faa073c9f925622aea033c0670005027e04f80e70435057e6c989e881cf000c04f800f0cbe0a348dc840f07ae33443358fdd1b2625d204fc003051e197c00785e700ce167c0e9910d067a3e241ee8e0f0e0e258c2f691f280cf1974147828d001e20542d9865f00760d8c44583b91eea0cdc9488c291a8a0fca001c00300ce057c1b99129001e03dc07990ab0122027c95585ef0d6a45944798339171212cc26a409fa1560244014802703ca027c1b380e682bf019c00180f301ee057c10dc21b04fd057e007866b045e4aac2f7910d0d6a4594479833914f23f744c0856718d9019e082800380ce057c1ab810f00060dce974905d2156024439b879b17120dcc8f08bbb0b4218ba1b9c3730b422eea001d16d00050d5e0af8067021e0d5c0078f91043719ac10d90af0d8e18a49304357821e003c7c8827f94f219ac10dccd11c1e260450386830f9e20741a1827f1242048494e89a282bf019c0af821b09322bdc9748091073a0f741ab90f51392290c55385cb0ec61f243328bdb081a2dda24cc06702be086c6688357081e0f5c48089750b961f34909440f8cc6173c34387cf0fa2103c24c8f7f1401126620788d912a625fc5ef85a2881f492495443578d8e170210dc21b0bde000a10dd16506ae2be20afc15f043602449748af705b727245dd8665154e20145d6421b82be086c16d827f07af0bac174895a85b733443358e0f12da4b9c5b28ad30d061f3c391872d23ea3e940df827b09d6160c119421b84361c1c179827fa10a260a10dccd11c1e25b41798ad282bf019c00787f50545019e33e806702be043c01f92b9042a0794007910d0c5608bc04890ab081e0d243e4821b0e562bdc13f82d703f640ec4fc427f9c66382c0f68d38845f443433581d30e6a3f720e9c9ab05aa44e20afc69d098d02864e48af705b62a9a033c15f00ce33441b5800f03a60284480822f081d074e52185cd09f9057e033867d02be0434631800f06be16d435686610b4e229c7a88b1f0425019e0e9800f09324ae408790ad03ca00fc0268a790bee1f8c25b827f0bee019c668867d0cd6200413a820318fa0f5a24cc1d320a614ac2fb8067125d074e0e9815fa57242b40f2809f87ea003c19e910d081e057c5c484b3013d074e363800f093204341af84d306c6318c7da91370b6a31a40e981e7017a03042a88efb08b21f6400787b1081e057c5df85810b7e1e9c3dd8d788933126495c82148933003c0fc9223021a0d7c1b18c630b6a00ac306808b04260fd405e80c10aa23bec22c84990fb3024439ac7070e6a47ca24cc00f0f62103c5df91490f5e1e9c7a989f909322a3a3d8c66b1fba22a497345db84963cb4387436ba1e60dac0df92e681af189495c87b101ae098613582610bb51ec695c8e930f624a9c13592ae8f63092c1248625008a49022fec19d208209222d8c6230bfa16c22e6c5cd14851e8e05f83f08e2b0674036824c84031c5410045df928e25142ef89028f3f01447f78d2689833a741a684c08bfb40a42fe422d84f608b23bac61b0ab91d6e77a9024842343fc108875a8ebb146428b8a1a8c5b40d449686810faa1b4c31682e9147629043ae929913d11d7631682e90bbe1d5e94c8a248e0b1c143a887570bbe28243458ad88eaf282c3458ada8ea32c142ef8b068e8739fc47c470d8e1a2aba39ecb950f822db2393cad725322c0a386ca930f822a2a385ca350bbe27aa2ecc5d915cd02de05b8a348bb32ba42ef8a6687430e8487c44e1a53617f445243a187423f72043c5d9010e1384811868721f21f3c3ea82eb0ede1ea43858fc7139e177c4b9470b93723d4c4b744e1a0461a1c87c87cf05d61dbc27040878c1e408c34387cf0ede021c270c9bb1f8e2742043c6230ede1c3435284e10396021c8ce45d98e16176447f85df1b2d176638587270d0e1f3c3ea876f0f523f1c2ec47358bbe258a393cafd0bbe29aa385c90f15fe2ba479a8b0c8e13237c264907e8d57243458184c90d551c1e4b482e923f51c16536929914c91bee93885fd10d91bc60ec8afc8b4316845c446ef8cc61cdc62987710c8619bc2518a908ddb2b7c3cf8ad08dd317bc90e46ab960629bc56b92130d2b1f5c3c892628d2337ac8b88ca68b9f173c57745e79f2217bc2f3462d8cc61e4c3e7921322f1182e0fd8f648beb2c2c57445ed98a2224c7a945e58d021f3c3ea876f0f523f1c7a98ba88bbf484c8638f528bb3299c7a98ae68baf0794712921e8bab238426489c08ba30a8c0e1888a8b9f132448443d188960f422b5ca4301122d82270d12b1f8e35da073cbc1225215ac07384e1174108be894822e8b9b28ec26488f08b8318a47f245a7963e079a2d0c34316c1160e5ab8089137d09fe13f8b8921ce128c3b9879d177618bc73f8be48ad727e452f8a550b4228a2117cbbf0b02039c4fc8a55024e28a2073c27b0c721ee43dd8fcf0f4e4ac47a98a72813f272452190e7012209ec04f81fb045e1dcc0738aa71afa160a117c6030f5608bc8a4856a8b4727544af863d130d027e5878a731602) (ReplayFast.packedGroup 6 0x1dbc0d0815f0006078c3108e0f05d21a2c1b9d03316061a7c2748f7086d707940f18d3516b620e43108e0f0d1642d2177c27b25c9057e0f1867f05de14ac0af42ef969a07945158a1d0cd6420c3e041e583c628f204fc3430b35000e0f2809f0cd6078c33f90430f9e1e640d0810b00060a2c668822b05de1b3473f81bf1e6e15ec322867d14ee0dac56686d110622742177d0430f9a3c7c3e78fcf147e0a2c8968a408457334482187d70f2243cc70790b511ca132411582ed0d1626a2115d2631445079604f852b03c619fc0afc10b0342000c31492b2813f410c3e7879903ca078c33f809f1a6a1d0c6cb409f8cd6079482187d50da61f3c3cc81e30456027c0af873d12622d445ef8a3282bf43c473f92991435027e04f815520861f543d487cf03c633441ce83450676057c54292d31651057e82187cf21b2057c166876f09460e84322848d1e6e06fc0de882b10521b24177415f8f32057c5948a250c7a2b620afce7f02be27f2115c1e503c608ac5c98b4f0d1628c2115c1e303ca20e433590430f9e1dbc251864503c608ac5eb8a5716e62f7c4a4422ba0861f5436987a91dbe1c34101d2991519027e82187cf03c619fc857809f0e1234d436888f8813f42bc82187d50f521f3c3cc81e30406027c11583a101fa15f473f8edf13d5027e85790430faa1ea43e7876f09464364322809f1e6e06fc1b989e8813f187c04f83739dbe2892101c203172608ac4db8fa324ad080e85790430f9e1dbc25184a70c8a080c1d090b52192410c3ea87a90f9e198c1b992431dbe25da1b9d0430faa1ea476f89f28407410c3eb87910faa1ea41018b731dbe2a32101c621080e157c52741e5832e0684007837303c619fc00192b903ca42b42fb83c7208242cc10182b11cee11e41ea43c7a0a620021e0c081010a141a1b9c67f03c60dcc0cb892d067219ac0068cd10d020f043e7839d873a333459443c18cd61a0c3ea86d319a220e487c872705d24b744f9439d8f32323c713859b037e28ca1b9c1e3215a46f21b3c69d1bd6123c706436198c629da047c0cb011d035e02280d686af14940a48ee08693198c341847f1fb90146028879f1a2d0cf62478c2902310c4692682d5165103e666490bd1e5a03e216fc60f22450b6e55f8ca7064e2be2157c54f0add03e607c82b8851f34c48f4850484ff0b544b1418d831a351212dc8e109962652090c121124108be1e083c50af1085e1af85ef22c908562ab8636841b0f1426d41e38cfe021c0858197125a039c0438da11b4e006482a800f25361ba41e283c70c4a1c740f1852917fe176a0f1c087021619fc0738da700324154276800f0dd236841e2929b02020a741e3871d045d035e12d92a7015a085a043c0e7041a301482a858709da021c82187d50f5209fa043c0e70c4a08346028fd920aa195432e8087042a410c3e7876f09da161c06b828f0a4e078c82187cd1e3e266a147c0d701ce18941068c051fb2415432a865d0b12021c10a90430fae1e4432d8535051e0bc41838fa504a2092c29b92a705be02bc875428f8a6a3a740228e9304ea334c130cbb324c62d7a10acbff0846094492882e281af039c10690430faa1ea43e78fcf0ede415432e808709da18942c386550af630146418877251607e406b81e39f8e19ac54e85e51755035e77e860715323b7c5cf408781ce083482a858b0cba18942c3864f0caa15ec60284ed233a19ac022874901ae21dc34187d50f52021c47f8edf1b2d021e073820d180a189482a864f0b0e3f6432e858b0caa4674022874901ae21dc27681e307ee0c547c6808683c7039c1068c0520aa195432e864f0b0e162c312919d008a1d2413080d710ee13b433586830faa1ea40ce81e3051d08360738da7001e49c41b083511a2a1d24106918105c50836073800f24e24ae4312836106b6096c8ce8dc3042d06de10688fa81cf08543b684ed01ce06dc8b285ef001d06de0738215021619fc00792ab0c1a06dc9788d9323a906de88e8339036e0abc33586810f9e1cb428e8a87143a2d7c9428ad0855f28ac25c8b86836f19ac34087cf0ede129c3778a2b05d212e457440e789da0854085867f034200642d882db042a042c07381b70cbe1a1c3e787cd1f9e3c7c0cb8310836f19ac0cb86810faa1b4c886867f0c5a1c12073c67f0cfa0854157810b0b6a0a8c33586810f9e1dbc88680e70d5a23d428b81b6855f13b410a810b055e0b6e0cb866b0eea23ba157c215001e0d6c335833902161a043e7876f221a039c2539031036f065c0db8a8481cf19ac2ae80e713d508be33e847684373cb4157421589da085434f828b1ee2086c00792b921fe1d2401f916d03ca410c3ea87a9050a08bc43b828e845f08541458f7104364ae414290430faa1ea400790ff0e9245b40f2803f09762004117859d19060a3e33f827f09be1c3a117c2151ee2086c007828b257243fc3a4916d221a074c707822f0d3e410c3ea87a90f9e1dbc33f867d04fe23d2142d135060e0b8213fc67f25e2425c7a98b2a845f03f45a6870a843708547b8828b034219fc082810d001e318c3fa867d14ee460476c8dfe842b068433f8003168a003c88e85b10af6195443b82150e0e23fc7c190f90c1e186c4fb42158cd61a0c3ea87a901ce06dc76f89631de631920dbc5df0ea2130c96e40e79b26176204fc61d0c3e)) (q (ReplayFast.packedGroup 6 0x15fc5a6800f07e6164c52c87cd1e3e1f543698fcf0cd619942078d690a7e31d4891875f220e18dc2a080d11046067c12a440f80ba154c1c9859314b20fe4206c66b19de410c3ea86d30f9e3f3c63a91230c6e479c068843b0e821f72205cb4d14810fce821866b07e62d343af896487e719ac1f9840b2132364c4bc440b9b2625421f9c98d0d9a254a149c2930a1e14544af4293948a146c4ae405d800606ec02e86a50b260a4c3358f370afe2d7a02ec593000606ec02e861703ca000c0dd901120c10a4e00181bb00ba19ac8218d010fae15fc3c88bb3055e498a02ec00f00ba000c33183f30386072430b829309a606e434887e9107e21ec40c912710ad0a4e02e80030376185c3358f370c8a15fc5a989ad052624921f9c00307e614ac00781bb19a2410c3e787990b360ce46908657125d0fce02e8003037633443358f370c8a0fcc4d182ed14360a4c47643f3800606ec668866b03ca1dd41ce405d80ba19bc007861d000606ec68086830afe1f3c3cc859b06720d0c1f981e50816070c0e48b87116a06e2205c00f23e60a2c6f187c7255a3b6c203d23113750fce89c8edb22650176007861d000606ec1f981e500ba070c0e4861d0cd6410c68087cf0afe1e64428859b03720d0c54c405d8c521c1c641828b00b90fce00181bb209225b42698ca70cd633c21ebc28b0f8d0f1e1a184a4873b4bcc28e851f12ad0dfe2c9837e8733272c4d243738a4a3b82197c52522e50c4628789a68037124400d430f98f21a4a177c65f1e550a562f78a1482370a5408d42dd8c2e476a149c51f11b509861498f46846705f46a2422ba5c2427202fcf710516313c18382ee8007003c276822b0006078c33f90430f9e1f543cc8fcf0da636fc119810b00be065c1308863204a0ce416e892d09be3e3c89181f904ea07c431b824908b206746c083db0b920f4a16ed0430f9e1e64431857f1b7e1f3478f87d50da61ea47e7866b0622383c7c786bd25f20b445328edf15b109861158233032e042c335867f125a0cba02fc10b208619ac001805f032e1d7c82187cf0ede19ac33f892d061d08ce0f1822b1b7e410c3e78fcf0006098411991231f1e09d40fc82dc846708cc82187cf20c20d264e383159e4e2bd2157cbb3099224f2130c22b0466410c007866b00060a2c3f48349020a04343af8373156e098414b916b22e2222c1c1833707e602fc95682e305e20e647d24261800608ac1a4867f03c608cc18a90430cd61d7c00782af096e09820c7c18f0a9d098682187d70f220982157c525194e1a44770834f0416051c15792c304910dce001904304660d24335875f0cfe078c27685f70cfa0dcc63a8399975614e45d943738516003c0f1837314ee12c463a853718b6426c2c88335041642742fe83d486e70a2c7b8800f0d220dae1058df0862b0a2c08687e91ee21a7c00784ed062a0c1c82082e3189e08e48f6820b194a3f9478c9171095e4ab405f8f0107b60f4c2e185f685831fa40fc820b1882222c1ee838305810d2611990430fae1e44335867f0ebe24b41304233846609d40f18dbf224508ce36390430f9e3f3c007800304660d248a58f9d049207e47c78af5138e4444793434983c636fc82187cd1e3e1f5436987cf1f9e1e64335837306920dac2bf88630d7a3e3c97c82d102421bb21b9d0430f9e3f3c335852306d615fc63a8605032614dc1ee885a86d744e484b91cf1e4e17d2119c00306d63e74119436ba08619ac3af9097065f2e1c3e08b5e861f2e1c3e08fc716d10bbe124925105cd035e06b919c845713b4177822b065e042c1cc81e3175e410c3eb87910faa1b4c18792990f9a3c7c3e78fcf0cd619fc8ef86bd05e243ec62781f9122d0cbe11590430fae1e443ea86d30006078c1b5832f1a6a0dcc94c92dd155d0dce9318b02865f078c41c90430f9a3c7c3ea86d30f9e3f3c3b782cd05161fa402f8d351b7e0e7494c912d17260dcc197439d8f9e1dbc5cd8fc717990dae1b5839983c618641cc871f13850e660f186aa86d7078c41c828b1b7e34d482187d70f220c3c1cc82e30e9201148e8836a873334d4482436b9a6a410c3ea86d30f9e3f3c3b7824903f24a64883884d17250c3e9318bd8845708ac177c1e316b508ae00181e30c3208ac0858f9d04662bc438f8d9312ed08ce007810d1ee21fa41b1802b052e082c74e8307049108ae0cb822a80bf0a2c02f85610f1d08ae30c81e305de08ac4bb8d93131108ae38f823304550bbe0f186191ee208cc76c892a8467410c3e78bb90aa61f5c38187cd1e3e1f543698fcf09ce2cf449c912320023ee431b8c5704ee09f40bd805508ba150a115c66b0731079620e8fdc82bf14741a191530f81000e276815f0006042c0f2866320861f3c115861f0466490c4d190430c3e1f5436982ee84672d6418789c0845728ec50e867f0b9a1a5482141e583c608aa001c15f0cd6000c0f286cd06d62d4c82187cf0f320794317861f037e1c8c1ce86a7081609ec119439da0861f3c0f2839d0c3e1f54369863d05de49d21cec67f215e1b4438489b50d1626821b5c66b037e410c3e787990c5e1b341a1924d06d619ac30f8f370c8a13121b5c67f0986247a0f2c1e5143628bc407904283cb19fc47c866b0f822872001c15f03c634d40f2800317261a2c5a7400382be07940f18d3510720dac5ad90430f9e) (q (ReplayFast.packedGroup 6 0x122e02a85b1107112168dd90e087ef2e7428b8bda870f2bac28b8b0886ab28dc28b8a5482bf19e42868d8b00de4b3414482c706aa06ec0af436586ca0e1c56a43658a2e2b3a1aac679259a0a24025848a862325ac570424f94a2145c519423794a6145c51a41fd93fe145c502406f80de07f43c0805d24a6408c34e90af0a1a276440683110ac2169a106c27507ed07f685786230a1a07f492990230d3a32820fec50d00de3e0c10682f324aa07f48118d8b200214dc8508237002e021e4598086846f08dc2869023215e01bc7c1820d05e6495431181fd200214dc8508ca51b16318c2da85b1047722cc1f59280846f408c857806f1f060834179925505e219cc1aa83651d3a1dd4188420d80de3e0c33986bd03fb01bc7c185a30fe101be0fe9253047607f492986a300de1e0427681bb0cd63cdc2bf89d880df19ec0fe9253215e408c286862319f244742c3823704ea09ec1888c8719b63f3426181c503ba3c6c1068f7d00de1c3a11dc9d705aa276211bc6a3224507f680381fd0f0208dc2f8800e846f408c34e90af0a1a08dc4068310846f15244eb41fd8a1a408c34e90af0c46328206ec679058e1212062c655018a072c74340c58d5e1a7c31280dd03fa07142d5823b241a10cc39c80c483fb1a7c06e869d0cb2195432686570c4a172c1ad806f0de608dc12881fd20d2031211bc69f1f921bd411b81eb0dfd037632a8c870d3a029c31281cb049e33541fb8e1501ba07f22f3ceed0fb9178e34f905b1f61029e05385e28bcb17cc00740a7810a029c05a81971e4630b41ad84828bc718940e580190b6a0d6c00745df9ee204e41868e808bb718ac135c5f71da506a67e482c509da06a41358ac88bb30bec66482c51e5a2b2226dc2c70cf2003c96d84db0909172e2da86ad0cc1140688e905e87df14041f745c198c6496207cc2fb058a03e22d9c61b142512ee25e84ba8b63072c0f145a78c3e284a2d1c7d12425167617983cb24da16722d0cd85054e36622cfca0d13f1167617989108b231ac4919458b89b2003a109c00d04250ace71082b28b0701fc042842e8af335346a984ef1a1915be54d85171569159e374800e8ac318d4735455f86862cda2aec6672199156e31190288aaf17246ef41798df21d34220926902f111fe0bf847e823314a408c4453879e114a2a8c3c9085503ee32880fa8a8318ac2a3918f1da1143e72284411c99088611088d2849b05a412644fda05a298a275c1cb1815047e1448679090a041408f8c0a839b130c0e68d2089d318ac06244db89ae3e8226ac0952339131e29c89be898b17cc80344c38c4a162c0e285b4839b196c0e688a689831a74293880c897732447c98fc68967447423992e30c460d6c4c58f5e894f160463044a58c363cf4509418585f603e607c867b030912665d1851717c1122e78381c31f991216144848b090a070c605448d966e4a248274311862228bc28f895e89170a24246848a857b4a8408fcc1b1f763c7415e80bd023d12361448c0b020e04040528c1a89174ae4242c48522ee200c60d4485857a0aec9468c1282c70ae494a8fc902c60932119d291046511fe62c811881f7196c32f80fa831b31640c6839888f3406435e445d88b2493a223c75d144228ba1ccc5250731106e298841b12a906be4e581ae8733123c08c40d581aa178c46a43118a2e4b120d7c399062206ba211c48b2215103634e88088817020c03f824c87a30f441c8415f888e2ca202ac05d032e0174085867f125a015400181bb0d0e1f3c3cc90250ede2e1c0af8b5e80ab19fc02e8055032e042c49681970216189c299800f09be102c96f871d0d6e303c18b882523da20b2205cce708163b2a02ac05d032e015205bc4751f4d015602e80550216368a02ac05d0216164c52c805d001a410c3e780b700aa12e4206863d15e9103628b8bb280ab003c1c983f920861f3c3e687d50da61f5c3818f1f1f9e10345208fdf068a0cec3358c8522463ee42458c4b2002123413e827702f618dc0de843b00aa1b2a206c5170a22103452940b78cd6108c25c855b15322e5c57486bf0aae02da211c9eb25ba27fa20bcb0d05d229721f9c68707e61f3c3ea86b10da6105a02ac0550ff510762ff85f7070a0f4a207c3e90855102e313853317fe0a8491243f38d0e1f3478f866b0d7a46bc669419fa04a331c55c418b86b20c52033c47306b23ba4690818b1f9610aa02ec05d20861f540cf862704ae019a18ac6c71e623482033c19f00ba003c4e3840b062a019c1ac835d17662eac29c848512790d763f4800f0c4e103c1f9406786ba19ac20e8423171e019c4994423a2b22eaa20ec78b178d0d763f4800f0c4e149c20792ef16d60d7426082f11f4a14dc869810e881f1fa4145800f08da11d45fa926b222d0d2610480c2862b01740cf89c708162a9482187cf062a442c1a44315a0861f3418a8af505d6172a18ac9d920860c543e7440b801e189c82187cf0cd614b43638f2f1e62320c9598fc51a22102c098890f0d0a2ba2205caff171e147c79343f3a5de2daa0cfd0430f9a3c7c3e7866b00ba0fe4332859314b20fcc0078393169a102c0cf875f081e35a490c8a04881f31d482187d50da618dc21d866b0f9a3c7c35e817b2246096406887cf1f9e312c6778665081a479c28d81ff202a208c37b419fa0861f3c3cc840b204a) (ReplayFast.packedGroup 6 0x348a027c4b11c860044724849b0106013c1c982d91c8a0c7c11a824f1a4600d406691aa846b12c4721840904690b661dc8e4e809f00440278e48819b3f8c36d404f8106013a008c0cd0022329c08c4011802212a4257811905b2316a008c011057f07f415f41198106151c08c40cd802207f406682bf88861202066c0cd0786348c00881fd08fa39142588e4b057e391a16cc993182d0afe0418181046b3e746cc40cd88f6004606680111c8a006c93b8e4e840b463c02a90fa83030e7c07640d389f237b2008c0cd002231cc15f80d281db03b47d940d39c96020c7218ca71e963b646e48e4d1bda372c7b991c6819b0fe424d808318e6037c2588d231c8600d40698e45105e22dc3a586e11f6601ac6cc80cd084238d2069c3b3088a415a008c01101a6020c6548f4b0233359c72640118a62020c00884111c8e1d8425585031c9a3b646f684ef126900463589057088600447ba4083a0a6348c08c80831c9215cc0fe81810906112472841818106049672480d38792393a041c0d3046a020c0fe8125033614b4953412581a6020c639818104820812069c0831f9631cc0fe8083046a04940c980d30d8e091c68c82451a25034e0698f7b20190496041819d024a39140fe8235033605f46f68079030239040b78f75163e10e402c808308b231cc69180e9019e090471a82591ca2402c319900906f908d60b48082824b020c0ce800f01063f2c02281691f3a348c11a81fd024a05fc7b083150335049604181691a4604941dc8e812026386a11ac08303fa31cc7ce8169084a109c68c80bf02fe30e4092404383fa010a041c1fd0106390c0218d231c9e003c1e281199b92049205dc0731a45020e6cc840906721164127811901760c3404140bb84da348c0298409019601dc1868e4105b2086461386eb0dca1cfc3e5855301761d540b7817f20e2049412f8d1d046a391470d83b9001d02ee18c8219184e1b8c720826d18e602ec12f8239199502ee72080cb00ee1d640bb817301750b660fe82d78506099c72840839c8202040418085228637b4718842b05ae215a08cc24f1a4638d46cc811902bf102437387bf006e08640af41199c6a348c804913d1ff239146e4812507720462140c5c30719093e01f824e84db10ec72884551c9909a608e8d22849f07f47b142378cba194c25885c483fb30ac7284163886e391a0afc21f1bf638c41368e508233155c72840e79eba00dc10c821f1bf609b471840dd8a9a37b205dcded18b2372a002c439019e11ac3b490090dba0012054c57f012e493c22c848c80df01bc5a680a880df02ec703800f00de02a406e8bbf223a0fdc871849881bb02a42d987b91f9e4ac424c40bb81760374073851d16b1039e5c080dd8a2e14645a440bb8a1a02ec34e8ca10c460b2c26d806f0a1a02ec34e8ca10c4602a400792db01ba058c848815f04f606fc38d40dd8a1a02ec34e8ca10c4602a487191a7050e143405d869d1942188c0fe406f81761a7403780a90432143411b8ca1049e003431180e704d2003c16584db25b6037473587970ed63d4c08c424f80de02a410c800d06c908de054821900de00341c341fd80de02a410c800d04d2058c0fd86c503fa0bc418d8195230a2fec73a41fd8d461a9c16c872f0e6219043fb416397b2145c5cd415f97ba145c5cf411995ce145c58240e780de02a410c800d15d2145c58340dd94ce145c53640bb8152086428680bb09da037408c8bc900aa039c3ca41198596328432c82a281bb4354054806f0c464554870879521c60c4205dd0d5015201bc0dd80dd0c4645548708795062209ec05d40dd801e4354054806f0d4603743ca811922b62f2208cc6c50be61f6a06ec50d01ba2f241658ca1027204ca06ec0a90cd61b3487040a980de057c06e81fd014e189c0548bc9090a1e52054c50d00de07f40af80a9058a08dc313923b0d3a06448e08c0f08fe058c08c42378c4e0a0434e91c1062e372494740a9815201bc0af81fd014e03745e480550f2902a62868d8b01ba1a9c05480550ade19cc127838705e60d5411b812b17ce40ea1aac0dd1259093e06e806f028624b411bc0dd0ade14346c5806f02be07f40ca81910c02093c7cb8135845204d479140a980de057c0fe80a701ba143435383f7234e19ac69a86810f9e1f343968f1f046e09a403781fd02860654300824f0a6e3e6417882e501520824114426987122b92127c06f0322065434e815f03fa189c06e850d0a0a141c7a183e909be303c8e083170186375c1348824846f1a74313921503f2303c41241fd81ba01bc1aa800d03fa08dc6c989f0846f0b1406e835502be1434351800f11f208dc1f982d52226447412742158d46085480040dd888e1174127815f0d8a01bc708869d0ae2444c27390dd03fa08dc165848b0726127406e89f0893b15fc35186a1050e17b433a81d91ea6192c3d287a70f321eec81285950c6e070424e86d489171b142fc8f94888f111c22ec2cb25b6003a223c15f098201bc286880d014e1e5404b862710c2001c1ee90e10afe143422e904e82bf111c0af8a850a1a435434e806f09161b148028839249a1a8c6c586730596003c92f919b25b612547e78b29207e20f20afc50d21aa1a7424586c5200a057c41c448b9c0e122c86a806f0a1a1a8c6c585b109da3c5c41c81bb03860404862840d1651))))) (q (q (q (ReplayFast.packedGroup 6 0xce0028e4b0022390c1cb80090002154c21c8281019611ac3b49009238900460028e4b0012020c0318e450022392406c8d990066391c02181811a4500ce00891311c9100460318e45000a392c004808303fa0e6c00887690dba00d472380331b323ecc134403388324a9a008c0631c8a00cc02780051c960e6c21c8459009a00042a98083049e348c067801108d636641fc8fb323460dc436f83d90ef616ac00184ce809f00248564035800a392c1cd9009238500ce002800903fa00cc193801b1c8e30dc6cc83ff006a010c6914033893639140028e4b073600240008553010607f40218d23019e013c3b486dd0ef2393c7d9803309a236646fd867f254e16ac1ac85fe809f033c0028e4b073610e40008553002211ac6cc83f9009d018e728838b1c9d00d604180051c960e9c7d986e10e7e1b6c37280c70002154c23584371ca2391c04280e704da38d2008c00901b239240fe92a7000a392c0008553019e0e9c008403198e6174c7284005801e00d40fe811d1a46018c6cc8031018e0014041839307660eb40358e491c861b740af82d71c6900d60318d99000a07f408e8d23010608640468e49006a0e4c1d68f5d0812390a01ac0351c8e1cec0024035811a392410c81fd0002002408e8d2300c6366401880050aa610dc04780350726390c72784b1019a01ca046c1fd00020014639844507664a0c256406383fa00040048c7317f24a9c3138063095a3922031c00103fa0024953852d17f2001422c806309a612c496b4063800207f400492a70a5a2fe408e8d2318e6018c7218035087639342b28f5880c7018c0048045000a0c941d680731cc603348104063800207f400492a70a5a2fe46398575048d00160fe8001023a348c2a9808318e63914031808d1c9203a421c80cf006a390c25880a307f2001423585b90ed21b747278fb3006636646fd84270a5a16ac64985fa814700d472180cf001200042a9808303fa30dc8d18d99064e3ecc72386e107fe0de2046c5730001018e722812503fa04746918439006a05fa01bd29b050500d600480010aa6020c14091ab213e1f2a008c3f90832058c2354009832e000604181fd02320e4c00080091c8600d40088155006e0fe420a8d990072018c69183b701de39146e580a3011a1b9c3718ff502f213e406e8e4c814704640008083072600440aa803707f200d420a8d990012390c01c80631a460edc72280df1c9607f40778dcb014639c43a981610dfa034a031cfb3018e300201bc001057e00d2008c035000207f40088415254d00460fe82691b32000401a84430012390c08c839303fa00dc1da8e45063e018c240804b037604641c980831f661b6c37280c70012390c01c801100de31c41fc8f5d011a1ff410c82ed0b26187c6b08e31043e07cc38b873680c7031c04181fd1bf612041fc8f5d037e1ff201bc1191b32000401a844300c600dc009802702320e4c0418009000200d422181fd090203b41fc84131c6a3d7410f82191c62074458f902a81db04641c98083000200d422181fd09020fe47ae82190365018e031801101d900de1c98d9901063ecc36d86e503fa37ec24083f91eba00dc10c81091c6a42cc4cc40ed82ce043a01ace4f03fa00d40778d231c8e000408c839301060ed472280f501da366207ac169008a00447b080359c8e000408c8393010607f46e5803507920ed41e68e4b1c8a348c07a80ed238636643a992a70dfa0fe427c8fe71bda139c0be8e08806b372c72380351c96045c01f81678096386a01ac00102320e4c04180df0766348c72280ed238636643a98e811c361bf401a9012822f372c723800102320e4c0418117076e39148e187530dfa13e46f68161010604641c98001076e39148e187530dfa13e46f680110e91045e6e58e4702320e4c00880831a4603d408b86d90df213e43a48dec822f348c0418fb31d02386c8098d9881eb0024721808302aa204c0b48d988013000408c839301060efc1e183ab1a4639146e48dcb0012391c07691c31b321d4c06c86fd006b059406940099a46391472580f5057d00060c18e431c9204646e48dcb000210e421b8e451c8e0ebc1d8808504da3a02000c2351c9a060c7218e4902320e4c0fe8c7300123914000817702e239046f680f302c23b6461481670d1e139c7b891c11c8e116c7f383ff1b3100260c18e4302320ebc7274001806a392c72481190726020c00080090db2414c9518d2280131d3437c83770012045a0c1c1831c9a08d601a8e4b1c92156404189368307414c0fe81831c92348c11a819a850307f41fc8409254e366201ace49023200d40bfce43078a393a01ac03520a6348a01ac08303fa46ac36c86f9046a066c0bf817d006908d6041815502d2301c6cc4119823200445c58e4a8233004426e40f58106107c2088d990302391a066c0f701ea0c94639828080e737a4026832b064a345445982a280230044007404f81063ecc36f877b0db21be40c084cd1c8e15647268dc907de00d60698dca802300d40088e49010624842328936806b00d46548118806b0044724849b03fa12c47218073009e0fe413480cd010600d48d586db0e8a22dc16c8e4480e70044724807307f208d2039c0111c9212c472180cd0936020c0fe80731a4600d48d586db0e8a22dc1a38e4506421cec72340cd83fa0e541d18e451812) (ReplayFast.packedGroup 6 0x3c96485f303762edc5de8fd302f900761378e7d0635004e009867f0042013406f801d175e042c2d885d50b9a1854064401d81ca00740f186a505421b1c8eb40e581be004c93e401d81be004c93e8021009a065c007801d0d8e064c072818b000612dc36386a50386096447491d681cb019c50392ad07ae000a06fc021055e12dc007804d17720d7c65d84930922078c45a88b2809b004c59c804d001e0abc01088b500aa12dc276810b04b2271c0e182ed1481013606f821900420134295857f00aa0a9425b86630cd6410c63a87cf0f9a16ec3cc8fcf02fe05ec0d1910681bf004c10e8013004201342958611096e383c331866b20861d7c3e787cd0b7628043cc82cf02fd0136009867f009a08742e6404d8afe184400e80130cd6410c7078c7519de1f3c3ea804d1ace3f3c36980a925f20392026c5d50afe184433f8021003a12dc17682eb0b9a173c3f48ff30376000c14b84668043425c01080df1679008684b84b90b62420a00ec04d0cfe24b4010801d0242184c29190430f9a3c7c3ea86d30cfe24b425b90010c6e14dc22c8c8c809b003c25b801d194e0dcc079804d091e37ac1a7835f005a03a45d7810b046a000c0e18d610d8e066485488fa81d312dc6538339217e008600e84b7212e329c007835f1772410c3e78799194e01346f5834f06e603cc016835f0672000c0e18a59233d007625b8021003a149c25b867f125a12fc23980df167a188c1ad911d01d1037e06f866b00ba18442bf82471e6d037e33f81971259007625b801c8043425c00ecca9001d004e14c81970026037c00986a7003a008428a8171099608aa0b8c89f1146057a010c013003a008414c89bf0a263ff412d8119028b189c8dd4021802612dc06f8145137e270c28980211ff9051606f85210a2a2d5c0108ba681bf0d4c5bf403d917e057a010c01b1b4a380c2498086803b271c28a8baa8027003c1c984b7035a004c86b801d138e147c5c3401d8d4e127c4d8888d1112057a009c4b7035a0a6434e80df007a00840098029092e00740e985870eca3834312904903fa0e7200ec69d0a1a11cc311911d003a0f9c925900c807b037c14c850d096e0514971847307d6188c88e8085003a0f9c01e900d005a318c0e28cd4828b12dc0d68171028a17bc0e94145a27205142c381d281bf0a6425b81ad0a1a0d6c00191390b56169406f814502e3206c2908878828b38bc25c839c81bf0d6c24b81710292051463a853701be32320d6c69d1bd6123c6538ca9046a013419c834f06be000c1ab802d1abe06b4334914f0d4601746778367199a2ef214cc299055a12dc33f92eb00de329c19c848f1bd61a74654834f06be08d4830800306ae43cc6af866919dd0a6663a8299055b042c03742998aaa2e9214ac295052612e488542958cc61a1c3e78295138228ec17690f90c2a2eca14ac4c70a723fac85b8baa851f03cc614816100690a060e582a284db19dc7d542698cca1f8212cc52b22e245ba127d025048f06ec2764235891e3ebc16d422b926a1454470415f8c1e410c33582df1c1e1f547fb85bb18ea096429086d302be18da10fc2f3195d047e163811e8437003c108c4c509b505ce88e8172817745f405d41fd8cde1dd20f9c69d0bc507360658ce0836f0d7c0e641b38a3a0f1a0d3c5111819060e2c7883a8303369c0d0417f8c221cca0bec60f233505e6292833c816702cc0db41778cbe08420b9cf79052905c6291828e82cf0ab410d41638a3a0db209ec7e90279057e068843b0bcd05662c0854a824b371453883fb1f6d04661ac847300ce3f2c2c841178c4e4894237825082133c5c27682c5114e03ee0d380fa81eb175c02740ef86b60072076cd6d111503a67af819d07cd039e8f68fbf0495037e1158c2281bb3bfc21f8ef081b3278c4e983df135d034e2b589c8819b0b8417282990a5d009e0139078818f4114836911881772fd417040a98a66189c05440a3801e14ac2698fb5187d02667b887c701e600d2047c10d06c600ac0e19266811b082417e82e48107421c04c908b083501ce307887c809f076400040338cda45042df4031806600c4517804f058e13ac26d404f9526013c8bd8031059601ae2eb800080c71794413404f88ba00c60278b93173200c402a404f973200cc2d88a2e80632e640188b970d4a0a940198a2f1122225482182df0f9e1f5463a85bb1f9e1b4c0bd82590c6e10ec068815920f60be41688f8f009d00c60198a2f173200c430b804f8b622e4a021c2c90cf2003c276828908ba131415e403380862e6403780330c36383a021c03300860b245cb806f043a2e4c905862b197e1292019c2190065010e549806f08ba0b2c315917b0bae3204252403385da0ba493a89b4806301bc707401182e635d2004ce991b0607c47164005932e151a000c0011b92372a000c001006600c472240018022390c0028e4b03fa00041c983a5017500060218ded010607f427c86fd0dbe09a40088e430012000404181fd18e646ac7d98e491b3215dc5fc8f2f254d010e008800500123b646148ca7006b043c0258f70806700cc0fe8001000a00441ba800f08e604741e9403383fa00249538d99006639241ba8001006a15a4287403583fa00249538d99006639240028e4b0022390c1cb80010aa6020c5f8875320ee1dec37084cf1f66000c69187391c9d)) (q (ReplayFast.packedGroup 6 0x91c206818503520b142768289085a1c54099424789da072c26d82c50bb508b627681cb09b60b1478b860d005203dc07980f1020a42f46df81a919ae1c540998435045a383411ac5f708c108b68af8303033508ae85d800e824b15fc09242218f5e1fc48618f8e842f0b840cc834884230ca4218420186b210aa0fec5a91d9502c605880b50a9d07ce29c8aee83b749c400741c185960a020d1c20103b5044e0f480211156003c16584d9042218045d88aa300d624ec0eb81d5034606ec0f688270be60f241dc83cf078a2edc6a78d4b1a0a35240e0845f08d20c7c08a81130369068e0f4800f04222a8c16585d70c0207cc57981fd0be62edc0d18bbc83fb177c6ed41a383d2008400784d7170a13645d884b70d8a18442cc81a316ba43744e241f383d2003c1088aa30ce6008426b8b8509b22ec416582f3177a212451f929b245a2eda0f4cbbd177e07a45db85b1097228fa0f4cbbf00aa410c3e7879909da06ec8128bbc834707a45ae8593034601545df855300de2e1449d84bb1752130451f821d1779068e5c286670aa601bc2ec8af3202a1f3c82181a283d32e141a181e910162efa0f4c5930aa601bc5c2802109b624ec25b806b23c61ddc3b981ed18fd0106068843b008100ce2be86170066448c0f590c481ff42f495980ff032614ba062c52d018a492a0efc00f058a00420e9c4b9226501d6311918a80af01d402b415f80ea057a0e6c0751dd9071603a8542836b01d4365418380ea1bda044c0750eb1010603a90468023302c2f7804103a600442248587038900462c385ef0082464c8298eb90306074c1ec801107a901062f781d30bba0e1402083bb0111010602085ef0762074c2ee838501133a041318630808317bc34c805903a6447484d8ebf01123b142ee8383070a19ec8b28eaf07b60fec020888719c640bc15d40898bba17bc88e858707660edc1d5869922ca47bc7578c9f1b72100c740888721663a9202cc1d303d2161c0f185ef0306464c75c81df00263b2c27e80118bde414c6aa83bf0b5a3b140088ebf089e1402008c0cf087217bc02c83930b7247f4191874f201242543728089052209840da82b5010239cc75080111bed02261af85ef197a161c33d81f3102a11dc03f84e71b720f9491c8089039907ce65e911a83d317bc0e985870bba00040098ecb075a0eec2d78d550c1a1a1c3ea86d303de18e20e9c5ef1da5071633d91931956178206cc44101b1039671280e482e704e4413415b8a722a7a035c2cb08ba01aa06cceff08763be2032c23d1ac100ee17585150072056c5dd871303d100e6938810b007237ac3f48da5106a208446188870442362201cc35f021649c408681050072318c24884a91166453410b8cd50c56499c52180d304f60c4c6d6403986be348401c918f007214dc1af8d21021649c4292850300760fac1f6832d2446019415080d90bde457206cc62b01a636ea032c35f0072149429b850300762f0493883eb22520f740828309042e114c5df862b0ce2160430287af0f4e16fc032833f1aad00ee082810d01b100e6082810d007600e406cc8b31a2a0194151403986be041401d810b24e2164c06c8065007103661af8d2102164a4201cc31d194e12dc2928d210726126c6a2850319723ab41f5832d2252488c75b8db700720d2c3a386e70ed203647618dab0872032c2048beb0ffe11aa06ccd8d1b7900ee1af8d21021644040868c6324e2151c0b988b31a2a2d14184821700760fd4894862b0b964b047828ced0cd23c3406c87f905da36aa0b9c35f1a42151c085910124e200ac0b98bbf038a19c45a291290c561504676829d06f602443fc417386be0e0c0b98336838b0d7c69082a10a810196162800f091e37ac34e87f50cfa0434082806480fb02f41818f1d057101ee7a987a50f523f3c3f9912c80f33b8c2ae86090da6458203bc60f0f2501d60e280750d0619ac0e2407580ea1f3c03c81c500aa233c0e285b100ed01e67e78c5680ef1f3c7e7807d00f631540e280550f9e1c8c46788330c3607140f181bb03f901d63e7872300ea13b40dd822c80eb1f3c3cc81f30c2e3f3c625883303a601d403c807d00ee3c5c162828909da070c0dd8cc70b2e22bc2bd867b0cc208ac6f98db102ca0bba115c67b2236463401641f38f9e1c8c0e2822b0b6213b40dd822d03e620ca116c61b03f908ae0f988ce83fb01dc03d822c83e7071403e807b1892410a0f4c6650d51074e03e807700f61a7c34e8c4703d230740e98c2483d340f462341e58b1600820e9d08103e5071645c86c50596117410d801d115e013c42241b3844e17da0d6c547159a3b3a0d1c11f177d062e02a818b0c3e08642c981a309da0b1414481bb23d6431449389c48347042c02a82190b2613b41628f17037647ac6b08cc9051201bc30f866b2086383c79b90c50f9e0ba4322876f0796128c4938ae6831706fc0aa805d05da187c10c859303ca062c28d8289058a47ac7f9805d218a15fc4938bdc831713b402e417f86021f920b8d2710bed04860168c7b244d03d6829813281d3290c02a8a3c80134a5c73e800881cb47b473e824a81bf48d432281b280430b2c010405780ae47fa064c1e91cba4b3a010c0c9004221547d080f481934b240dd80210d8a0b7434d800f0be63e84550404d8fd61e4c42c40218d8a1a6c34b866910aa) (ReplayFast.packedGroup 6 0x2b22012c01708e611d41ac85310c4e4664085810d020a49c47b1802509da0b140c281bb038600f4099916b22de05ac11383c90a8e15040d68ecf218a43ea012d27109ae08ac08f4017802e189c1b7819d06b214c401283e703820f5426b8170804b005c313836f012a0674298835923320e4401280471ef20f4a023c105051212a454482c50265009600b86270a620d648cc869d091e4bbc0764005891e112c62d84510009005e27680171eaa123c6f5869d00960a241508105151218ac135926f1165005e00b8531004a01d403090b9015e040c02388428207188c6d283590a62156c0818488804b005c0e9820d06b200947bc90b907aa02fc2fb8c13014b0a2478b84ed058a029479d4025802e0d64298842904021ab401281b300fe04220d9c07f01d900961ac8201002e074c10685f707aa0ac405781dc802f3f2c2488017005200940e9820d06b214c41b7807508561ab47bc81b307a9074e0e9822d06b2067421590b90a62124422982c51da508b6057811c841b0d6445d8491041a00fc0ce8f63211610aa106c30f09ae0d641ed85f1023d074e1ac853103a622ec26b86790cae197c71084290d6209b431541ff85120b1449341d383a60d6429881ff06de01d421586ad0bee113c8c690b883ff30ac0eec10b17f1074e0e981db807e30ac7b141d386b20f547bc8fcb040107061ac8531076646ca0b9c7e70005059e293803480c72a644b790b713d5016602a867f0cc6270c7bf80e8809f1afc5784035801e013c01a84c5153a010e165845d0bae010a027c0350d8a136c165845d003a2a74021c04f022500d60218617175a015482187cf0ede1e643358035021613b40cb81bb204a3cdc322806f12862e3c5e384c90945010e5d38167175a410c3e68f1f0cd61af41798bad20861f5436980630b66010c116800f058a01620b3cba700c62eb401a8167001a2bfc25c8a0282cf065c01a40638b622eb201ec2c50bb20bec33d897c8033072c00c81010c4a0a2c7b8800f0dd24a1c105913702ce039201ac03d08ba018c01e800f006a0b2c01086c5096e135c26c806f04d21e340b989cf178a2b347d441738c2e1994338804c80c700f403184db155211741258bca81c707c431c403d807a2eb2031c0e303b6038c0e5803d006a018c00786e9257e17cc1118b91177e2f5433380770c1e129c3dc81f9041a18e2031c00f0382018c0b941c18c1e18645b4417381c6072c01e8b910be6209a031c0e300c600f401a86670e6e1dc40b985f3175905ce31281cb0b6e0ce441384e281c700f401a800f01c6293401c82231722199c25240e3801e00d42f9830f01c612cc037854702e6199c81c8cea82e7129451c40e3801e0c3c2f982cb08ba1b1441382250d8605cc32685350d6e16b48568f7501c60cc2031cd71169614844d9403d807a00d4031912b1c1d018e0e0803d03a60774007911d00c507760e0803d09fe21c408c800e83a71a8c0e0803d0cd6410c00787cf0306062c3668119048d070601e81c103a64b9a0e0c1c1006a383a0e0c03d006a1a8c33590cf0c36287a01ec1c1006a383c0ff803d03ba189c01991bb17a107760198c35139d00f601a8e0f03fe410c3e78799007a017600181bb204a44ca01ec05d006a383c28681ff20861f3c01e862703ba46ec123c03513a248245c741dd801e11cc31385830cf60a24269825906823ebc1ac81dd0cae0acc1c841ff80ba0a24007803d0b6219fc01a88c10382383c2868b6510e211cc1ac84d304b212d41c881ff068207743288657056507fe2fb83d08383061402ec5b100b900f62d8803d00bb01745d3403d8b6200f433190430f9e070457d89cd09fe061480a41c18cd600d430b8e0f09da004c0dd8422835b17dc0d6418385264b9c08c838e807b098401a800f0726096c45e89cd007a2f32031d12b22b608b2021caab097227ba01ac2470086070403182ed148e00d45e7869f20861f3478f81830006189c21a8bc3221240020c1c06305da010c1238a470386072401a8bcf20861f3478f87d50da61f3c7e7876f0d4a07045e680f91552003c33588bd0fd21a9c16f86bd0c6e400413b827d05e20bdc21d8183189e07fc0fc910718aa19143c4801321f612840dc8b8c848f098c01a81c101f22ab4339828b0d4a2f5494581f923da3e3c3ad82471dad09be812879b0441098e0e0826181f20172123c2f11f9e37fc3dc92ad0c7242348289190806b070434f8043001e0b2c22e802109ae00d459f86890ad90706021806305d6070458084db00d611743788a6a8383018c175804315f6070402e84ed048e2bfa031c043139a018c4e9805d208613b43e781bb0f3240944e840638086136c035845d12e607644e74043808609842d881cb04c60bac03189d284c7018c5804261838225741758a0283830ba417689848087010c0e089d08497076403541c18382010c1768a4a8383010c14585b105020b2c5ea40438086159c021825b05161a940e08bbf0bb201ec55641c185160702021c25b05161a94130824b0086333c4ae404385da2934021806b03b227ba130c26105da1174526426188ba274a12dc28b03c616c40e3837a8497292417689ce848f410c3e787990376409412380f915f5091e14485b1038e280c34f817719b21762116ca4b05aa29220c2c4ed0396234427681c31e2e08b401682c50c1a))) (q (q (ReplayFast.packedGroup 6 0x5ec0e2405d8a4636fc1c990430f9a3c7c012900105aa14dc10f83c100ba25dc03289dc80bb0094175871f1102057a02ad0430f9e189c6418047806a009433189c315e2183c6b4401b803e006c82187cd1e3e011c90c8034808f009400790430f9a3c7c3ea86d30f9e3f3c33586630a76400416f860f0c6e1af410a80470a6e14f413e845900ee0014178860f043201541ee8c550c0a07e416881a5189e219412a40558c4e149c2c182b70a06025495c8f768037410c3e68f1f0faa1b4c3e78fcf0cd6007c01288c50c1e275480082df0c6e1af40bd827d04ee10ec0e682f10ece006c00791d9072611ac62781f91e72071200dd0430f9a3c7c80082df04ee0094462866b0d7a05ec3ea86d30c6e010413c827d039a1d9c21d82a505f21c7c00d846a803f00945dc8055032e017482187cd1e3e1f54369866b004a0b7c307863720021af413a84590a6e0bc409f80030392011c577801f21f5011e012804680bb015402e8083804a2ee202ec2cd20861f3478f87d50da619ac0cb802505be183c31b90010d7a09d422c8d930a6e0bc409f805d0406476202ec1a9058a4a541264055804a015413d8a3c80ab29648914033839e078a012c05d0c3a015482187cf0f32009405980030376409401980af091e124432f808301f202dc40f871f10cd02de16285d08167042c01940af80aa00cc085805d0c3a410c3e78799004a000c0dd90250b2e15ec663803d014a278438f8b0c814b0a24162867b01ea198202ec0330216015482187cf0f32009400181bb204a00f402e89ad1e4e2b6a02ec055006604140128f170006020c0e190430f9e1e640dd90250bd20174441840c8067015405790430f9e1dbc3cc80df0066410c3e78799004a020c00181bb014a409411e8cc915b5029601290430f9e1e6405785931b7e00cc3b781bb204a165c6638adb0af619145bc869f052219ec052866101fe317c5b740a58a1a30fc0374033804a02bc82187cf0f32029427681bb00e6020c0e18f170512164c6df90430f9e1e640dd85970af61dbc331888300662de433d8fcd006a4b446b48b6f032e26b2057d0430f9e1e6427681bb204a2e1a049d041033a0942012c055004a003c002867f0b26020c27690ad069a00143138369185a02dc3f382c50266463411a4025804a0514041402580aa00f40418627004a320c00780050166410a012c083001e001402a80dd01da4ae40128095005a020c049800f000a189c057869d0a4e158c86940258106003c002805501ba03b495c8627233a03ec94980250a4e02be01a806f0cfe0a2404190430f9e06a40c280af1c1e1c2417583ca804b189c94981c9005a421c219802508ea0b140bf80f121a6046c03e8c1681f7020c0dd90430f9e1e6419c81850b3503b6162925e81bb003c00280830c4e02142058bfd14ea37a418c8f408167004c3e7876f006a3f1c5c340af8ede139c7e3928b15d23c9c4dd40a5a0861f3c3cc824e8107015482187cf0f32093c041805520861f3c3cc82a50b2619fc2768f17058a06ec8f58d611b8e00040d18e730bee028633d80a5158e0c0c609409f8a0600d2041c18b00aa410c3e68f1f0b26003c2768f1701064a840e882f106060c0401188ad19120b1436381971dd248fa041c6c709da0b1418d91eb25420ae4859812280e7187404f4067982a10f406e40659e2e13b416282890d3a148c869840d01f62a2202cc005001d013e24786c7001e46e408684d32152013c0c98906809f00ac05680b2808f004c5ad846500e5006e1c9800e802f0d7c65390f90a2600d2002c00509ae0082002c017008e016402a801b000a01945d78205009e2a82032c047000a151c02c810b002e0d646d2911d0c46453437d8b450cfa12dc0e381cf1116229c20d83351eb60a7c14a83cf0e4a198202cc0470216006c0028035002e02845da4047808e1ac43138066808f0d6469086570869006e085800506b2011c26981190036189c0414047800a005c023862300b20154335801321f6201a02cc0470c4e188c3068005002e44048c78bbb0cca02bc03284b700b101963c9878d0fde477c7d489c880b3011c3118bbb0cca005c002918f06b24404313860d006a14c425a84870cbe05dc945801500ca3dc405787df0f0a13cc095892a808f011c145853100b200148c791010a8e1a7c00b8359251647b4041802b0036021c1048bbb01da0dbc108902d1f8619f2076c01b002e14c46528005006a0d647cd8f71061637fc0958e09211a03b421483c91e2503b6145869f07ba37bc27a867d0f061eac1608bc0810f0a2c1bd4083821a14c48cc888b052e020a02cc039008f005c3358055000a004c340804721f61a32023c53106b2466434f8017223a19f437d8b45008e0a2c0e78def08350016002911d010e042c65484d3002e01645dd80e9176a03b428d89c881db08745e040af977602bc17680e8815f05b483e896680b3001488e80871952134c08584b7002e015434387d1015e1a9c02c40af8cd629648ab8fdc810f0d641ae8ca909a6042c030407599620e62030c23302f10096236840e800b001465483c9004a0fac6f585f7008f042c08280870071009629880610bed001682983590a6232a4269800502160f5423a82330335005e012801708da11d41ac810d020a13b416280471b4a17041e4914c808f07448f5802302fe) (ReplayFast.packedGroup 6 0x6240cb80170516003c012807b03d24ae47c8874921fd0326007800501910626001803f032e0164031821d002d03260a28185256500fe00b803d007e050443b800302aa016404cc21d006500fe0aa80d302aa0514959800f0516488c0c2809925720a1487f8749007e18a47c8862b019236b468181ef1b39061600780390c51060e03d801683033b0c2778df4813f052c04f417f89ce14d20bcc4e707e900d6282803482ef141c01a41738a1200d20b8c50b006905b61f48034828f051c01a416b87da00d20afc4fb0069055e2a280348293052401a4143828600d20a9c4950069054624b8034829b14a401a414b8a4a00d20a2c5230069050634e8034816f0a2405b40198fd2006201cc30f007104fe32c8236827314e478f86bb05a61b0203cc51d00f103fe861910681fb159c0f440ed8ace000a02cc059004e148403e405980b203b4001813901f903b600b813f037e03b4031851f00b903b607e80ed01fe1a741f1413f81fe1a7407e80ed204a1e643dc85b3027e147c1f18062827f0f8c02e413981da016464580fe81db03b402c806e82670184179804e824700ec013411f8976046a001c003177500ee001803a8073000c01c411b800624fa069c00301a50466001859e8213000c1bf41038006078207fc00304450246001809081fb000c85540fb80064ba207cc0031b550276001809c81eb000c88a40f18006440a076c00321e903a600184e481bf000c44340dd8006214a06ac003104102fe00188c88167000c44e40af80062e22051c003154d02560018af6810f000c5da408380062d52040c003151d01f60018b6080ef000c5b8407580062212038c003135d019600189da80c7000c4b3406180062a6a02ec003146d015e0018ab480ab000c56e4053800629ca027c00315d5012e001886a808f000c43440418006263a019c0031485009e00189c8804b000c4bd401f800626f200dc1d91901005e0018bc08027050401a400d891e00d2005c52d2565000e001801303be003408580130bb2005c009800d0016000c0f182c5031a01f403a40178cd6003400580250036003c002801680371764009c0030b6200340858003001a003c00281e3002619ac005867f00360c1400f8017835e443400b8fdc803f1a7455f81c7053e222c33e8dee8037004c001800d03c619fc00d80271bd6012c33e828b06c1006e00181e3038e021a009c003001a003c0f1800b237e17bc009801f008200cc86f86b10bde46fc0138deb054201c42ef801a8083007c006800300160184009800f237e17bc019c2950a8e1fd4767401f82160036001800d001619fc00781e30bde0a84230401b8bde497462788b3189a0e0c93d400d8036002c037800d003e0094779904307421f3420b8f1f0972282410f89f4803f003400d80030b622d3416a89f71b26282a006c0030b62007c00d800b000600340208181008e2d340198a52808f060400682d5006612e452840338d3e003c0f1803322b20d6c01a8c67004e08ea020d0430faa1b4c0208b4d144e4a645294041a0861f5436982d509721d5c528401f8036002c03786630062410c3e787d50f52009400680631aee1e4c07e8f53080d006e0078003058a0044315800b0cfe004c26f8ecc802f09fc8f9400b8006078c0128041003e320c2d48197003619ac005800f0066005c8868fdd21820a846dc81570e9237da020c00303c6003c05184d300260a840fe401f8cd6000c0cb80250016003c0198017221a3f7402082ed003d010601a866b0006065c012800b001e00cc00b910d1fba078c0e3804105be0152020c66b1fba06ec00783930d8e410c3e68f1f0faa1b4c38c87cf1f9e1dfc2a9827d04ee015435e90010c6e14fc8eb817b0536011c0fa8053039a01043b3872108d60f7c0278f390c0a16143e94047a0861f3478f866b1fba015480086bd02f614fc3ea86d30c6e1f3c7e7877f00ae1d9c2358047009e04ac87f4055880e1a1447b404f87be3ca43228604808f19ac7ee89810d0a035200bc62306b64344949400b83c606ec00786c720861f5438c80170c4610d47c6800b03ee060a00bc6a30d4e078c0e38033001e011c0dc84d3002637ac70280171031011e1ce84b9227100962d880028037000c00d81e3190616a42d6910d0a46410c3e68f1f0faa1b4c007801f10223c9431b90010272116429b92fb07a9007e25c89c68037322c001c00f00aa011c00d801f000a000c58b8025009e0cba012c025000a33445b28e0e809f004c00d8047000a007c00192a1009e14dc8f88189255a1fb402586691ac21a0462787cd05e21b5a027c01b003e011c00280032542013c62d92ad1bc60542027c0810036007c023800500062c5c9508cd100aa00941fa83f1017e052c02790f31c1d015600d801f004a19fc503803d01d20bb44e14047803e006c012800f0726011c4db8fa3173622640af4047804a011c4ef84b912c1011e012851f147a0bb470786151771006e04180470d3e006c82187cd1e3e1f5436987cf1f9e19ac00f80250cfe400430782d50c6e1af429b845905e21fa400786c707c6475c77481930332000c495829b02e60724627821703f208f462a8c8305862c940a690ed02a61072023c01f0036003c82187cf00aa011c6df855320861f3478f87d50da619ac01284e700ba219480082df0c6e1af413e82770876)) (q (ReplayFast.packedGroup 6 0x159c001800b0516005c2bf8107044100a6339800b008e020c01880cd016603cc3c38f87005204ca023c02d0ace000c005805b01be011c00c80511ee1011e03a807700de19cc0798055008e0bcc143821f0ede09743c387f103ae075422f84690e52046c98182ab191e0454075833b068a06d202dc02d125a159c00192ed0afe005a023c7ef0f7203cc31b821f02110106320864302c500b604e81e90146002c80f8647005a0154577859d00b500b6079828b030500a629c80188037002c333863f20ba020c0e58567020213b40f48031024e0182005c6270016199c82e81cb0ace13b40f480e50c56006c030400b801602141ee80a7257201040b3804700ca01fc016802902a603a2016c02d02a2017a032c041002e002c04283dd014e4ae4313919d022e06ec0e5845923ba000a023c62703921352020c08507ba029c313800f00820f8c239814f1faa1ed40ce8f688083005c03d81bb0396000c04283e10016029c02c862701e6095c8128c6f0eb61fcc3cb8799012e1ee431c827d00ca14e409c86bb0d820104023812d121609e4790406595de0bac032407b802e13b400580a70c4e046c03d809300061e8404bc21f03e645a2049c56703d203c40ec80c680f7009402980571eda0182005c08507ba029c95c8627001e03cc145803d0016005c04980c50182014408d80030ace07a403d80bf09760182049c01705161fa40b380190392072c00180931bfe0b9c0bb82f103f2118a049c1670fd2051c0a4802d069a0e440568cdc810b024c04287e90032072c00181bb0752005a042c0a700b203cc0428017012a0bac3e18dc50f56000c62880fc810b029c0208017010a009427681bb03960ea4001408585e6407c33981e9010a03b2049c0a700b2189c00780f3012e024c00f8041015203bc1f184730a5a000c00b857f1b8a13dc1d480ff249e0b4c0dd827503d6067436784ed01ce1bd2054c0650f5a005a04bc0a70c4e0a2c01e800b018a0304028801700061eb405f80fc8127029c02c80f3012603bc00180170afe37146f382eb0f5e1ecc7e7804f008e1e6c3c287b9108e4094827863909ee069c19d8345037a10ec0688277025a04bc0da409380b203cc0498031009e14e41758f3f01ad024e04982eb0161024e07987c901261df40988096814f005c05380a900050426577846500a903be007887701de44740ce84e88203159c04e40ffa27e04ea079c60f002d03be23980ee808b040402240e9a57a05ca071c57f01c618dc82787b908024c32071c40507f9027e0a686b680bf03cc0b9404582e6459c01a40198032003c00b809f0ace00e40f4805f0ce207e42c080390516183c07f91490f561fcc35e82f11bfe1d24022884b1d2502fe02b860f00f5027e14582a3000603a405f809f010e0a2c086800f06d606e204fc00f000a01f40a580170afe003c04f81f904163e3c8b887b322de1e4425b9262813f154c276887f001e0014145810d001a005c151801905c20bc4183824901364b6404f83dd204e181205fc00309da005c00c805f03f202fc0718108822f189c0b3842e81c703a4001801702361c0405784bd02523e3c7e787b901c61d6a084c7af1f1d02fe0fc8017000615fc074828b0d3e02fc1f18109020e02ba084c87f0441041e3cd923500f902fe2bf80bf00ae3a343398ed702f603fc17a86390c6e09f421d81c481ff1ee43db8fcf1e3e03fa07ac0f5002e07a41458cce816b0a2c95c90ff05fe02d2080c0f3257a1e8c65840f783d2129c00b40d7834e13d4098801e819b119401840b1823e2bba04bcaef1082013a049c51120cd02363b68019832e0062042c6bd1fa2379a00cc0970032189c86e83190816033200cc097029a050c00c809302e602c407b401982020bc404b8143011a065485e80190006042400b83dd010a426c86590ef17ea07a40b5844d01ae004c328865b02423d5c2f541018032000c0848017012e05340a182e30cbe05cc01a80d707ba14dc87481e8812f025c0438017225e01f207bc15302a2041c09040d7829a023485e8173006a426c8659167089a00ac2c690e5031d03360c88143011a065409a80c302da024a064c1811d79024e0a1814d02ed014600b860f0516014462782e701760bc40b2824904ea03c43de4051802e183c0fc875b1f1e35bc3d78fcf0f4e1ee46bc863904ea07ac0f8911903d20b148f680511002076c7344051801e0b148f680930432032411f8051023a0ef46158e5f1a3a3672028cd2f19ea172468e805081933e74128409385161a7c31380050126045c4008d2f01ee171a062c0970542030614582a3050202ec0dd800303f21d6c00b40bb830e0b9c05ac0f3240502b610480c1051602b405d40978fd20a2c3138097020e040487b8d73001e11b423a813d016a030c4a08265104902d64278186813b027400780090c4a03248d081b7032e031495c80d6813b0274004862501924684959819903262fd4061820901990276004809d0396051204ec1e9002e160405a8009001e06dc062853702ae027427880c703b2020416284e0828b07a400b8581001e11c400480c50c4a1b1c31581890caa162461f814502f2115c1ba86710b7a1e947e7815900f9062623886251d0e16d4902822f06a2115c0bc81448193072c004c5f70c563b4c16282a120a6002201fc03d007e0514959860d0192) (q (ReplayFast.packedGroup 6 0x6c4000827301b5001e00180050d8a0c6c1338ea2800b000c00582f10d8a0c6c070800d000e0014008801302b600541338ed0802b000c005845d0d8a0bc400680070636038400280110026056c768844f0c65004e001800d00850046001800f0042135c008814d0026197c14780348027000c00881410d8a027c306814d0026055422e80070896003467b800f0042180400584d700de0bc418d80e1096e0a8c00a81bb00da05840b48283243605d401a825304ce121c3288333044a22cc1e283c90032005c25187730f3a067c0068aa08033000c22e800708961b140068601003a0bc42d080ab01b201ac03482a70196374404486e317d5005e00186c5152a0b7454b401180061b14178831b01c2002c58f828300061b14178831b0016003c0108f7502821174003844b04323d3c00b82a3104e090409f83c90021005e00186c505e20c6c0a08007048632840af800300160bc4362831b001e00847ba80072456135c856927880233ac47638ebb1a3a36ea003c0030d8a0bc418d800f0042135c0058017163e4a449158011000e05c432f8151054641940e4810e800f000c36282f10636001c00b800f0042135c005801b02fe1adc58f80e100320a0c1218bf3005e091411c821907724a447ba845d1e9e0f24033800d0c020f3c90d83c50eaa05bc915801d00d6097c2bc80c91b66033c08881ed1b21006e001800f00421b1417880070636090400c83c50aa100662b68002802f005c00c814c802f000c007802109ae0a3c0058017005a05dc00cc0030016005c01686c5001a0bc418d826708ba01ac768811303b2056a00bc0030d8a0bc40c8845d001a33dc007831b01c2030c00b838124be0a0a00bc0030d8a0bc418d80e10506000c178800708ba003467b800f0042497c00a865305520f14112401580061b14178831b0546090c024401180061b14178831b01c200dc007400d8436000a005c1e5000500260108002800b00b411440038016003c01c80030012003405081e90afa042c01e8091000a03ec02c84ed037606aa006c009058a002c0078039001a12442ed858d01490036004800b021600f40078005016e0034025803b01a90026008800b001e00e40044011801e005404680110016001401c8003002e040c00c801b00660164145866505da1f0c3ef86030e2205740df812b21b608c200dc08d00b2002c01c801b000500660088015011a006200dc21d00c50066005800f000a034a00ac00b001e001401c81030006199400c40118016003c0028039020600440018665002a00660858059004e025491780a2802b002c01c801700061fa41458015003206ec43f826e802b0054005810d0fd245ac00b810522e2222c55b8383066e0f743d68086802b002c011828d0386042c00d800b021600ac002800d02460252006c14b001a0112008c00b001e009400b801120a60d8c002803902060052008c01f0d8e002c43f800f0072000c025885d01ba00440be401583260664005800f0072000c2bf84d30216001400a80230386026c0478313049207e41038607115a04dc48387af083a1e6c8da4025801e14ac01c800503420d8c015892f000a05040bc905314e9007e005852b0216003c00292b3030a002c3f483630516070c00dc20b01760062008c57f0cca1e643e2926510c5002e007800b00620b1401f80110036199c65f805d188a2fec13d8c9a803700c400782c5007e00440f486711e2e007c166800b004a024400d80f30fd61fe402682f10a6e1acc3638f6118524a3c014403f80620a24162800b004a4192018c01f01460bcc00582cd10fe0094048801b01e61fac33380ae804b009400b402981e200d2012c025005100b605e8f96804b009400f801b001e03cc26f892d00620ba40fd802d000644743158ce901ed00c60058032805b0ba43054029804a007c166800b005a137c4968031007e00a48bf820f230a38ac73381eb1d2d00fe49684df003e0b34005808b04e618ac133827103fe00fc07c81fb04f639b201fc2cd1cf23b540fd81188063009400584df003e00b400d800f042600a43158c2b0c620e1480d85ef0132000a016c00b1b1a084c81680298016137c4968e7b03f600ca012c0170016006c0578033043a00940778002804b002c00f80f30cce00cc03e82e903f609ec03c401f812a002c019801f001e023400580af0cce03cc07a80250006447413d80292486009a014c0f30f7218ec232807c804b005c00d821c803f02340058087016a00fa00dc06f032e0162005c0170036009427681cb000606ec01e800b0eb64774014806f021231bc168801f245900a601284ed0396000c0dd90250f32006c162800b0d8e05f400fc04100f9006e01284ed0396000c0dd803d0036002c0798083009e005c8ee80e3024a03341758197003d009601281bb0396000c01480610ce6005c3ad922d03f20bc462781328053028c01480250396000c0dd867305e648b400b4029814600940e580030376002c01480550ce60a2c1378016805300940dd81cb000601cc3cd8041012a005c1458220804b002c0168567000600a403080810062014c00b8061068614742af864908ca0bac02b8197004900c606e8081003202e400b4029805a00a401880af032e159c001801b001603cc0238017068619cc23c82f30129011e02c8071245e0152018c0af0ce6) (ReplayFast.packedGroup 1 0x305960034001845d0226003c00085b90c55000600385b903ce00047698009079e0014751830d01b5001e003826520a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32195 : (runProg 6 (evenMask 217) (s32195,get4 s32195 0) p32195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h43 h52 h55 h56 h63 h64 h74 h76 h80 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,(R (R Z5226 u43 43) u107 107),Z1046,Z1046⟩,⟨Z1929,Z5988,Z1929,Z1929⟩,⟨Z2729,Z7497,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4529,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1222 96),(R Z5450 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2080 u120 120),(R Z6445 u55 55),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7695 u28 28) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z4804 u43 43) u76 76) u107 107),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u96 Z1584 96),Z5564,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2336,Z6727,Z2336,Z2336⟩,⟨Z3434,Z7834,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4969,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1792,(R (R Z5754 u43 43) u107 107),Z1792,Z1792⟩,⟨(R u57 Z2518 57),(R Z6880 u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z1965,Z6068,Z1965,Z1965⟩,⟨(R u62 Z2792 62),Z7541,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,(R (R Z4590 u43 43) u107 107),Z298,Z298⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5475 u43 43) u107 107),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨Z2157,Z6508,Z2157,Z2157⟩,⟨(R u62 Z3189 62),(R (R Z7739 u28 28) u52 52),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4850 u43 43) u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z5664,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2368 62),Z6806,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3524⟩,⟨⟨(R u1 Z823 1),Z5002,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5781,Z1829,Z1829⟩,⟨Z2590,Z6978,Z2590,Z2590⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4332,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R (R Z5281 u43 43) u107 107) u117 117),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6240,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4628,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1392,Z5522,Z1392,Z1392⟩,⟨Z2257,(R (R Z6568 u28 28) u55 55),Z2257,Z2257⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z7759 u28 28),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z632,(R Z4877 u76 76),Z632,Z632⟩,⟨Z1726,Z5691,Z1726,Z1726⟩,⟨(R u63 Z2417 63),Z6834,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3620⟩,⟨⟨(R u20 Z880 20),(R (R Z5022 u43 43) u107 107),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1856,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1856,Z1856⟩,⟨Z2640,(R Z7026 u55 55),Z2640,Z2640⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4392,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5308 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,(R Z6364 u28 28),Z2041,Z2041⟩,⟨(R (R u121 Z2964 121) u122 122),Z7623,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4742 u43 43) u76 76) u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1495 u94 94),Z5543,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6672 u55 55),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3359,Z7808,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u74 Z679 74) 80),Z4931,(R u80 (R u74 Z679 74) 80),(R u80 (R u74 Z679 74) 80)⟩,⟨Z1754,(R (R Z5723 u43 43) u107 107),Z1754,Z1754⟩,⟨Z2482,Z6857,Z2482,Z2482⟩,Z3670⟩,⟨⟨(R Z964 u84 84),(R Z5047 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,(R Z5848 u117 117),Z1885,Z1885⟩,⟨Z2660,Z7265,Z2660,Z2660⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4024 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1051,Z5230,Z1051,Z1051⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨(R (R Z2743 u55 55) u61 61),(R Z7510 u52 52),(R (R Z2743 u55 55) u61 61),(R (R Z2743 u55 55) u61 61)⟩⟩,⟨⟨Z267,(R (R Z4553 u43 43) u107 107),Z267,Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5456,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2089 57),Z6460,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3105,Z7707,Z3105,Z3105⟩⟩,⟨⟨(R u74 Z484 74),(R (R (R Z4817 u43 43) u76 76) u107 107),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5570,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2346,Z6757,Z2346,Z2346⟩,⟨Z3443,(R Z7844 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),Z4973,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),(R (R Z5759 u43 43) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4209,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨Z1971,Z6092,Z1971,Z1971⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7562 u52 52),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4598 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z5482,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u74 Z2166 74),(R Z6528 u52 52),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7743 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z4859 u43 43) u76 76) u107 107),(R (R (R Z572 u10 10) u16 16) u28 28),(R (R (R Z572 u10 10) u16 16) u28 28)⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2384 126),Z6813,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575⟩,⟨⟨(R u65 Z843 65),Z5006,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),(R (R Z5791 u43 43) u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2599,Z6988,Z2599,Z2599⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4340,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),Z5287,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),Z6252,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4665,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1427 96),Z5526,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2261,Z6592,Z2261,Z2261⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z644,(R Z4889 u76 76),Z644,Z644⟩,⟨Z1735,(R (R Z5708 u43 43) u107 107),Z1735,Z1735⟩,⟨(R Z2449 u107 107),(R Z6840 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3637⟩,⟨⟨(R u90 Z907 90),(R (R Z5027 u43 43) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1861,Z5821,Z1861,Z1861⟩,⟨Z2645,Z7185,Z2645,Z2645⟩,Z3839⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4413,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1167 71),(R (R Z5422 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2050 56),Z6392,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,(R (R Z7632 u52 52) u55 55),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4769 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),(R Z5547 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2297,(R Z6697 u55 55),Z2297,Z2297⟩,⟨Z3376,Z7812,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u74 Z689 74) 80),Z4952,(R u80 (R u74 Z689 74) 80),(R u80 (R u74 Z689 74) 80)⟩,⟨Z1759,(R Z5728 u117 117),Z1759,Z1759⟩,⟨(R u80 Z2489 80),(R Z6861 u52 52),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3691⟩,⟨⟨Z969,Z5211,Z969,Z969⟩,⟨Z1899,(R Z5864 u117 117),Z1899,Z1899⟩,⟨Z2664,Z7308,Z2664,Z2664⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R (R Z5249 u43 43) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,Z6016,Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z7515,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z288,Z4561,Z288,Z288⟩,⟨(R u121 Z1274 121),(R (R Z5464 u43 43) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2117 121),Z6476,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,Z7723,Z3117,Z3117⟩⟩,⟨⟨Z493,(R Z4824 u76 76),Z493,Z493⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5582 u117 117),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u62 Z2354 62),Z6795,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R (R Z7851 u52 52) u55 55),Z3456,Z3456⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4991,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨(R Z1817 u107 107),Z5766,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2556 u117 117),(R Z6949 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4221,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,Z5271,Z1101,Z1101⟩,⟨Z1975,Z6188,Z1975,Z1975⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7568 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4604 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,Z5489,Z1373,Z1373⟩,⟨(R u74 Z2177 74),(R Z6548 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u126 Z3201 126),(R (R Z7747 u28 28) u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R Z4863 u76 76),Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R Z5675 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),Z6818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R (R Z5012 u43 43) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R (R Z5797 u43 43) u107 107),Z1848,Z1848⟩,⟨(R Z2608 u122 122),(R Z6995 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3806⟩⟩,⟨⟨⟨Z88,(R Z4356 u117 117),Z88,Z88⟩,⟨(R Z1128 u94 94),Z5293,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),Z6272,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R (R Z7596 u28 28) u55 55),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4680 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1449,(R (R Z5533 u43 43) u107 107),Z1449,Z1449⟩,⟨Z2268,Z6608,Z2268,Z2268⟩,⟨Z3328,(R (R Z7767 u28 28) u55 55),Z3328,Z3328⟩⟩,⟨⟨Z650,Z4922,Z650,Z650⟩,⟨Z1741,Z5712,Z1741,Z1741⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6844 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3645⟩,⟨⟨(R Z913 u84 84),(R Z5032 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1865,(R Z5828 u117 117),Z1865,Z1865⟩,⟨Z2649,(R Z7249 u28 28),Z2649,Z2649⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4478 u43 43) u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5427 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,(R Z6409 u28 28),Z2061,Z2061⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7646 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4775 u43 43) u76 76) u107 107),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1553,(R (R Z5553 u43 43) u107 107),Z1553,Z1553⟩,⟨(R Z2316 u61 61),(R (R Z6712 u52 52) u55 55),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3385,(R Z7822 u55 55),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4957 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5736,Z1763,Z1763⟩,⟨Z2497,Z6866,Z2497,Z2497⟩,Z3710⟩,⟨⟨(R u20 Z982 20),Z5215,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u117 117),Z5934,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2700,(R Z7343 u28 28),Z2700,Z2700⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4080,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,Z5256,Z1076,Z1076⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7526 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z294,Z4565,Z294,Z294⟩,⟨(R u121 Z1280 121),(R Z5469 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u107 107),(R Z6492 u55 55),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3121 u122 122),(R (R Z7732 u52 52) u55 55),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4842 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5656,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u62 Z2362 62),Z6801,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3512⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4995,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1822,Z5772,Z1822,Z1822⟩,⟨Z2585,(R Z6961 u28 28),Z2585,Z2585⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4321,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R (R Z5277 u43 43) u107 107),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z6212,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),Z7581,(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4615 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1388,(R Z5499 u117 117),Z1388,Z1388⟩,⟨Z2253,(R Z6557 u28 28),Z2253,Z2253⟩,⟨(R u63 Z3230 63),(R (R Z7752 u28 28) u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z623,(R (R (R Z4870 u43 43) u76 76) u107 107),Z623,Z623⟩,⟨Z1712,Z5681,Z1712,Z1712⟩,⟨(R u63 Z2404 63),(R Z6828 u55 55),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3608⟩,⟨⟨Z859,Z5016,Z859,Z859⟩,⟨Z1852,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1852,Z1852⟩,⟨Z2613,(R (R Z6999 u28 28) u52 52),Z2613,Z2613⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5299 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R Z6292 u55 55),Z2030,Z2030⟩,⟨(R u121 Z2960 121),Z7608,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4737 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1469 u61 61),Z5537,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2285,Z6644,Z2285,Z2285⟩,⟨Z3351,Z7799,Z3351,Z3351⟩⟩,⟨⟨Z661,Z4927,Z661,Z661⟩,⟨Z1749,(R (R Z5718 u43 43) u107 107),Z1749,Z1749⟩,⟨Z2459,Z6848,Z2459,Z2459⟩,Z3661⟩,⟨⟨(R u20 Z926 20),(R Z5038 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1869,(R Z5839 u117 117),Z1869,Z1869⟩,⟨Z2656,(R Z7254 u28 28),Z2656,Z2656⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4520 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1194 20),(R (R Z5445 u43 43) u107 107),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2074,Z6424,Z2074,Z2074⟩,⟨(R u121 Z3048 121),Z7678,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4782 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u32 32),Z5559,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2325,Z6720,Z2325,Z2325⟩,⟨Z3422,(R Z7826 u55 55),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z723 7),(R Z4962 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5743 u117 117),Z1788,Z1788⟩,⟨Z2501,(R Z6876 u52 52),Z2501,Z2501⟩,Z3727⟩,⟨⟨Z1023,Z5220,Z1023,Z1023⟩,⟨Z1924,Z5968,Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u120 120),Z7367,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1047,Z5227,Z1047,Z1047⟩,⟨Z1931,(R Z5989 u28 28),Z1931,Z1931⟩,⟨Z2738,(R Z7499 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5452,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z6448 u55 55),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7696 u28 28) u55 55),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4806 u76 76),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u96 Z1585 96),Z5566,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2342,(R Z6730 u55 55),Z2342,Z2342⟩,⟨Z3437,(R Z7838 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4970 u43 43) u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1794,(R (R Z5755 u43 43) u107 107),Z1794,Z1794⟩,⟨(R u57 Z2524 57),(R (R Z6883 u52 52) u55 55),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4197,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1084,Z5262,Z1084,Z1084⟩,⟨Z1966,Z6076,Z1966,Z1966⟩,⟨(R u126 Z2815 126),Z7547,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4591 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5476 u43 43) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2159 u10 10),Z6512,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u62 Z3191 62),(R (R Z7740 u28 28) u55 55),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4852 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),Z5665,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2377 126),(R Z6808 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3528⟩,⟨⟨(R u1 Z828 1),(R (R Z5003 u43 43) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1831,(R Z5784 u117 117),Z1831,Z1831⟩,⟨Z2593,(R Z6980 u52 52),Z2593,Z2593⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4334 u43 43) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,(R (R Z5283 u43 43) u107 107),Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z6244,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4644,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1393,(R (R Z5523 u43 43) u107 107),Z1393,Z1393⟩,⟨Z2258,Z6576,Z2258,Z2258⟩,⟨(R u126 Z3302 126),(R Z7760 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R (R Z4879 u76 76) u117 117),Z635,Z635⟩,⟨Z1729,(R Z5694 u117 117),Z1729,Z1729⟩,⟨(R Z2423 u43 43),Z6835,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3632⟩,⟨⟨(R u90 Z895 90),(R (R Z5023 u43 43) u107 107),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1857,Z5817,Z1857,Z1857⟩,⟨Z2642,(R Z7032 u52 52),Z2642,Z2642⟩,Z3833⟩⟩,⟨⟨⟨Z141,Z4396,Z141,Z141⟩,⟨(R u71 Z1161 71),Z5419,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2042 56),Z6368,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7627,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4744 u76 76),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1496 u94 94),Z5544,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6680,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3372,Z7809,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z680 80),Z4932,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1755,Z5725,Z1755,Z1755⟩,⟨(R u80 Z2484 80),Z6858,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3671⟩,⟨⟨(R Z966 u84 84),(R Z5052 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,(R Z5853 u117 117),Z1888,Z1888⟩,⟨Z2661,Z7267,Z2661,Z2661⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4026 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5231 u117 117),Z1054,Z1054⟩,⟨Z1942,Z6004,Z1942,Z1942⟩,⟨(R Z2744 u61 61),(R Z7511 u55 55),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4554 u43 43) u107 107),Z268,Z268⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5457,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2091 57),Z6464,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3114,Z7708,Z3114,Z3114⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4818 u76 76),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u96 Z1639 96),(R Z5573 u117 117),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2347,Z6759,Z2347,Z2347⟩,⟨Z3446,(R Z7845 u55 55),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),Z4974,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z5761,Z1814,Z1814⟩,⟨(R u121 Z2542 121),Z6921,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R (R Z5268 u43 43) u107 107),Z1098,Z1098⟩,⟨Z1972,(R Z6100 u55 55),Z1972,Z1972⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7563 u55 55),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4601 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5484 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u74 Z2171 74),(R Z6532 u55 55),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z3195 126),(R Z7744 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,(R Z4860 u76 76),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5672 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2386 126),Z6814,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨(R u65 Z845 65),Z5007,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1845,Z1845⟩,⟨Z2602,(R Z6990 u52 52),Z2602,Z2602⟩,Z3801⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4344,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1124 u94 94),(R Z5288 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6256 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7593 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5528 u117 117),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2262,(R Z6596 u52 52),Z2262,Z2262⟩,⟨Z3319,(R (R Z7764 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨Z646,(R (R Z4890 u76 76) u117 117),Z646,Z646⟩,⟨Z1736,Z5709,Z1736,Z1736⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6841 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3641⟩,⟨⟨(R u90 Z908 90),Z5029,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,⟨Z2646,(R Z7217 u28 28),Z2646,Z2646⟩,Z3854⟩⟩,⟨⟨⟨Z163,Z4416,Z163,Z163⟩,⟨(R u71 Z1169 71),Z5423,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z6400 u55 55),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7633 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4770 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u62 Z1510 62),Z5549,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2299,(R Z6701 u52 52),Z2299,Z2299⟩,⟨Z3380,(R Z7813 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u74 Z691 74) 80),Z4954,(R u80 (R u74 Z691 74) 80),(R u80 (R u74 Z691 74) 80)⟩,⟨Z1760,Z5732,Z1760,Z1760⟩,⟨Z2491,(R Z6862 u55 55),Z2491,Z2491⟩,Z3696⟩,⟨⟨(R u20 Z971 20),Z5212,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,Z5874,Z1902,Z1902⟩,⟨Z2665,Z7309,Z2665,Z2665⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1073 u117 117),Z5250,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1953,Z6020,Z1953,Z1953⟩,⟨(R u62 Z2780 62),Z7518,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z289,Z4562,Z289,Z289⟩,⟨(R u121 Z1276 121),Z5466,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3118 u122 122),Z7727,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z496,(R Z4838 u76 76),Z496,Z496⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5653,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u62 Z2356 62),(R Z6796 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3458,(R (R Z7852 u52 52) u55 55),Z3458,Z3458⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4992,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1818,Z5768,Z1818,Z1818⟩,⟨Z2560,Z6950,Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4239 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,Z5272,Z1102,Z1102⟩,⟨Z1976,Z6192,Z1976,Z1976⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7577 u55 55),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4606 u43 43) u107 107) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R Z5490 u117 117),Z1375,Z1375⟩,⟨(R u74 Z2180 74),(R Z6549 u28 28),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u126 Z3202 126),(R Z7749 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z615,(R (R Z4864 u76 76) u117 117),Z615,Z615⟩,⟨(R u65 Z1703 65),(R (R (R Z5676 u43 43) u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2394 126),Z6821,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3598⟩,⟨⟨(R u65 Z853 65),Z5013,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1849,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1849,Z1849⟩,⟨(R Z2610 u122 122),(R Z6996 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5294 u117 117),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6276,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z7597,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4716 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1450,Z5534,Z1450,Z1450⟩,⟨Z2279,(R Z6628 u55 55),Z2279,Z2279⟩,⟨Z3335,(R (R (R Z7768 u28 28) u52 52) u55 55),Z3335,Z3335⟩⟩,⟨⟨Z651,Z4923,Z651,Z651⟩,⟨Z1743,(R Z5713 u117 117),Z1743,Z1743⟩,⟨Z2454,(R Z6845 u28 28),Z2454,Z2454⟩,Z3647⟩,⟨⟨Z917,Z5034,Z917,Z917⟩,⟨Z1866,Z5830,Z1866,Z1866⟩,⟨Z2651,(R Z7250 u28 28),Z2651,Z2651⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4484,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1175 71),Z5429,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,(R Z6412 u28 28),Z2067,Z2067⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7650 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4777 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u63 Z1566 63),(R (R Z5554 u43 43) u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2318 u61 61),Z6717,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3386,Z7823,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),Z4958,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z5738,Z1764,Z1764⟩,⟨(R u80 Z2498 80),(R Z6867 u52 52),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3712⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5216,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z5950 u55 55),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2706,(R Z7356 u28 28),Z2706,Z2706⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4088 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z5258,Z1077,Z1077⟩,⟨Z1961,Z6052,Z1961,Z1961⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z7529 u28 28) u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z295,(R Z4576 u117 117),Z295,Z295⟩,⟨(R u90 Z1316 90),Z5471,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2136,(R Z6493 u28 28),Z2136,Z2136⟩,⟨(R Z3123 u122 122),(R Z7736 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z531,(R Z4843 u76 76),Z531,Z531⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5659 u117 117),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u62 Z2364 62),Z6802,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3515⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4996,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1823,(R Z5775 u117 117),Z1823,Z1823⟩,⟨(R Z2586 u52 52),Z6965,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4323,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5278 u43 43) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6216,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 (R Z2902 u55 55) 56) u64 64),Z7582,(R (R u56 (R Z2902 u55 55) 56) u64 64),(R (R u56 (R Z2902 u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4624,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,Z5501,Z1389,Z1389⟩,⟨Z2254,(R Z6560 u28 28),Z2254,Z2254⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z7753 u28 28) u55 55),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4871 u43 43) u76 76) u107 107),Z625,Z625⟩,⟨Z1720,(R Z5683 u117 117),Z1720,Z1720⟩,⟨(R u63 Z2409 63),(R Z6829 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3610⟩,⟨⟨Z864,(R Z5017 u117 117),Z864,Z864⟩,⟨Z1853,(R (R Z5805 u43 43) u107 107),Z1853,Z1853⟩,⟨Z2629,(R (R Z7000 u28 28) u55 55),Z2629,Z2629⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4386 u43 43) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2031,Z6352,Z2031,Z2031⟩,⟨(R u121 Z2961 121),Z7613,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4739 u76 76),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1470 u61 61),(R Z5538 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2289 u107 107),(R Z6652 u55 55),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3352,Z7800,Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u10 10) u16 16),(R (R Z4928 u43 43) u107 107),(R (R Z675 u10 10) u16 16),(R (R Z675 u10 10) u16 16)⟩,⟨Z1750,(R (R Z5719 u43 43) u107 107),Z1750,Z1750⟩,⟨(R Z2475 u64 64),Z6849,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3663⟩,⟨⟨Z943,Z5040,Z943,Z943⟩,⟨Z1870,Z5841,Z1870,Z1870⟩,⟨Z2657,(R (R Z7255 u28 28) u52 52),Z2657,Z2657⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5446,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2077 u120 120),Z6428,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3059 121),(R Z7684 u55 55),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4801 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1580 96),Z5560,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2326,Z6723,Z2326,Z2326⟩,⟨Z3425,Z7827,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4964,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),Z5745,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2507,(R Z6877 u55 55),Z2507,Z2507⟩,Z3729⟩,⟨⟨Z1032,Z5223,Z1032,Z1032⟩,⟨Z1925,Z5976,Z1925,Z1925⟩,⟨(R Z2716 u84 84),(R Z7491 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3981 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4014 u43 43) u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z5228,Z1049,Z1049⟩,⟨Z1935,(R Z5992 u28 28),Z1935,Z1935⟩,⟨(R (R Z2740 u55 55) u61 61),Z7501,(R (R Z2740 u55 55) u61 61),(R (R Z2740 u55 55) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4545,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨(R Z2082 u120 120),Z6452,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7697,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4811 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R Z1605 u127 127),Z5567,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2344,(R Z6754 u28 28),Z2344,Z2344⟩,⟨Z3439,(R Z7841 u55 55),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),Z4971,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,(R (R Z5756 u43 43) u107 107),Z1797,Z1797⟩,⟨(R u57 Z2525 57),(R Z6907 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1086,Z5263,Z1086,Z1086⟩,⟨Z1968,Z6080,Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z7548,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4592 u43 43) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,(R (R (R Z5477 u43 43) u107 107) u117 117),Z1341,Z1341⟩,⟨(R Z2161 u10 10),Z6516,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u62 Z3192 62),(R Z7741 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z555,(R (R Z4855 u76 76) u117 117),Z555,Z555⟩,⟨(R u65 Z1689 65),Z5666,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2380 126),Z6810,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3531⟩,⟨⟨(R u1 Z830 1),Z5004,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1833,(R (R Z5789 u43 43) u107 107),Z1833,Z1833⟩,⟨Z2596,(R Z6982 u28 28),Z2596,Z2596⟩,Z3786⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4335 u43 43) u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1118,Z5285,Z1118,Z1118⟩,⟨(R u71 Z2010 71),Z6245,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4649,Z334,Z334⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5524,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2259,Z6580,Z2259,Z2259⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7761 u28 28) u52 52),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z638,(R Z4884 u76 76),Z638,Z638⟩,⟨Z1732,Z5696,Z1732,Z1732⟩,⟨Z2429,(R Z6837 u52 52),Z2429,Z2429⟩,Z3633⟩,⟨⟨Z897,(R (R Z5024 u43 43) u107 107),Z897,Z897⟩,⟨Z1858,Z5818,Z1858,Z1858⟩,⟨Z2643,(R Z7178 u28 28),Z2643,Z2643⟩,Z3835⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4397,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1163 71),Z5420,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2044 56),Z6380,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7628 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4745 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1497 u94 94),Z5545,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2294 u76 76),(R Z6688 u55 55),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3373,(R Z7810 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u74 Z683 74),(R Z4933 u117 117),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1757,Z5726,Z1757,Z1757⟩,⟨Z2486,Z6859,Z2486,Z2486⟩,Z3675⟩,⟨⟨(R Z967 u84 84),Z5208,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,Z5855,Z1893,Z1893⟩,⟨Z2662,Z7273,Z2662,Z2662⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1060,Z5233,Z1060,Z1060⟩,⟨Z1948,Z6008,Z1948,Z1948⟩,⟨Z2772,(R Z7512 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z269,(R (R Z4555 u43 43) u107 107),Z269,Z269⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5458,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2093 57),Z6468,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3115,Z7713,Z3115,Z3115⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4820 u76 76),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5577 u117 117),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2348,(R Z6769 u28 28),Z2348,Z2348⟩,⟨Z3452,(R Z7847 u55 55),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R Z4975 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),Z5762,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2547 121),(R Z6922 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4218 u43 43) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,Z5269,Z1099,Z1099⟩,⟨Z1973,Z6172,Z1973,Z1973⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7566 u52 52) u55 55),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4602 u43 43) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z5486,Z1369,Z1369⟩,⟨Z2173,(R Z6536 u28 28),Z2173,Z2173⟩,⟨(R u126 Z3197 126),(R Z7745 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z603,(R Z4861 u76 76),Z603,Z603⟩,⟨(R u65 Z1698 65),(R (R Z5673 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2388 126),(R Z6816 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R u65 Z847 65),(R Z5008 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1846,(R (R Z5794 u43 43) u107 107),Z1846,Z1846⟩,⟨Z2605,(R Z6991 u55 55),Z2605,Z2605⟩,Z3803⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4348,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1126 u94 94),Z5290,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),(R Z7594 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4668,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,Z5530,Z1447,Z1447⟩,⟨(R Z2264 u43 43),(R Z6600 u55 55),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3321,(R (R Z7765 u28 28) u55 55),Z3321,Z3321⟩⟩,⟨⟨Z647,(R Z4892 u76 76),Z647,Z647⟩,⟨Z1739,Z5710,Z1739,Z1739⟩,⟨(R Z2451 u127 127),(R Z6842 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3642⟩,⟨⟨Z909,Z5030,Z909,Z909⟩,⟨Z1863,(R Z5824 u117 117),Z1863,Z1863⟩,⟨Z2647,Z7219,Z2647,Z2647⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4469,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1171 71),Z5424,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2057,Z6404,Z2057,Z2057⟩,⟨(R u57 Z3020 57),Z7639,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4773 u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u62 Z1520 62),(R (R Z5551 u43 43) u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2306,(R Z6705 u55 55),Z2306,Z2306⟩,⟨Z3382,Z7818,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z696 74),Z4955,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1761,Z5733,Z1761,Z1761⟩,⟨(R u80 Z2493 80),Z6864,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3707⟩,⟨⟨(R u20 Z973 20),(R (R Z5213 u43 43) u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1908,Z5890,Z1908,Z1908⟩,⟨Z2694,(R Z7322 u28 28),Z2694,Z2694⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4068,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1074 u117 117),Z5251,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1954,(R Z6024 u52 52),Z1954,Z1954⟩,⟨(R u62 Z2781 62),(R Z7520 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z292,Z4563,Z292,Z292⟩,⟨(R u121 Z1277 121),Z5467,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6488 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u122 122),(R Z7728 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z499,(R (R (R Z4840 u43 43) u76 76) u107 107),Z499,Z499⟩,⟨(R u96 Z1650 96),(R (R Z5654 u43 43) u107 107),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2358 62),Z6798,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3500⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R (R Z4993 u43 43) u107 107),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1819,Z5769,Z1819,Z1819⟩,⟨(R Z2581 u52 52),Z6955,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5273 u117 117),Z1103,Z1103⟩,⟨Z1977,Z6200,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,Z5492,Z1378,Z1378⟩,⟨(R Z2183 u122 122),(R Z6553 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3207 126),(R Z7750 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z620,(R (R (R Z4868 u43 43) u76 76) u107 107),Z620,Z620⟩,⟨(R u65 Z1704 65),(R (R Z5678 u43 43) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2396,Z6822,Z2396,Z2396⟩,Z3601⟩,⟨⟨(R u65 Z854 65),Z5014,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1850,(R (R Z5800 u43 43) u107 107),Z1850,Z1850⟩,⟨(R Z2611 u122 122),(R Z6997 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4376,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1132 7),Z5296,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6284,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z7605,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4734 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1458,Z5535,Z1458,Z1458⟩,⟨Z2280,Z6632,Z2280,Z2280⟩,⟨Z3337,Z7787,Z3337,Z3337⟩⟩,⟨⟨Z652,Z4925,Z652,Z652⟩,⟨Z1744,Z5715,Z1744,Z1744⟩,⟨Z2455,(R (R Z6846 u28 28) u52 52),Z2455,Z2455⟩,Z3651⟩,⟨⟨(R u20 Z919 20),Z5036,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1867,(R Z5833 u117 117),Z1867,Z1867⟩,⟨Z2652,(R Z7252 u28 28),Z2652,Z2652⟩,Z3862⟩⟩,⟨⟨⟨Z194,(R Z4500 u117 117),Z194,Z194⟩,⟨Z1182,Z5443,Z1182,Z1182⟩,⟨Z2069,Z6416,Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R (R Z7651 u28 28) u55 55),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4778 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u63 Z1571 63),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2319 u61 61),Z6718,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3388,Z7824,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4959,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5739 u117 117),Z1765,Z1765⟩,⟨(R u80 Z2499 80),Z6874,(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3713⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5217,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1922 u117 117),Z5956,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2713 u120 120),(R Z7357 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1078,(R (R Z5259 u43 43) u107 107),Z1078,Z1078⟩,⟨Z1962,Z6056,Z1962,Z1962⟩,⟨(R u62 Z2789 62),(R (R Z7530 u28 28) u55 55),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,Z4584,Z296,Z296⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5473 u43 43) u107 107),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2141,Z6500,Z2141,Z2141⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7737 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4845 u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨(R u62 Z2365 62),(R Z6804 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3519⟩,⟨⟨Z811,(R Z4998 u117 117),Z811,Z811⟩,⟨Z1825,Z5777,Z1825,Z1825⟩,⟨Z2587,(R Z6970 u55 55),Z2587,Z2587⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4324,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R (R Z5279 u43 43) u107 107),Z1109,Z1109⟩,⟨(R u7 Z1990 7),Z6224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z7584,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4625,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1390,(R Z5504 u117 117),Z1390,Z1390⟩,⟨Z2255,(R (R Z6564 u28 28) u52 52),Z2255,Z2255⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7754 u28 28),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z628,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),Z628,Z628⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨(R u63 Z2411 63),Z6831,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3611⟩,⟨⟨(R u20 Z868 20),Z5019,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1854,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1854,Z1854⟩,⟨(R (R Z2634 u52 52) u55 55),Z7012,(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4388 u43 43) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5303 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2033 56),Z6356,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2962 121),Z7614,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4740 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u61 61),Z5540,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6656,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3353,(R Z7801 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R Z677 u10 10),Z4929,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1751,(R (R Z5720 u43 43) u107 107),Z1751,Z1751⟩,⟨(R (R Z2477 u16 16) u64 64),Z6851,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3665⟩,⟨⟨Z958,Z5042,Z958,Z958⟩,⟨Z1871,(R Z5843 u117 117),Z1871,Z1871⟩,⟨Z2658,(R (R Z7256 u28 28) u55 55),Z2658,Z2658⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4526,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z5447,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2078,Z6432,Z2078,Z2078⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7690 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4802 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1581 96),Z5561,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2332,Z6724,Z2332,Z2332⟩,⟨Z3427,(R Z7828 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4967,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1790 u43 43),(R Z5748 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2509 57),Z6878,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨Z1038,Z5224,Z1038,Z1038⟩,⟨Z1926,Z5980,Z1926,Z1926⟩,⟨(R (R Z2717 u84 84) u120 120),Z7493,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4022 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1050,Z5229,Z1050,Z1050⟩,⟨Z1936,Z5996,Z1936,Z1936⟩,⟨(R (R Z2741 u55 55) u61 61),Z7508,(R (R Z2741 u55 55) u61 61),(R (R Z2741 u55 55) u61 61)⟩⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨(R u57 Z1248 57),(R (R Z5455 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6456 u28 28),Z2083,Z2083⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7705,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4814 u76 76),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u96 Z1637 96),(R Z5568 u117 117),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2345,Z6756,Z2345,Z2345⟩,⟨Z3441,Z7843,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),Z4972,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1803,Z1803⟩,⟨(R u121 Z2535 121),Z6918,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z5264 u117 117),Z1087,Z1087⟩,⟨Z1969,Z6084,Z1969,Z1969⟩,⟨(R u126 Z2818 126),Z7557,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4594 u43 43) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5479 u43 43) u107 107),Z1358,Z1358⟩,⟨(R Z2162 u10 10),Z6524,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u62 Z3193 62),(R Z7742 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4857 u76 76),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u65 Z1692 65),(R Z5668 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2382 126),Z6811,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3534⟩,⟨⟨(R u65 Z840 65),Z5005,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R (R Z5790 u43 43) u107 107),Z1836,Z1836⟩,⟨Z2598,Z6983,Z2598,Z2598⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4336 u43 43) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5286,Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z6248,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1424 90),Z5525,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2260,Z6584,Z2260,Z2260⟩,⟨(R u126 (R u96 Z3306 96) 126),(R (R Z7762 u28 28) u55 55),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z641,(R (R Z4885 u76 76) u117 117),Z641,Z641⟩,⟨Z1734,(R Z5703 u117 117),Z1734,Z1734⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6838 u55 55),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3635⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1860,(R Z5819 u117 117),Z1860,Z1860⟩,⟨Z2644,Z7179,Z2644,Z2644⟩,Z3837⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4408 u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1165 71),Z5421,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2047 56),Z6384,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7629 u55 55),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,(R Z4749 u76 76),Z387,Z387⟩,⟨(R Z1498 u94 94),Z5546,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2295,(R Z6696 u52 52),Z2295,Z2295⟩,⟨Z3375,(R Z7811 u55 55),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z685 74),Z4935,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1758,Z5727,Z1758,Z1758⟩,⟨(R u80 Z2487 80),Z6860,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3689⟩,⟨⟨(R Z968 u84 84),Z5210,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1898,(R Z5858 u117 117),Z1898,Z1898⟩,⟨Z2663,Z7287,Z2663,Z2663⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,Z5248,Z1070,Z1070⟩,⟨Z1950,Z6012,Z1950,Z1950⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7513,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z270,(R (R Z4556 u43 43) u107 107),Z270,Z270⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5462,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2115 121),Z6472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3116,Z7714,Z3116,Z3116⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4822 u76 76) u117 117),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u96 Z1641 96),Z5579,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u62 Z2351 62),Z6794,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z7849 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),Z4977,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),(R Z5764 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2548 121),Z6948,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩⟩,⟨⟨⟨Z35,(R (R Z4220 u43 43) u107 107),Z35,Z35⟩,⟨Z1100,Z5270,Z1100,Z1100⟩,⟨Z1974,Z6184,Z1974,Z1974⟩,⟨(R (R Z2874 u117 117) u120 120),Z7567,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4603 u43 43) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z5488,Z1372,Z1372⟩,⟨(R u74 Z2175 74),(R Z6544 u28 28),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u126 Z3198 126),(R (R Z7746 u28 28) u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z606,(R Z4862 u76 76),Z606,Z606⟩,⟨(R u65 Z1700 65),(R (R Z5674 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2390 126),(R Z6817 u55 55),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3594⟩,⟨⟨(R u65 Z849 65),Z5010,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R (R Z5796 u43 43) u107 107),Z1847,Z1847⟩,⟨(R Z2607 u122 122),(R Z6993 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4352,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z5292,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),Z6268,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4679 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1448,Z5532,Z1448,Z1448⟩,⟨(R Z2267 u43 43),Z6604,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3322,(R (R Z7766 u28 28) u52 52),Z3322,Z3322⟩⟩,⟨⟨Z649,(R (R Z4899 u76 76) u117 117),Z649,Z649⟩,⟨Z1740,Z5711,Z1740,Z1740⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6843 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3644⟩,⟨⟨(R u90 Z910 90),Z5031,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1864,Z5826,Z1864,Z1864⟩,⟨Z2648,Z7240,Z2648,Z2648⟩,Z3859⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4472,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1172 71),Z5425,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,Z6408,Z2058,Z2058⟩,⟨(R u57 Z3022 57),(R Z7641 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4774 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5552 u43 43) u107 107),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2310,(R Z6708 u55 55),Z2310,Z2310⟩,⟨Z3384,Z7820,Z3384,Z3384⟩⟩,⟨⟨Z705,Z4956,Z705,Z705⟩,⟨Z1762,(R Z5734 u117 117),Z1762,Z1762⟩,⟨(R u80 Z2495 80),Z6865,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3708⟩,⟨⟨(R u20 Z976 20),Z5214,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1919,Z5926,Z1919,Z1919⟩,⟨Z2695,(R Z7333 u28 28),Z2695,Z2695⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4076,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1075 u117 117),(R Z5254 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1956,(R Z6028 u55 55),Z1956,Z1956⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7524 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z293,Z4564,Z293,Z293⟩,⟨(R u121 Z1279 121),Z5468,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z6489 u55 55),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3120 u122 122),(R Z7729 u55 55),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4841 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5655,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u62 Z2360 62),Z6799,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3510⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4994,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1820,(R Z5770 u117 117),Z1820,Z1820⟩,⟨(R Z2582 u52 52),(R Z6957 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z6208,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),Z7580,(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4614 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨Z2242,(R Z6556 u28 28),Z2242,Z2242⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7751 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z621,(R (R (R Z4869 u43 43) u76 76) u107 107),Z621,Z621⟩,⟨Z1706,Z5680,Z1706,Z1706⟩,⟨Z2401,Z6824,Z2401,Z2401⟩,Z3602⟩,⟨⟨(R u65 Z856 65),Z5015,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R (R Z5802 u43 43) u107 107),Z1851,Z1851⟩,⟨(R Z2612 u122 122),(R Z6998 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1135 7),Z5298,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,(R Z6288 u52 52),Z2024,Z2024⟩,⟨(R u121 Z2959 121),Z7607,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4736 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z5536,Z1461,Z1461⟩,⟨Z2282,Z6636,Z2282,Z2282⟩,⟨Z3341,Z7798,Z3341,Z3341⟩⟩,⟨⟨Z660,Z4926,Z660,Z660⟩,⟨Z1746,(R (R Z5717 u43 43) u107 107),Z1746,Z1746⟩,⟨Z2456,(R (R Z6847 u28 28) u55 55),Z2456,Z2456⟩,Z3653⟩,⟨⟨(R u20 Z922 20),Z5037,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1868,Z5838,Z1868,Z1868⟩,⟨Z2655,(R Z7253 u28 28),Z2655,Z2655⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4518 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5444,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2071,Z6420,Z2071,Z2071⟩,⟨(R u121 Z3046 121),(R Z7659 u55 55),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4780 u76 76) u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u63 Z1572 63),(R (R Z5557 u43 43) u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2320 u61 61),Z6719,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,(R Z7825 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4960,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1787 u43 43),Z5741,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u80 Z2500 80),Z6875,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3715⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5218 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z5964,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7360 u28 28) u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4108 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5260,Z1079,Z1079⟩,⟨Z1963,Z6060,Z1963,Z1963⟩,⟨(R u62 Z2790 62),Z7539,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z297,(R (R Z4589 u43 43) u107 107),Z297,Z297⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5474 u43 43) u107 107),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2147,Z6504,Z2147,Z2147⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7738 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4849 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),(R (R Z5663 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2367 62),(R Z6805 u55 55),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3522⟩,⟨⟨(R u1 Z817 1),Z5000,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z5779 u117 117),Z1827,Z1827⟩,⟨Z2589,Z6976,Z2589,Z2589⟩,Z3782⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4328,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1112,(R (R Z5280 u43 43) u107 107),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R Z6232 u55 55),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),(R Z7586 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4627,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,Z5521,Z1391,Z1391⟩,⟨Z2256,(R (R Z6565 u28 28) u55 55),Z2256,Z2256⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7757 u28 28) u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z631,(R (R (R Z4874 u43 43) u76 76) u107 107),Z631,Z631⟩,⟨Z1724,(R Z5689 u117 117),Z1724,Z1724⟩,⟨(R u63 Z2415 63),Z6832,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3613⟩,⟨⟨(R u20 Z877 20),(R (R Z5021 u43 43) u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1855,(R (R Z5809 u43 43) u107 107),Z1855,Z1855⟩,⟨(R (R Z2635 u52 52) u55 55),Z7018,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z5305,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2038 56),Z6360,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2963 121),(R Z7617 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4741 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,(R (R Z5542 u43 43) u107 107),Z1487,Z1487⟩,⟨(R (R Z2291 u76 76) u107 107),Z6664,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3355,Z7804,Z3355,Z3355⟩⟩,⟨⟨(R (R Z678 u10 10) u16 16),Z4930,(R (R Z678 u10 10) u16 16),(R (R Z678 u10 10) u16 16)⟩,⟨Z1752,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1752,Z1752⟩,⟨(R (R Z2480 u16 16) u64 64),Z6856,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3666⟩,⟨⟨Z961,(R Z5043 u117 117),Z961,Z961⟩,⟨Z1879,Z5845,Z1879,Z1879⟩,⟨Z2659,Z7262,Z2659,Z2659⟩,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4528,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1210 96),Z5448,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2079 u120 120),Z6440,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3071,(R Z7693 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4803 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1582 96),(R Z5562 u117 117),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2334,Z6726,Z2334,Z2334⟩,⟨Z3430,(R Z7831 u55 55),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4968,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1791 u43 43),(R (R Z5753 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2512 57),(R Z6879 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨Z1044,Z5225,Z1044,Z1044⟩,⟨Z1928,Z5984,Z1928,Z1928⟩,⟨(R (R Z2718 u84 84) u120 120),Z7494,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3992 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32195 ok32195)
