import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 1117009263874179112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698537163) (lf 792724801734443046) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 999906875724562452) (lf 1974509) (lf 1974509))) (node (node (lf 95118293082253) (lf 94567060275244) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 7822284278442500816950) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 909815090625380360) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 855785094605422618) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1319063) (lf 1035944469373550603) (lf 1319063) (lf 1319063)) (node (lf 9076653869361651925142) (lf 8855473085556978401338) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 127557308121096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7305793448880598712356) (lf 3178785) (lf 3178785))) (node (node (lf 1297071879269629980) (lf 9150449837458353291292) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4765294659) (lf 1080990361923141704) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 855785093665898508) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 127556503666756) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 1117021358502264872) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832771269) (lf 891789696731021320) (lf 14832771269) (lf 14832771269)) (node (lf 62129856716849) (lf 7305604289999667413014) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 981884783653765174) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 8412670160794827784246) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 855775192826560520) (lf 14698569875) (lf 14698569875)) (node (lf 16510599358) (lf 828753601639006240) (lf 16510599358) (lf 16510599358))) (node (node (lf 120407060603027) (lf 1026943869403299936) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 8265096213702441074752) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810589) (lf 936825693675880460) (lf 1810589) (lf 1810589)) (node (lf 3244331) (lf 792724801264680998) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 8486466129995403804700) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9150621005030519259220) (lf 1613893) (lf 1613893)) (node (lf 1044961022799544484) (lf 693636807732150292) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3424599) (lf 7674737351848366751806) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630618117) (lf 837755301926486044) (lf 4630618117) (lf 4630618117)) (node (lf 1351106279510409228) (lf 963864884029227052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376005711) (lf 122052099080200) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7231916392896497319958) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 1035930178205564986) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 9150593966940080570422) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 882802288551657480) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 101165808074784) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 1080990363735162982) (lf 88521223397517) (lf 88521223397517)) (node (lf 34638576148527) (lf 8855473088855513284672) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265145767599913156766) (lf 7305604284502109274124) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359035) (lf 1044943976341749798) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 8855491083462813499420) (lf 1351717) (lf 1351717)) (node (lf 47833655337027) (lf 8486529214475047567450) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 101165807435796) (lf 135805189808295) (lf 135805189808295)) (lf 3514795))) (node (node (node (lf 1188989884648439812) (lf 9060286504) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288719399) (lf 8412697176895033917484) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412361) (lf 720660604922314760) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 1044943975268007958) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 117656804573256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578646) (lf 1008908577555415098) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950551) (lf 936853181466918920) (lf 16711950551) (lf 16711950551)) (node (lf 3178773) (lf 7674593222366639472676) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 774704902646890524) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 1117010363385823304) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 7453223273088327909388) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3547567) (lf 999900284157935664) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 1116994970222805032) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 8855491123045232099428) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 999890383049900052) (lf 1925227) (lf 1925227)) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 1026940568519524392) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416439491) (lf 107764488511556) (lf 120410416439491) (lf 120410416439491)) (node (lf 1941677) (lf 936857579513495572) (lf 1941677) (lf 1941677))) (node (node (lf 11611119757) (lf 1116987273641295879) (lf 11611119757) (lf 11611119757)) (node (lf 62126769446959) (lf 9150449851752004452406) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839151171) (lf 87968312459272) (lf 5839151171) (lf 5839151171)) (node (lf 16712130793) (lf 127555698114586) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269787) (lf 981902375839809622) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 9150666026733141884986) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253801626) (lf 675616911396077580) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326241) (lf 8191246171619522560036) (lf 3326241) (lf 3326241))) (node (node (lf 1297089473536073756) (lf 1008892084880998428) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 6644359235) (lf 1117024657037197384) (lf 6644359235) (lf 6644359235)) (node (lf 1603345245797105700) (lf 127555697999884) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3178833) (lf 999907981276201030) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 100064618266635) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 8264961094718503436332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15906513037) (lf 127552744161288) (lf 15906513037) (lf 15906513037)) (node (lf 202317723467824) (lf 7674566193072293806102) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302663) (lf 1053942377691824182) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880044) (lf 8043744286519220420662) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531287650685304900) (lf 936839987327189000) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227907) (lf 1044926383752790048) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 1080987064931844192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 8412679173491640680512) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001951) (lf 5682272791614206427148) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391789) (lf 909828290939273254) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 8634058096983858167836) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8265123247394833252438) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365639) (lf 999881586956746772) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 1044949475913236548) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 963856091224653852) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1035922479140896812) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 720658405899026440) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 882806692101259286) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 105562176553024) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 9150611981338590085174) (lf 12550824083) (lf 12550824083)) (node (lf 14967038151) (lf 127555160375304) (lf 14967038151) (lf 14967038151)) (node (lf 3178765) (lf 7674728328156437577760) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084556) (lf 1080992560946429959) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732412989545260630046) (lf 963886874261880904) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556818464) (lf 6493974566855176880140) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506491) (lf 7305703380186586021930) (lf 3506491) (lf 3506491))) (node (node (lf 88255274378863047984037892) (lf 954857684640038952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9150639022727563657306) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108013067185733798) (lf 936836688792256532) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457381))) (node (node (node (lf 106507) (lf 123154362794024) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 8634085127377715462188) (lf 4228243499) (lf 4228243499)) (node (lf 1513262256791076936) (lf 891797393312530440) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7986667575) (lf 6125039693076896153626) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832446984211) (lf 126452897726536) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091751) (lf 1080966172667084858) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040021) (lf 999906875724562440) (lf 2040021) (lf 2040021)) (node (lf 3162391) (lf 828759099465662500) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 819740898920677404) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 1053962166686400584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 7305658327697637818380) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 7674728336952530599984) (lf 3227973) (lf 3227973))) (node (node (lf 56628003266595) (lf 1116998268757737512) (lf 56628003266595) (lf 56628003266595)) (node (lf 40136939708425) (lf 9150639029324633423974) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630361895557480490) (lf 891806189405683732) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 1053965465221333032) (lf 1400875) (lf 1400875)) (node (lf 14832771275) (lf 693631310173929480) (lf 14832771275) (lf 14832771275)) (node (lf 62129856897071) (lf 936859778536783892) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385055) (lf 864791193341919286) (lf 385055) (lf 385055)) (node (lf 62126769446953) (lf 1008906378532159542) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 101166075904008) (lf 14430150867) (lf 14430150867)) (node (lf 3113076) (lf 8191246166121964421146) (lf 3113076) (lf 3113076))) (node (node (lf 50031738740763) (lf 1080981567373705302) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184567) (lf 1008911876090298432) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853205) (lf 747674506507747340) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 828755801064947750) (lf 3211559) (lf 3211559))) (node (node (lf 15100813469) (lf 1080949679992668188) (lf 15100813469) (lf 15100813469)) (node (lf 14161584323) (lf 8634058127770183745620) (lf 14161584323) (lf 14161584323)) (node (lf 128108474425509) (lf 7674728317161321299980) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342673) (lf 127556906319946) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 837764093523214380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990906280788394124) (lf 87963077869576) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 132506789224625) (lf 7305649325995941199894) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695903) (lf 1116992772475125814) (lf 1695903) (lf 1695903)) (node (lf 1080969475564863632) (lf 8634040096878999814198) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 120960574963908) (lf 792726996127137800) (lf 120960574963908) (lf 120960574963908)) (node (lf 3350935) (lf 7231916398394055458848) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 1035953265466703883) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 8634058116775067467840) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321435) (lf 7231799293808627335180) (lf 15101321435) (lf 15101321435)) (node (lf 3178801) (lf 101166210727974) (lf 3178801) (lf 3178801))) (node (node (lf 11476967587) (lf 8634085118581622439964) (lf 11476967587) (lf 11476967587)) (node (lf 14295802051) (lf 8855464093750886432854) (lf 14295802051) (lf 14295802051)) (node (lf 13208400242012121219110) (lf 101165404733460) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162463) (lf 936857581526843462) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 1026906486007955484) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 855766396733407240) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 7305793441184017317910) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 1008911878707740736) (lf 10403111059) (lf 10403111059)) (node (lf 12349489316) (lf 9150639002936354357302) (lf 12349489316) (lf 12349489316)) (node (lf 14430036119) (lf 108863999754248) (lf 14430036119) (lf 14430036119)) (node (lf 3293453) (lf 7674737335355692335136) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1117021359777448042) (lf 2214846491) (lf 2214846491)) (node (lf 12953575599) (lf 1053958868151468104) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 7305631306099873546252) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277119) (lf 999900283755282474) (lf 3277119) (lf 3277119))) (node (node (lf 15369281699) (lf 1116987273641295912) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768226848774) (lf 8855464099248444571744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803303) (lf 891802890870751252) (lf 136905372803303) (lf 136905372803303)) (lf 3408231))) (node (node (node (lf 1155211) (lf 126453166161960) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 8855473077860397006892) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 738678302235164680) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 7231844337501482516506) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256777044239291965446) (lf 128652189450312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642841239) (lf 9150548933142830039098) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905995) (lf 936857579513495560) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 9150404801462079504412) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 1035951066443415624) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1044926382410612748) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 1044943977012838448) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 126450682888232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 108859503460360) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 129758144315562) (lf 936845484885409812) (lf 129758144315562) (lf 129758144315562)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1080989262411497512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906463941) (lf 765688905285599240) (lf 15906463941) (lf 15906463941)) (node (lf 13503521126143666798638) (lf 114356591919124) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187979) (lf 954863182198259723) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 1080963973643829302) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 127554354970632) (lf 14698602707) (lf 14698602707)) (node (lf 2015454) (lf 7010501426313609642016) (lf 2015454) (lf 2015454))) (node (node (lf 85232590957989897410068490) (lf 1035947767908483083) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 1080969471201968192) (lf 2039993) (lf 2039993)) (node (lf 1843421) (lf 855760899175251980) (lf 1843421) (lf 1843421)) (node (lf 3326247) (lf 7305703377987562766374) (lf 3326247) (lf 3326247))) (node (node (lf 12953329809) (lf 8634031075386093895708) (lf 12953329809) (lf 12953329809)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 130307766132901) (lf 1044943974596919308) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473749) (lf 114361558220880) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 131950455947275) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8412580083304722071596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298741900) (lf 107756703088648) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 974965) (lf 7305658333195195957270) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 1008908580172857402) (lf 11879456909) (lf 11879456909)) (node (lf 1499315) (lf 8634058111277509328950) (lf 1499315) (lf 1499315)) (node (lf 65427317907479) (lf 909820588183601160) (lf 65427317907479) (lf 65427317907479)) (node (lf 3547567) (lf 855785095008075808) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 1053968763756265483) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 9150593972437638709312) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 6272586616372495335436) (lf 14967070935) (lf 14967070935)) (node (lf 3359031) (lf 1044942876830105638) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 9150611967044938924060) (lf 12013854883) (lf 12013854883)) (node (lf 14295801989) (lf 9150639020528540401750) (lf 14295801989) (lf 14295801989)) (node (lf 135805324288199) (lf 936833390257324052) (lf 135805324288199) (lf 135805324288199)) (lf 3408225))) (node (node (node (lf 1368199) (lf 1116978478823964700) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 8412679162496524402732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 936831191234035720) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 1044942875756363798) (lf 958565) (lf 958565))) (node (node (lf 945853788618670227) (lf 1116998268757737483) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 30239992635415) (lf 9150449853951027707962) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 15570763784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 1044949473497317408) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1026906483658653724) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 1026938369496236104) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 1044923083875680268) (lf 15101305041) (lf 15101305041)) (node (lf 3408193) (lf 1044949474168406058) (lf 3408193) (lf 3408193))) (node (node (lf 15369281669) (lf 1116992771199516712) (lf 15369281669) (lf 15369281669)) (node (lf 127008023044291) (lf 8855491120846208843872) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957033582820) (lf 101166210138132) (lf 131957033582820) (lf 131957033582820)) (lf 3391851))) (node (node (node (lf 1155085) (lf 136348502523944) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 101165807435784) (lf 16174948497) (lf 16174948497)) (node (lf 16577781975) (lf 7305658335394219212826) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 136348502523976) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322647) (lf 8634085135074296856634) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558295504352788506) (lf 936859778536783880) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 891813892295540772) (lf 3244315) (lf 3244315))) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 106115624272048) (lf 1053967664244621384) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 7305703363693911605260) (lf 15772475619) (lf 15772475619)) (node (lf 3457353) (lf 999903583229689918) (lf 3457353) (lf 3457353))) (node (node (lf 127005875298467) (lf 1008922871206674472) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175256455500754599946) (lf 765696606900404250) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726117) (lf 891817184522125332) (lf 15906726117) (lf 15906726117)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 1026938369496236072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 101166210785318) (lf 14698504387) (lf 14698504387)) (node (lf 16175177901) (lf 127556502716436) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537279629) (lf 963864887586111532) (lf 10537279629) (lf 10537279629)) (node (lf 35737416622125) (lf 8265006136212335362102) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933443) (lf 936836688792256520) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161204) (lf 891813891624452122) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1515671) (lf 1080980467862077524) (lf 1515671) (lf 1515671)) (node (lf 9076626847213796245654) (lf 9150620990736868098106) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 114356591919112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7674728330355460833316) (lf 3211553) (lf 3211553))) (node (node (lf 1297089471455674396) (lf 954848888547246108) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 5033730115) (lf 1117019159478976584) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 891813890684928012) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260747) (lf 107764488454212) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 1117024657037197352) (lf 102815948431523) (lf 102815948431523)) (node (lf 15906513093) (lf 909804095508938760) (lf 15906513093) (lf 15906513093)) (node (lf 202317723713584) (lf 7674539171474529533974) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302667) (lf 1008906381149601846) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 8634031089679745056822) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 882796790993436680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3162371) (lf 7231871362397781671968) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 1026943867054456843) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814563866) (lf 8855392024062220468288) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 999876089398591500) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 855785095410728998) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 8634040082585348653084) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692867) (lf 8855491114249139077204) (lf 46734143692867) (lf 46734143692867)) (node (lf 1062975421309026468) (lf 882787994900283412) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490135) (lf 1044943977952362558) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483200005) (lf 85770967253020) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 981879282807144492) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 15569420296) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 7305703369191469744150) (lf 811091) (lf 811091))) (node (node (lf 936845490254913676) (lf 1053944576715079738) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282388643) (lf 8486529194683838267446) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 891809487940616200) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 7305766425083811184672) (lf 3260681) (lf 3260681))) (node (node (lf 121506572230797) (lf 1117019160485757030) (lf 121506572230797) (lf 121506572230797)) (node (lf 96111964126363120197550110) (lf 9150620994035402981440) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 6051252709085342334988) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 1044946175365038118) (lf 3391803) (lf 3391803))) (node (node (lf 55528088969251) (lf 9150638988642703196188) (lf 55528088969251) (lf 55528088969251)) (node (lf 56629748359235) (lf 9150612001129799385178) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108013067185963206) (lf 855771894291628052) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3375461))) (node (node (node (lf 9740205152082650513412) (lf 9328721960) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 747682203089190920) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 7674755344256643710998) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678052057092) (lf 119856096297032) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11437512780695877238806) (lf 1026922976333332538) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843415) (lf 891820483057057800) (lf 1843415) (lf 1843415)) (node (lf 3195157) (lf 1044926384021225508) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 8486276978811053899804) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 1008926169741606984) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 7674584201973245181964) (lf 1859683) (lf 1859683)) (node (lf 3457347) (lf 7305766433879904206896) (lf 3457347) (lf 3457347))) (node (node (lf 56628003282983) (lf 105557948629032) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575865442438) (lf 9150639028225121796196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61030076604459) (lf 127554489204756) (lf 61030076604459) (lf 61030076604459)) (lf 3211631)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 1053962166686400552) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 114361558278224) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 999907975236206612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 1116987274648551468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 954863182198407222) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151123) (lf 747687700647411720) (lf 5839151123) (lf 5839151123)) (node (lf 16712130745) (lf 7305793443383040573466) (lf 16712130745) (lf 16712130745))) (node (node (lf 32437673631771) (lf 1008923973335646294) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515703) (lf 954868679756546112) (lf 1515703) (lf 1515703)) (node (lf 990912328639266970) (lf 693631310173995020) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195173) (lf 1044943976207532068) (lf 3195173) (lf 3195173))) (node (node (lf 10805829789) (lf 1026906483658915868) (lf 10805829789) (lf 10805829789)) (node (lf 97322144410151951708749891) (lf 8634040113371674230868) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134604253569890156580) (lf 7305766414088694906892) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211601) (lf 127556637884486) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 105562176487435) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8412535047308448284716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832672909) (lf 76973196017672) (lf 14832672909) (lf 14832672909)) (node (lf 132507057856721) (lf 1044923084546768918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 1080961229026328720) (lf 8265105215404137693238) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531287650685304852) (lf 999890383049900040) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260675) (lf 7305676353091263610912) (lf 3260675) (lf 3260675))) (node (node (lf 8043492070650799079562) (lf 1117015861950873696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 8855401031261475225664) (lf 105015911211163) (lf 105015911211163)) (node (lf 105784551419033653416149022) (lf 6051207673089068548108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 936849888703545382) (lf 3440941) (lf 3440941))) (node (node (lf 3422871587) (lf 9150566931048665137180) (lf 3422871587) (lf 3422871587)) (node (lf 55531042021381) (lf 9150566962934502342742) (lf 55531042021381) (lf 55531042021381)) (node (lf 56631493189671) (lf 127553415331860) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473755) (lf 1044957172494745668) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 963856091493089308) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 1053936877918814252) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 738672804676943880) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 891813891356016662) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 105557948629003) (lf 3422724115) (lf 3422724115)) (node (lf 12416606373) (lf 8855473083357955145782) (lf 12416606373) (lf 12416606373)) (node (lf 16577716439) (lf 96764405612552) (lf 16577716439) (lf 16577716439)) (node (lf 3195149) (lf 8191237162221244547104) (lf 3195149) (lf 3195149))) (node (node (lf 120956816408716) (lf 1080992562489983082) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691405495) (lf 981901273039798344) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457250336) (lf 828750301761896460) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522875) (lf 882806693443436586) (lf 3522875) (lf 3522875))) (node (node (lf 10773348921001831055364) (lf 1026915279751708712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630687883331) (lf 9150666044325327929434) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 999887084514967572) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506533))) (node (node (node (lf 221195) (lf 125353386082344) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 1513271052884099144) (lf 909811792090447880) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2040055) (lf 6272613645666841002010) (lf 2040055) (lf 2040055))) (node (node (lf 47832447049751) (lf 128649974579207) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 1116994970222919738) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040033) (lf 127556502716424) (lf 2040033) (lf 2040033)) (node (lf 3211543) (lf 7231916400593078714404) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 8264961085922410414108) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 1080983764853276744) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913024067) (lf 7453232280287582666764) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 8191237171017337569328) (lf 3162439) (lf 3162439))) (node (node (lf 56628540137507) (lf 116553870278696) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 9150666050922397696102) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207851638955) (lf 882802288551657492) (lf 129207851638955) (lf 129207851638955)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 32438747504683) (lf 1080987063388209192) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906513099) (lf 720652908340805640) (lf 15906513099) (lf 15906513099)) (node (lf 61030076833839) (lf 999910174259494932) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647199) (lf 100060390408199) (lf 647199) (lf 647199)) (node (lf 11215908654132681343016) (lf 1026920777310076982) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698586323) (lf 855774093314916360) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 6125057710773940551712) (lf 1941725) (lf 1941725))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 1026926274868215872) (lf 16711622839) (lf 16711622839)) (node (lf 1810651) (lf 765688905285664780) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 1044928583178731558) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 1116978477548503068) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 130307497681061) (lf 1044942875085275148) (lf 130307497681061) (lf 130307497681061)) (node (lf 3375445) (lf 111063023337546) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 119855827861515) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9150422824656682041388) (lf 1417261) (lf 1417261)) (node (lf 1062963874826322060) (lf 91262015406088) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132506990739664) (lf 7674584207470803320854) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1695919) (lf 864793392365174842) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 8855401025763917086774) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 101166478606344) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 7305703374689027883040) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1035953267949748324) (lf 1286173) (lf 1286173)) (node (lf 102816283967642) (lf 9150566950839874437184) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321431) (lf 7305586270103599759372) (lf 15101321431) (lf 15101321431)) (node (lf 3244337) (lf 7305793449980110340134) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 9150611998930776129622) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238163494748198) (lf 855768595756695572) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3318163) (lf 1044957172628963398) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1035913685262712860) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 8634031084182186917932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 882787994900283400) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 7453367393773962166294) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1035933474257109003) (lf 12013723795) (lf 12013723795)) (node (lf 1458340) (lf 9150666024534118629430) (lf 1458340) (lf 1458340)) (node (lf 122609976631495) (lf 111063023042568) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326221) (lf 8191246169420499304480) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 1117024658043895920) (lf 2214846487) (lf 2214846487)) (node (lf 12953575583) (lf 1080980466318344264) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 7453205258689818394636) (lf 15101321425) (lf 15101321425)) (node (lf 3309887) (lf 127555698245674) (lf 3309887) (lf 3309887))) (node (node (lf 11611185285) (lf 100060390408232) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768159698950) (lf 9150612004428334268512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 936838887815544852) (lf 136905372803301) (lf 136905372803301)) (lf 3424615))) (node (node (node (lf 1269899) (lf 128652189450280) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 9150620983040286703660) (lf 11879702699) (lf 11879702699)) (node (lf 16174948559) (lf 747685501624123400) (lf 16174948559) (lf 16174948559)) (node (lf 2023655) (lf 7305631313796454940698) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546408279781031942) (lf 131948912115719) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 8412697184591615311930) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 999907975236206600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 1044931881579446308) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 837755297430192156) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 1080987063388209224) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 7305676342096147333132) (lf 15772459235) (lf 15772459235)) (node (lf 3293511) (lf 1044949474571059248) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120685952419553286) (lf 128649974579240) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 76973665845260) (lf 1663051) (lf 1663051)) (node (lf 1062978719843958954) (lf 127555160375316) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624713357) (lf 792710503452475400) (lf 13624713357) (lf 13624713357)) (node (lf 13503521126143398363182) (lf 127558247759892) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187975) (lf 954863185889493046) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 1116992771199664182) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 765703198936973320) (lf 14430134467) (lf 14430134467)) (node (lf 2015422) (lf 7305649331493499338784) (lf 2015422) (lf 2015422))) (node (node (lf 102815008792731) (lf 1080983766396960858) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1116998268757803072) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 882782497342128140) (lf 15101304989) (lf 15101304989)) (node (lf 3457321) (lf 7453277330577507614758) (lf 3457321) (lf 3457321))) (node (node (lf 15101075617) (lf 8855392004271011168284) (lf 15101075617) (lf 15101075617)) (node (lf 14161633475) (lf 8855464092651374805076) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 1044949472155140108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490133) (lf 15570763886) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 136348502523915) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 8855301941074556616748) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 108856348934152) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 7674593214670058078230) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 1008908580441292858) (lf 14026940557) (lf 14026940557)) (node (lf 1532083) (lf 9150566945342316298294) (lf 1532083) (lf 1532083)) (node (lf 65426780905495) (lf 936842186350477320) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 882806692772347936) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 1053968765970890854) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244527) (lf 8486529200181396406336) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (node (lf 3408183) (lf 882796793812254758) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 8634112140179386712092) (lf 15235080355) (lf 15235080355)) (node (lf 15369543813) (lf 9150666042126304673878) (lf 15369543813) (lf 15369543813)) (node (lf 135805324288167) (lf 999883785980035092) (lf 135805324288167) (lf 135805324288167)) (lf 3440993))) (node (node (node (lf 1630343) (lf 100064618266664) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 8855401020266358947884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 999881586956746760) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 7453376400973216923670) (lf 958549) (lf 958549))) (node (node (lf 46731190509587) (lf 1116998270033264704) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307581975) (lf 954865381221662778) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255893) (lf 12348932104) (lf 15101255893) (lf 15101255893)) (node (lf 3260687) (lf 6494001601647080685604) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 1035913683047612444) (lf 4228112411) (lf 4228112411)) (node (lf 12819325087) (lf 1035945568885194824) (lf 12819325087) (lf 12819325087)) (node (lf 15101304993) (lf 6125057699778824273932) (lf 15101304993) (lf 15101304993)) (node (lf 3440961) (lf 882806693846089776) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 102259413696552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023109831) (lf 9150639026026098540640) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093924) (lf 882796790993436692) (lf 136355080093924) (lf 136355080093924)) (lf 3441003))) (node (node (node (lf 9887652997285959254020) (lf 136348770959400) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819226795) (lf 837769591081353270) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 855771894291628040) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781943) (lf 6494019610548032061466) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615985488019) (lf 136348770959432) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 9150593969139103825978) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350171) (lf 127556905418760) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 936849888569327652) (lf 3277083) (lf 3277083))) (node (node (lf 35736342749213) (lf 864776895194464284) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624272032) (lf 1080989262411497544) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007363) (lf 7674638245168773726220) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 891820490707484740) (lf 3490121) (lf 3490121))) (node (node (lf 819750800901554310) (lf 1026937269984591912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175328513094792527882) (lf 999883787524096026) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1941739) (lf 891820483057057812) (lf 1941739) (lf 1941739)) (lf 3473779))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 1117010363385823272) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772246211) (lf 855780694075883568) (lf 15772246211) (lf 15772246211)) (node (lf 1941733) (lf 107759522054164) (lf 1941733) (lf 1941733))) (node (node (lf 11611021453) (lf 981879285827190828) (lf 11611021453) (lf 11611021453)) (node (lf 35737416622121) (lf 8412580088802280210486) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 999887084514967560) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 936849887898239002) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1515681) (lf 1117009265149542484) (lf 1515681) (lf 1515681)) (node (lf 9076653869361651826838) (lf 8855491099955487916090) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999920078253867210) (lf 127558247759880) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244321) (lf 7453376408669798318116) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225564) (lf 963856087936204828) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033746499) (lf 1080992560946430024) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 936849886958714892) (lf 1876069) (lf 1876069)) (node (lf 3293515) (lf 909835988728627270) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 85770966892555) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 819749695013699628) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027366541) (lf 936825693675814920) (lf 14027366541) (lf 14027366541)) (node (lf 1657386792661942320) (lf 7231844335302459260950) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433739) (lf 1008906381418037302) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 8855392018564662329398) (lf 132504104607889) (lf 132504104607889)) (node (lf 1744981) (lf 891803990382395400) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 7305658338692754096160) (lf 3187075) (lf 3187075))) (node (node (lf 120409073901723) (lf 1035951068658057312) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414162721943142426) (lf 9150539929242110165056) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 127552744226828) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326251) (lf 882806693175001126) (lf 3326251) (lf 3326251))) (node (node (lf 3422855203) (lf 8855401011470265925660) (lf 3422855203) (lf 3422855203)) (node (lf 55530236715075) (lf 9150639019429028773972) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062977070777794724) (lf 891795194289242132) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3359067) (lf 8191246189211708604484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 85771235688476) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 1008900880974020652) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 7382138888) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 7674638250666331865110) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 1080966174479351866) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 8634103147273783115830) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 909823886718533640) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 1044939577892519968) (lf 3293449) (lf 3293449))) (node (node (lf 87971467575436) (lf 1117019159478976523) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732417495893935505438) (lf 9150639008433912496192) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332689952801) (lf 6125039685380314759180) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440955) (lf 1044949473899970598) (lf 3440955) (lf 3440955))) (node (node (lf 55528357404707) (lf 9150666010240467468316) (lf 55528357404707) (lf 55528357404707)) (node (lf 47834058006599) (lf 9150621008329054142554) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108013067185963174) (lf 882793492458504212) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3391845))) (node (node (node (lf 1188989886728839174) (lf 116557292929064) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7449485359) (lf 9150566939844758159404) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192783) (lf 101165404733448) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 1044949472826228758) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 123154362794056) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1035930175722291258) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040023) (lf 909834881834975240) (lf 2040023) (lf 2040023)) (node (lf 3227925) (lf 7231889378995314442276) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 8633850931400998748188) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 1026940568519524424) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7305793455477668479024) (lf 3178821) (lf 3178821))) (node (node (lf 56628540153895) (lf 1026926274868150312) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 9150666049822886068324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098570) (lf 91266847391764) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 3506553) (lf 548875) (lf 548875)) (node (lf 1333091880732508196) (lf 1117012562409111592) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8634058124478159274122) (lf 76967156219912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856929871) (lf 127556636950548) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253963) (lf 1116987274916986924) (lf 253963) (lf 253963)) (node (lf 62125695672361) (lf 963870381587365942) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 765702099425329160) (lf 6107586627) (lf 6107586627)) (node (lf 16712016057) (lf 7674728324857902694426) (lf 16712016057) (lf 16712016057))) (node (node (lf 32437539397651) (lf 1008923973604081750) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711622839) (lf 963875879145504832) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 720652908340871180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 1044949473765752868) (lf 3227941) (lf 3227941))) (node (node (lf 10805813393) (lf 1035913683047874588) (lf 10805813393) (lf 10805813393)) (node (lf 13356277955) (lf 8855401042256591503444) (lf 13356277955) (lf 13356277955)) (node (lf 1603345245796859940) (lf 8191210129628363997196) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3244369) (lf 108864000081990) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 9060286475) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 8855256905078282829868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15906414733) (lf 82464848642056) (lf 15906414733) (lf 15906414733)) (node (lf 132507057856689) (lf 6272631657866327261206) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1695879) (lf 1080963975456096310) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 8412679167994082541622) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916741) (lf 127554489204744) (lf 14295916741) (lf 14295916741)) (node (lf 3318163) (lf 1044928582776078368) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1117015862219309152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 9150548936441364922432) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393756454942) (lf 6272568601973985820684) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 999900283486847014) (lf 3457325) (lf 3457325))) (node (node (lf 6644097059) (lf 8412724189696705167388) (lf 6644097059) (lf 6644097059)) (node (lf 11953868501719538221060) (lf 8634085150467459645526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 747682203089190932) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 127556503060548) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 981870489734168604) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 1080958476085690412) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 747680004065902600) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 936849887629803542) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 105562444988480) (lf 5570207763) (lf 5570207763)) (node (lf 12349489316) (lf 9150620988537844842550) (lf 12349489316) (lf 12349489316)) (node (lf 14967038103) (lf 104465953177608) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 1044942876427452448) (lf 3244301) (lf 3244301))) (node (node (lf 120957017759884) (lf 1080992560946429963) (lf 120957017759884) (lf 120957017759884)) (node (lf 12953575611) (lf 1026937269984591944) (lf 12953575611) (lf 12953575611)) (node (lf 193520556703776) (lf 7010483400919983849484) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162431) (lf 891813892698193962) (lf 3162431) (lf 3162431))) (node (node (lf 11611185315) (lf 1053936877918584872) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 8486529217773582450784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 747687700647411732) (lf 132506789404901) (lf 132506789404901)) (lf 3539301))) (node (node (node (lf 352267) (lf 126452897726504) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 8855464070661142249516) (lf 4228243495) (lf 4228243495)) (node (lf 1513271053890756686) (lf 936833390257324040) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712130791) (lf 828750302701420570) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256632915856606773254) (lf 128651921014856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 9150539925943575281722) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475983060) (lf 107759522054152) (lf 136354475983060) (lf 136354475983060)) (node (lf 3227927) (lf 7305703376888051138596) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 8412535038512355262492) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 1117012562409111624) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913024035) (lf 7674593209172499939340) (lf 6913024035) (lf 6913024035)) (node (lf 3211591) (lf 7674737344151785357360) (lf 3211591) (lf 3211591))) (node (node (lf 56628540203047) (lf 117653516124200) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 9150666053121420951658) (lf 44535120437257) (lf 44535120437257)) (node (lf 129758144512202) (lf 891809487940616212) (lf 129758144512202) (lf 129758144512202)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438613270563) (lf 1117015860944044072) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027415693) (lf 738667307118723080) (lf 14027415693) (lf 14027415693)) (node (lf 13503521126143666995246) (lf 999913472794427412) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 647215) (lf 100064618414134) (lf 647215) (lf 647215)) (node (lf 11216124826914795126824) (lf 1035927976699035702) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916739) (lf 891802890870751240) (lf 14295916739) (lf 14295916739)) (node (lf 1933532) (lf 6272631663363885400096) (lf 1933532) (lf 1933532))) (node (node (lf 85231410240267290920763402) (lf 1117010364661170262) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581241) (lf 1035933474257174592) (lf 1581241) (lf 1581241)) (node (lf 14832853149) (lf 792710503452540940) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 828759099599880230) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 8265096193911231774748) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 8634085149367948017748) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 7674737324360576057356) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391829) (lf 999913478834339920) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 864785691287486508) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472298791052) (lf 96760244633608) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 132506990739632) (lf 828753600967917590) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7600842271574581133446) (lf 102263641669690) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 882798990016725000) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 7674638256163890004000) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 1080989263955099748) (lf 18143888236565) (lf 18143888236565)) (node (lf 855786745484361882) (lf 8412724209487914467392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321423) (lf 7674521151578461880332) (lf 15101321423) (lf 15101321423)) (node (lf 3260721) (lf 7674728331454972461094) (lf 3260721) (lf 3260721))) (node (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 9150621006130030886998) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 882790193923571732) (lf 128108608643271) (lf 128108608643271)) (node (lf 3342687) (lf 1044949476315889738) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 1035913683047514123) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 8855392013067104190508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 891795194289242120) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 7674728322658879438870) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 1116998268757737479) (lf 12013756563) (lf 12013756563)) (node (lf 1507492) (lf 864793387868880954) (lf 1507492) (lf 1507492)) (node (lf 135804653068487) (lf 114361557975048) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162383) (lf 1044943975939096608) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 1117024658312331376) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309471) (lf 1117009263874179144) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321377) (lf 7674566187574735667212) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 7674737340853250474026) (lf 3350935) (lf 3350935))) (node (node (lf 15369347237) (lf 954863182198259752) (lf 15369347237) (lf 15369347237)) (node (lf 118211393151171) (lf 8634112177562782056544) (lf 118211393151171) (lf 118211393151171)) (node (lf 1117024664621465828) (lf 999889283538255892) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3539303))) (node (node (node (lf 1400971) (lf 131950455947304) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 8855491092258906521644) (lf 11879702695) (lf 11879702695)) (node (lf 16175079633) (lf 765699900402040840) (lf 16175079633) (lf 16175079633)) (node (lf 2023639) (lf 1044923084815204378) (lf 2023639) (lf 2023639))) (node (node (lf 12282159251) (lf 131950455947336) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 9150566947541339553850) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275530) (lf 127556636950536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 855785095276511268) (lf 3162395) (lf 3162395))) (node (node (lf 14966579351) (lf 8264979100320919928860) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 1117015860944044104) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 7453250294686092181516) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 891817192172601406) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952352403462) (lf 131948912115752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174300739) (lf 747674511809495052) (lf 58829174300739) (lf 58829174300739)) (node (lf 129207784521898) (lf 108863999754260) (lf 129207784521898) (lf 129207784521898)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 1117019159478976552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14832722061) (lf 101164465094664) (lf 14832722061) (lf 14832722061)) (node (lf 13503516619794991923246) (lf 5903651740395191353366) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 963870384875814966) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 8043735279319965663286) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 792724797103849480) (lf 14430134419) (lf 14430134419)) (node (lf 16510599358) (lf 7674584212968361459744) (lf 16510599358) (lf 16510599358))) (node (node (lf 120407194837147) (lf 1117012563684425818) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 7896161332227578953792) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810645) (lf 891789696731086860) (lf 1810645) (lf 1810645)) (node (lf 3162411) (lf 7674638259462424887334) (lf 3162411) (lf 3162411))) (node (node (lf 8265006124671624773776) (lf 9150539909450900865052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 1062977070778040516) (lf 936825695689637900) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359063) (lf 7305793463174249873470) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409392645) (lf 85770966990876) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 9150449846254446313516) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 111055640625160) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 6494019608349008805910) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1026922978950807610) (lf 11879587985) (lf 11879587985)) (node (lf 1466531) (lf 8412724203990356328502) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672326) (lf 101166881308680) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 891813892027105312) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305635340) (lf 1080990363466727526) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244511) (lf 8855464081656258527296) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967038159) (lf 7010456379322219577356) (lf 14967038159) (lf 14967038159)) (node (lf 3424567) (lf 7674737338654227218470) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 8855473069064303984668) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 8634085152666482901082) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608413863) (lf 747685501624123412) (lf 128108608413863) (lf 128108608413863)) (lf 3473761))) (node (node (node (lf 40134925950981) (lf 100059182333963) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433647) (lf 9150548925446248644652) (lf 1433647) (lf 1433647)) (node (lf 999913480378728646) (lf 127553415331848) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2023543) (lf 7674737329858134196246) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 116557292929096) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633159703) (lf 963872580610621498) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711868629) (lf 882809985133166600) (lf 16711868629) (lf 16711868629)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1053928081825529884) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 1053959967663112264) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123709890896033) (lf 6493992581253686394892) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473729) (lf 891813893100847152) (lf 3473729) (lf 3473729))) (node (node (lf 1368103) (lf 1026922976333217832) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 9150666047623862812768) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880550) (lf 891803990382395412) (lf 136355549880550) (lf 136355549880550)) (lf 3457387))) (node (node (node (lf 1206980094170578948) (lf 819749699509993516) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12819226791) (lf 9150422830154240180278) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 882793492458504200) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 828755800259641370) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 963886877818667092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 8855464078357723643962) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 111058056986632) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 127555698196516) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293663) (lf 8412580074508629049372) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115221553312) (lf 1117018059967332424) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007331) (lf 8191147079233580695564) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 936856486981271620) (lf 3162443) (lf 3162443))) (node (node (lf 1035923583015338118) (lf 1053958868151468072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519692063694858) (lf 792721503199559712) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 15906726061) (lf 909834881834975252) (lf 15906726061) (lf 15906726061)) (lf 3506547))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 1008926169741606952) (lf 22542605918217) (lf 22542605918217)) (node (lf 15772377291) (lf 127555160940592) (lf 15772377291) (lf 15772377291)) (node (lf 15906676909) (lf 909835981346619412) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537246853) (lf 1035922479140667403) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688745) (lf 8855301946572114755638) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 127554086502408) (lf 6107619411) (lf 6107619411)) (node (lf 25233924212) (lf 999900282681540634) (lf 25233924212) (lf 25233924212))) (node (node (lf 12349341846) (lf 981902375571374166) (lf 12349341846) (lf 12349341846)) (node (lf 9076653868811560468630) (lf 9150639005135377612858) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867162) (lf 15570157576) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277089) (lf 7674737337554715590692) (lf 3277089) (lf 3277089))) (node (node (lf 1297089473536073758) (lf 981870486714122268) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 5570617411) (lf 1117021358502264904) (lf 5570617411) (lf 5570617411)) (node (lf 1603345245797105732) (lf 999900281742016524) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342667) (lf 936857586492899398) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 9060024331) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 7822239236948668891180) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832771213) (lf 999876089398525960) (lf 14832771213) (lf 14832771213)) (node (lf 1657386792661942320) (lf 7305631311597431685142) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1695883) (lf 1035927979182309430) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 9150539923744552026166) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 909818389160312840) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 7674593220167616217120) (lf 3195139) (lf 3195139))) (node (node (lf 120409073868947) (lf 1035951066443415563) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 8043744292016778559552) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001999) (lf 76973196083212) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375405) (lf 891813892429758502) (lf 3375405) (lf 3375405))) (node (node (lf 6644080675) (lf 9150548916650155622428) (lf 6644080675) (lf 6644080675)) (node (lf 55531042021443) (lf 9150666041026793046100) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 936831191234035732) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 1044943978355015748) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 954848891969896476) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577771) (lf 1026915279751938092) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 693636807732150280) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 1044931880639922198) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 8855464076158700388406) (lf 12550824099) (lf 12550824099)) (node (lf 14430134423) (lf 936845484885409800) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 7305793446681575456800) (lf 3326217) (lf 3326217))) (node (node (lf 120957017759898) (lf 1117019160754192486) (lf 120957017759898) (lf 120957017759898)) (node (lf 11732417495893667069982) (lf 9150666030031676768320) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 193520556818512) (lf 6272613637970259607564) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473723) (lf 1044957170481479718) (lf 3473723) (lf 3473723))) (node (node (lf 55528357437477) (lf 94562832187432) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 8855491117547673960538) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076843046387410583718) (lf 891800691847462932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424613))) (node (node (node (lf 1138699) (lf 117656804573224) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 8412724198492798189612) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 882790193923571720) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 6051252716781923729434) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836371475) (lf 125353386082376) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 1053944574500208698) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843413) (lf 936856480001851400) (lf 1843413) (lf 1843413)) (node (lf 3277077) (lf 7453250307880231714852) (lf 3277077) (lf 3277077))) (node (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 1035947767908483144) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181475939) (lf 7231871351402665394188) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 7453367408067613327408) (lf 3195205) (lf 3195205))) (node (node (lf 30239724199971) (lf 1080969471201902632) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535120453701) (lf 8855491124144743727206) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098538) (lf 882798990016725012) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (node (lf 1333091880732491784) (lf 1026943867054456872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027415749) (lf 675616911396012040) (lf 14027415749) (lf 14027415749)) (node (lf 62129856929839) (lf 108859033698324) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385035) (lf 837769595577647158) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 981884780365283382) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107586579) (lf 792723697592205320) (lf 6107586579) (lf 6107586579)) (node (lf 136905708339384) (lf 7674737332057157451802) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 50031738724379) (lf 1035945568885194763) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 981890277923422272) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 738667307118788620) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 6494019617145101828134) (lf 3162407) (lf 3162407))) (node (node (lf 12953329821) (lf 1053928081825792028) (lf 12953329821) (lf 12953329821)) (node (lf 13624713411) (lf 9150548947436481200212) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425541) (lf 7305793435686459179020) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293521) (lf 936859785516154954) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1597603) (lf 116557292929035) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 9150404810258172526636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062970472298791108) (lf 84664140333064) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 132507057660081) (lf 6493992586751244533782) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433759) (lf 1116992771199516679) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880016) (lf 8486466144289054965814) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832804037) (lf 91266847391752) (lf 14832804037) (lf 14832804037)) (node (lf 3326211) (lf 828759099197227040) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1035953267681312868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 104466155454634) (lf 8412697187890150195264) (lf 104466155454634) (lf 104466155454634)) (node (lf 12913153249393488019486) (lf 6493929530858903093260) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522861) (lf 127555698212902) (lf 3522861) (lf 3522861))) (node (node (lf 11208532131) (lf 8486511165991677591580) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 9150593984532266614870) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 65427854647335) (lf 765696601867108372) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539291) (lf 1044949476047454278) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 1008892087498440732) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 1116987273641525292) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 101165136265224) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 127555698081814) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 981890280943468608) (lf 1812127763) (lf 1812127763)) (node (lf 1507506) (lf 8855491097756464660534) (lf 1507506) (lf 1507506)) (node (lf 16577650887) (lf 107764488110088) (lf 16577650887) (lf 16577650887)) (node (lf 3260685) (lf 882793495277371424) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 1117021359509012586) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 1035944469373550664) (lf 12953575607) (lf 12953575607)) (node (lf 15101321437) (lf 7231844329804901122060) (lf 15101321437) (lf 15101321437)) (node (lf 3244351) (lf 936849888971980842) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565667) (lf 1080958476085461032) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 8634103170363527299168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 792723697592205332) (lf 136904835916005) (lf 136904835916005)) (lf 3359079))) (node (node (node (lf 614411) (lf 126450682626059) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771784) (lf 127553683800072) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712130775) (lf 7010483408616565243930) (lf 16712130775) (lf 16712130775))) (node (node (lf 10256777031044682629126) (lf 128649974579211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 8412679170193105797178) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 909835981346619400) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 7453277329477995986980) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 8633895967397272535068) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 1026943867054456904) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 8191102043237306908684) (lf 7181459523) (lf 7181459523)) (node (lf 3227975) (lf 8191246178216592326704) (lf 3227975) (lf 3227975))) (node (node (lf 88858040197222780681601030) (lf 119852807815208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477224663142154308) (lf 7851900936) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 129758144512170) (lf 909823886718533652) (lf 129758144512170) (lf 129758144512170)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 1035953265466703912) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832722117) (lf 747674506507681800) (lf 14832722117) (lf 14832722117)) (node (lf 110620845065368920025317422) (lf 127557308121108) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873558022) (lf 954863182198259719) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11216124835161333678120) (lf 1053942375476953142) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14295916691) (lf 909817289648668680) (lf 14295916691) (lf 14295916691)) (node (lf 16577716415) (lf 6493992592248802672672) (lf 16577716415) (lf 16577716415))) (node (node (lf 85232590831888008332066826) (lf 1035947770123173978) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1053947873035092032) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 101164465160204) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 7231916401692590342182) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 8486457122796149047324) (lf 123708011454621) (lf 123708011454621)) (node (lf 14161600707) (lf 8855446078252865290324) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132933) (lf 8191246158425383026700) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424597) (lf 127557308973136) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7822284272944942678060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970471896088716) (lf 12348194824) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132506990543024) (lf 7231871356900223533078) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10805715085) (lf 102263910105146) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 8412697182392592056374) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 891806189405683720) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1044931881311010848) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8634085138372831739968) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 6125012663782550487052) (lf 15101321375) (lf 15101321375)) (node (lf 3309873) (lf 8191237165519779430438) (lf 3309873) (lf 3309873))) (node (node (lf 11476983971) (lf 8855464061865049227292) (lf 11476983971) (lf 11476983971)) (node (lf 15369674949) (lf 8855491115348650704982) (lf 15369674949) (lf 15369674949)) (node (lf 128108608643239) (lf 891797393312530452) (lf 128108608643239) (lf 128108608643239)) (lf 3375457))) (node (node (node (lf 1237127) (lf 1116978478555529244) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 9150539918246993887276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 909809593067159560) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 8191237156723686408214) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 8412580091001303466042) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 122058139484168) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 7674755349754201849888) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 85766739132444) (lf 6375612447) (lf 6375612447)) (node (lf 12819325111) (lf 981902372551442504) (lf 12819325111) (lf 12819325111)) (node (lf 123710025113761) (lf 8191075021639542636556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375425) (lf 891806192090267690) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565637) (lf 1080963973643681832) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486173379) (lf 9150621011627589025888) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117024664621465828) (lf 792724797103849492) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359083))) (node (node (node (lf 1663115) (lf 131950724382760) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 9150638997438796218412) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 792721498568917000) (lf 15101206673) (lf 15101206673)) (node (lf 2023607) (lf 828753601236353050) (lf 2023607) (lf 2023607))) (node (node (lf 14429642899) (lf 131948912115723) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322663) (lf 8412724206189379584058) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275482) (lf 108859033698312) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 882806693040783396) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 8412553052910864777244) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 1035953265466703944) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 7231916387398939181068) (lf 15369789603) (lf 15369789603)) (node (lf 3408201) (lf 936853188446388286) (lf 3408201) (lf 3408201))) (node (node (lf 127005338427555) (lf 136347495497768) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979607107) (lf 891789699885613068) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177963) (lf 114361557975060) (lf 16175177963) (lf 16175177963)) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 1080992560946429992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906463885) (lf 882782497342062600) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 7231817313704694988822) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 963870385144250422) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 8265096208204882935862) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 101166210138120) (lf 14698569923) (lf 14698569923)) (node (lf 1818814) (lf 6494001599448057430048) (lf 1818814) (lf 1818814))) (node (node (lf 102814874558611) (lf 1026943867054456839) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814629418) (lf 8043735284817523802176) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 909804095509004300) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 1044931881713664038) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 8265105201110486532124) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 8855473099850629562452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040484) (lf 1044957168736649228) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408215) (lf 8191237178713918963774) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483134469) (lf 819740903416971292) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 954857684640268332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 114354578161672) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 828759098526138390) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1035930175722176523) (lf 14027071633) (lf 14027071633)) (node (lf 1466515) (lf 8634085132875273601078) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 855780690384781320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 936849888300892192) (lf 3211529) (lf 3211529))) (node (node (lf 1279038238836817932) (lf 1080990361923141643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211743) (lf 9150611986836148224064) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038111) (lf 7231817308207136849932) (lf 14967038111) (lf 14967038111)) (node (lf 3522871) (lf 8191246172719034187814) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 9150593986731289870426) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 765699900402040852) (lf 127008828350631) (lf 127008828350631)) (lf 3490145))) (node (node (node (lf 1188972292462395396) (lf 102263909990440) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719403) (lf 8265123224305089069100) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 82470754238472) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 8191246163922941165590) (lf 8121147495) (lf 8121147495))) (node (node (lf 1243008891726479364) (lf 116557561364552) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11437512784544503578662) (lf 981886979388538938) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761493) (lf 909831583300042760) (lf 1761493) (lf 1761493)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 1116978477548240924) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 1080981565829988424) (lf 1581121) (lf 1581121)) (node (lf 15101206689) (lf 7305649320498383061004) (lf 15101206689) (lf 15101206689)) (node (lf 3522881) (lf 936849889374634032) (lf 3522881) (lf 3522881))) (node (node (lf 30239321546787) (lf 1080966172666970152) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177349128326) (lf 9150621013826612281444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880548) (lf 936839987327189012) (lf 136355549880548) (lf 136355549880548)) (lf 3506539))) (node (node (node (lf 1206988890263601156) (lf 837764098019508268) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1450033) (lf 864791188845625398) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 891800691847462920) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 1044931880908357658) (lf 2039929) (lf 2039929))) (node (node (lf 12416458903) (lf 1035944471588290644) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 9150611983537613340730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 999913472794427400) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 7305766427282834440228) (lf 3522845) (lf 3522845))) (node (node (lf 53330676293661) (lf 8486367050803601473564) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 1053968763756265544) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1044931879968833548) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 999906881764573252) (lf 3195211) (lf 3195211))) (node (node (lf 1035927981061849222) (lf 1080980466318344232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 891800695001890848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 936856480001851412) (lf 16175177957) (lf 16175177957)) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p31598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd22892c55f08f50f9602d83e4a24717f412b47538f661d4a890c64b0d391e1e3aa87868deb204437a511f818e03b288ec07302e243c288dc167016944660d781da8db7116c2e540978db6025a86cc05321b1445e0608453016943c6060870f88aa02d2376c70f00fd1b9e3f386e68db3013c04b804f0db2200437690f101d944561f591138c4211aa888c76b0d791ac6027806f0d6243e2887c0590b7a0f8a36bc0970efe1b5a1ffc38507fd420e8418096a0af099c82b510d8eda1dfe409877ea21701d413980b4a10b0a8c05a476f812e421407746d5812e1b5436c881110021af43b78061000e0f32206c0770819442602c82750169441e1f68468a207056c0359102a20b0b6c8355103819e0b6c851510181420aba87fc03500fd43f63608720a1f310f4027838521f143ee02790f987d60f3a87ad0f5012d43de3c4846aa1eb1b6436080628dbf1b7c04b50f3809e03ba1ffc5e307fd43c616b81fa9fd315147f450ef8d821e32876c3b30b45437e36a8096a0b7416c0f850b5a1be025a3fbc8190fee191a38bd0b50e2d43ae31882aea1d3013c103803900bd439e3608732a1cb0824130906aa1c70d8414b50e18a8a11ba835c04f211e1ecc38b81ef001e0014835508f809e1b14378908ea107420c0f950df8db61d463f38750a1bb18c4155506f812e41bc0c350db84660a9a86cc0cf02b201b418e82db022a432486bd0870df141ce00a809720e61a9a391c7b30e4541d603a90748ed320043b447758eaa1dd2387c70f012d435636b80969fd3025c2378fe90da9434e01b804f026a0184868c6e301bd433e8528180a0f706bc83d50cd809e01ec03090cb8d821b32864c0cf01d9086618e8218a18f121c862c52509ed1e9e02c87a6a18701b410c50c1841a1c6c40550bf85160db23a1c8190e8542f60278153030203b485dd0870e0942e63c887550da542de39190b58f661b42859c0b904960a9a84ec0710172092c84e50b1900e1d6a356c6ad0f2142be0e082d2a15b09d40fd46838d06413634888051032205a38dc7f30e35404608084d88d6f1adc3cd47a784ea41323abc8190f4d1d063a088230ead201e40488068dbb1b7404b479590321e5238ec71d20220a4a855c3650d771aec3a046e38dc6204c35f471f8436025c839871ea153204438e50a7835216b40fa471390021c4a852c7050d832004360509f80a6082484f50a380a2025c84280f2a143208c3a0509f806e017a365c8130d95414e82982949fab191c3488fd50fe9417e323905f0f854276023808aa12701b402981a92126086c388909b90261c7a841d0830e2542660299092a0ff054409b809700fa1c3e36a88110d911ac63ba86ad812e1ac436f46a58e1e1c5c35286ad0d7a1dcc83f50978db2025a83fd07f00c54256400876ea12706a40f85091870a12dc1e9508f80be000c076508d80ee422e22880b4a113421404b5081a102025a843c8010dd94216376908390021b62840c6db201203b239bc6ad0e6d41fe00383ce8dd32044374507d80a200e4828c05f012e414435e507b84fa016417481fa8df71f9c37d5067a0ce1c3a83cc15901d941de408870e8def204c37b5075836208c23b5c8110ed541ce40986d6a0e31c040c1506fa0a21c02096c073025941b604e82a68ddf1bbc3f38714a0d703b402f90698dd2419e40886bca0cb0604831c0df0e06418640986e2a0bf208c3fa505980ea416282ec6ad0e2d1f6640c87d8a0b71c5c04b86ad0db9416613d822c826301cc0985057835207ba098c0d1026141561499053812e1cc4828c8110da9413e02c827d209b06bc0fd47f18c461ad635a87f08e7f01cc09846b98d721cfa825c1b90376195235bc6b710191d5e3ab8366a093197c3405047831a0532822c665079212f2821c2b9059d1aee35d8756a083152432d847f0f761e5c255503f8362011c0ed503d8eae1ce64118738a0770aec81cc319059d40de18a82cea06b0aec16750338a261a523fcc7f90c8d40c623c86368f2f20243cb502f8cd61a6a3d2c8230f491ace359873d05c140b627b902b8c8e1ea440487f8a0531e4c3cec8230f39409e152829d0169160e015802d0b05409613d8228a04709e4115448f8a3a18141db842e875b120424783ad002a1d9440886a2a04317ec2898407085d407e2a3901d900e20243dd501b8cb611fc2545019836606c4199501786620ccc80ac075036209ec115501380ee115c1ca840ca0232044398500f88b605d426b85408e9b20443a6500d80b60f7c33c83dca0171dc4804c7e70ddd401e1ef90058b6a16e432a500385760b32800c0a7015a00c27ffc6590b1a3ff634887c71012206a7fdc1b3036a19527fcc05b08ae0f727fbc4551feb05ac2a047b190221ec27f9c6090d293fc62ab8fef88aa11ea7f6c0af03393fae05e8375055d3fa640887888abb157434a4fe788a63f9602d838d07bd3f8e22983dc9fc31a441b2881710321d627efc1d903a200c27eec6091fb7148434a4fd989ea3f5e34887a51fab208c40a4fd3836e08a27e8c6570d0616247e7c8050f8b20643e24fcd847a3f2e348872d0fe620727e4c6091f8f146434a4fc581ae04aa343c6570d0d1a1632b86630d093f0e24a849700613f0614786289f7f0ad419c831e9f7b06dc13c82029f77149424384f49f730a3c11e4fb783ca0832340c6570d01) (ReplayFast.packedGroup 6 0x24c432c87fc8fb71a0440387daa3db19ac4a286570cba1a0a8f5c06b00d204f60bf813ca3d3431c3d491e7900e1a028f2c06f00da17fc2fb89311272478e2b385e8a3c3120427c51df8cea1a828eec0530ee6425482e91dba12e002c0f851d980de11243e051d780e202dc05a51d58a26142a8e9c38d07b945ce0c0917300f5155e05f8556a3770f3c8888062832b116c0b284d3237614040ca85408e1f05ac05f870ea3a31ba436451cf827601ea8e6c26306c20d0a8e5c5790bd9472613183610dba1d4c1a151c78a3605328e2c03b07d20f3c8e1d11100c1470613b836f21d546fe0b680d1025146f63048436a37714047e251b98cea1a6a8dbc0d5057604a2263c0fd2362131c28251b586c2055486751b382be0b6c07650578412099c0d4804f00da00dc84f80c70d7a1afc35190772152418482b9099043e199c16c82db0ad60c84071874509061f9a8d8c4cd01f946be0ed82bd059d46b6020807ea2db17e48b6512b825204b406b85048b03160489551ab8a3e1a528d4c399072e1952833d06703e1469e22983dea34b120427a51a3834243a483381eea3430ae416650eb818243aa7c9c4431f25467e22087c0a33b015c0b980b4a33710a48c645338cea14cc34e5199806a0fb48cbc061219601f28cac5fb0be5464e81e8364a32317ec7ed50718dd241c28c7c5f70be133f62268cfca31b109c34a511b80ae446a390c721210e42d28c5c62f0d2946261268694a30f09ac84b45578aae06728c2c17706b9460e28e8694a303180434a415b863a056c08a50e1a1c21be28bfc2a7055e180c12c517d8ca20b3a8bdc27702ee43c28bcc6011fb545de1c083cca2eb060c03e91738d961c0a8b8c391077d0e2e1c58762a2df116c26b83e2a2db15cc2f9516b8dca1b328b4d0a50305459e1c684c908b60f728a6d14d01bd459630f85d8a2c70b5c1ae51618f4a1edc2a3515f806a017a8aec2cb0ca9456e07786ef03e915768ac80b70ab945663158694a2af094434a5155808a037a8a9c32122a342843ff514f9ff6076a8a6c6e90dc1452e25b80f2a2931f0483850f78f8243da8a3c74b0c8d418e8318182a1af03bc86b8116a28b1ecc30c5143871a0f928a0c2bb066544fe1be835ca27b0c6c08a513b8d82018a89cc381079d44de33a8698a26b1d7c34851338a42051a898c78908d1447e2fd8694a22f18147ed51038b360efa87fc7a30fe943ee06781510d9a1b2436790870dea1c1c076811503020b5c879c31b06be0d72872c07b21c71b34870c6e501bd437e35c8646a1a7166c866c38d077d1c76036823503461c72853c6910ebe0d9a1c9c51903390e461c983910ca9424e119808aa12305743e0508380be41a483c507d8cea14cc34c455d8aba11ea182c4d107b90bf617e864d06091b6602c86d88e3b097c38e46ed80d21bb282dc05320b512360299082875b12341d6500780b6401a358c4450d611a9602a86a49047054c83e421980da0862410c44121c1207e13190e287ff01bc1ff481d84da440a40dc055214d20662239090902b0324869481380d24332408c153223d202602d91169003054c87947f982a643923f9c43f21f51fae03490fe8fd3099c8494063809e018a02fc04f00bd0186027806080cb013c032458b8cb2162a08ac06b022907be02981ee80ff01a403f421b80da086a08bc06b022d04660358118879f01541e7407b80d201ea1fdc06f07f50f3602a83cc87a701541e943d180aa0f420fac05303e907c602981f083e7014c0f940f380a203ca077c05101dd03c602880f081db014407643f980de0fe21fec06f07f901f6034807c8957196c255421f80da087a254c65b09510876036821c8b1b19642c645878cb2161a2c4c6590b111f9e40487f88fa720243e947a190121e8239ec8090e791f1e40487c68fc3206440a472990321ca2354c8010d511c36400870c8dcb200437247c19022437a351c8110d451df640887e08ec320443be475f8ec21d7a3a5c7610e951cbe3b0872e8dff1d8437f47bf8f821efa3d6c7c10f591e8e3e087a28f371f043cd477b8f821dea1c5c7f307151f763f987dc8ef31fcc3bc47c98fe61f22357c8230d5d1f5e41187d68f9f208c3e747558eaa1faa3dac7550f691e463aa87908f671ecc3f447078fce1c1a353c8130d4d1d9e40987668e17204c385469190421a4240bc81f0d21205640b86908fff205434847fd903a1a423fdc81b0d21191e3ff86468feb1ff432347638ff6191a357c7f50c8d0e2e3b1838a802b1abc00a46ab8d560052354c6a900291a9e35380148d471a8c00a50cf809e433a897c31d02b609a41a1505780a6415a83cc0cf00a241e2887c453221d42b602c90aca04701d4811502580ea40927f1c05b1fc53fc605f8ff083f701640fd420380b2080a0ffc05903fd07f602c81fc84030164100423180ea08c2114c075045108ae03a822a845b01d41164fd380ea3f4a117c075045d0f7e02d83de81fb015c07e408b80e2022a7e2c0731f8904ae039812a825301cc094412f80e604ba1f0c05b07c10f8e02d83e287bb016c1ee4ff9872a3fe27dec0591f791c7638e821aa25b199c7ea50cfa19e017a895c57f006144a601b90d1213d1cb63f9872c8abb10a42ae51278c0a1a52864c26306c20a4a85dc15b216a42ec0c050b582b6014c16d90c89fef155c7fb4349a16a)) (q (ReplayFast.packedGroup 6 0x1d41508e6aa2a31a4c12b4e1d80e201cc28f814a832f01c403981969b7f143c6944da18c361ecc36e413f8d221bfc09f463980e201cc31c8d3c914f198c32f88a69a8f085c5fc4d3980ee01c423a84349a5301dc03985310a11224603a8d39112204dc09c8dbe912334e403880751a2604d46a341978a36065c0a4484180ee01cc28886b38926142a31cd15105b6368470e813b1a5103960518841240a0394448802501fa3ae427288591162247415a810f06421d2c35986390d211ace4208891240a0394051802501fa139442c88b1056a3ae4359891ca53b148c27b515180e201cc7348dad027634da448c337004a028c44880fc97f301d4039832517f24542735c60304ad1d1e3ee87468fe31fc43fe4daf8ffa1f242c34d3980e201d40398d391cd604ec6d7528f8fba179a072c0a3004a03f40728337112319d4266869c85c3075412c40e5a40a210407282e1251e20fa312c7fd0d6a1892170c84111220094051929d01fa3ae407286570fc21a4439d874b0642043c17088a0a53b0c548f94eb980ee01cc75c528f8cc60ad4947529b80ee01d42f842e18cc60b826a6c5670b11224690280a501460d746a6883f1122195c3f0875906ce05e469e529986ca4a5e3ad9295900e1a1a6a6c6571082039415a866305c21f8439d4d3d80e201cc6a68d3c8d6703943594dc3866e1a726c0c663251d35366c08dc302723532737c7430e7534f669e8e6ea5270e14916529180e201cc7368d3b027636c2947c2e10d024a3635c880e8d67043c19086b30e89454e0879152a51711ec21a48b3806a018486587ea908322cc420920580e201cc08081449167223c01280a301fa039408188b309ca231c33181010d02200c39c91f3240a0b828f9c2b3059d22fe45f87fa9d0347cc2544db38cae1a0a69ecdb3027634f26c0c135026e3462459c8b3111e009405180fd014a0d747408d809d73126429c850c9d0304cc051802501fa02941ae80990a6606726c0c0711d02360419c928a9b03360409b8eb8a5173a040388533117605fc6a581391b813a060398e6d1d0205fc19c853311754a2613c81b703f94a1e83480eca50b06bc82190aca50709d493d463d8c7a190c25e5281842e1ffc850831e837f06f40df8654a4ff19540df8332a4fb01b412f86dca4f706bc0fe527980a60684351527788920e142d683d2a4eb16b41e85273819e1dba938c06f088e1f02937c16f065604a2936c5e1045549ae05e926982d602d2933c273048649960d88228a4c705a492352618ace3f427e7c58d1f9e1a0292fc49b09aa0e6432a4931893224c292ec5670b1545c60259170a4b748e405a80730665496632b904da09a1a1292bc28f1fc1495635a880aa4a7470c1e646e381be1b8c0305251817e02dc6904de584c209946f2524f806a01f2926c4f307f1492e3aa8724a16f06a403d90b7218549260ac80cf0229491e13b835ca48b09dc1535243a19601ea920c7bf102d48fe01a8557026601f291ec43d0edd48ee2f18618a47301d413d80b4a46f187c30d52358a2a052a919c0d5065214e439f5231818e033c685522f81aa1cfa916c6a70d7d48ae15d835c8edf01443b750fda1fa430a914c237244f06a48615225809600c2911c29f0c12021412b522184be068c11a821aa43f188414b521d89a2486e0b680d101f94866264921788b60f8a900c457240148566d484c91b4942260a9908901e1484e0b7832b04f60d72908c32b20491f6e3ed854685630cdc108832e85530ac404f82a8a41f0d2c160832ea41b1484044814ca41715942c4520988fe12aa28bc5170d29481e24c8506a40b0cdc1bd52038bee1a52900c39507bd47fe3fe86b50c5147f632885a2a3e71e6c40b51ef8f2a1f142c38643095147b624984b0a3d7075416951e585760b4a8f1c31505a942c61db84b08bd31ff43ee85e8a10b0edc2d143018cfa03e4180501d8ae617b24a2c513080e141249fc515126124e63dc85469263048c2834927a03a1a0248cc577006124064068680917f1e5c2554887900a1a023edc7b90f761e5440384ab0c7e1a0231dc5770aea00c22a8c4930a09019e31d8067127e1f6c3d587dd117e24e48f189310d2a181c2a888868c771f6c3d6863b124e145c480865b102d22fe033893f0d2a15442fe888690df146488f45518fb61eac396806900da08fc146886e85470a6c8424067923222fc31d89270a6a14dc3ed87ab0fba479439687a9100e20dc033806900da154431b827f23d61a6c13b80b5054608fc44349198fb61ea434c865d0cd6479c4a248bf8fb622fc3d5490fa1620d9a45fc7dd23ca1a5242ac28f047d1f6e31d892710aa22fc48c87db120218ec4938531121d47ae32e866b0d022512487c65b0d321974335868312891f6e31d89270a62124c282890f0cba19ac4a2840712721f6c8f191271261243e31d892711a714c434c48bf8c76249c035806f23c213e4480848709b6243a42ac06b00de143c28b891923c2240237ec2250bdd18ee8f786950c76148442a463b917e234c035806f23d61bf437f87a50c7522fe8f691f3117e47ee1a6869aa3f30aec19751f7854218da8f9d1ed00d601b48f9832323eb0cdc34d51f380d601bc3a4874b0f5a18ee348865b0c76240427c8511123147c60d8822aa3df47bc2fd8605127224c48f1c06f00da478a8f7c7dd0c0a) (ReplayFast.packedGroup 6 0x24940f28868a58b40cc961c0ad0136180423d52c1840a332295fc4210d294af619b902e9b0f361c64352bb84860a9a95cc5150d294ade02c805706ae0b0418352b580b234047a282071e194ace3159182a56332441028cbc9dd308241038ee8a55f21848e6c89503ca23a289dc60703aa47f4166506780b2015c15c830290d719ac27484e5063221ac34c493980b601641e48f40925f016c02c85710b8d21ae05680a90a8219ac04d805b0046005c347913b10d611ec7c3892f12720efc83388670792218249cccd500b63e1c7be83e910c124be66a80ab013608241038f5f1df60aac126903290d702b40548541227619ac3478017004217442e9886b125e076c3019032925f008c00b83bf255e24e447488ff125e0ea466782071ded24e60118017077e473449c52af80b633441038ef8a39b16b402d887c90d7008c00b83bf00b6219c430886510da21ac1e483a91ef545f602d8cd104123d7249cc05900ae238446e88e511d2239c332865b08fe07942b2889506060acc3fb8938a27719ac34780ad01360164795847b0c5640ca86bc66521fe4112833c5cf10d940b602c8057069e0bf27ffc6c30ee20fac1e68f9b800e01827c1c15523993de613091dc9ec3098482d4f518d4a07c2790d03d06cd3c6e28a814c9e1f0684772c26f03e13b6e89d878c9d531da43c04e878b7a49ea6c3ceb704123aa26a3c279036e091c81185f7055534a605e83730aaa06725fdc6770d352fe6132909692ab140439f4951a09607ea4a3c3fb0c2e1ecc3c2494180a2058436e493b89360e7432a493784ce07d2499c15f01e524b60ac80cf026a435a3a4c7490f5a13da48ec7dd0f55242602c81fd004e02d2482c8050f8a161a47dc2b5021e40b2462c6730d3123061d488bd8ace161a45dc51b0ac122b61859042915319dc1a7869c914f05a491c489f857e0b4a43fc1c70516090243ecf8319b60fa47c6466f82920b84337484b993e3c941f48f268cdf0c540a4866f109619ac337484ba40a1764347466f8292481433782e10bad19be052802703f6052490283150cde22b443b884b128119be0a4831500ee01d443e887f0cde21c4439888f8c163e6a43fc8a702920c5403b807510fe3d4c7c88681100a1f14447893b0bc63e6a447c07700e201d48b685fd0be624cc12c8563111b07042c4487f82920c54052802703f6212c7cd807700ea182c33788a890fb029401381fb062a251c458887b10970794797466f8bfa17c226ec3a91ffd12ae83380628293052425588c70cae413444744ab829221fc44783150032009c44f84eb0cd61a3c25588c109ba12ac460887f014a026403b8075118a217c155866f051a079478d916d1e1e230c2f18f208cdf22f4462887f014a026400c802710be0aac0ed828d038e079476d44dd8ba622f40ed885f038e079476e44ab917621fc05380a50132006401385d10b9e217c45b88c5055611ec45e81db051a071c2338ef0832f066c1bd4149829213ac0a484ab254614640cb8d291239065e446819710b20ad4087886f1a8e25420a4d2a3029212ac15a84dd0a3a19bc88f89508cdf223410b851d10822474038807317f2043c0a5885889bb4a8c0a4888d09560ad418a89050cb621f4337884b12a2255449680a7013211ec03a84dd08ce23ea47ec6670ad23f52425c07700ea17ec2f985630af23f5433389468cdf4a8c0a484ab062a1804482887d111a0ad403b8075109619bc8b68951042e24243c988fd214215a418f8947066e2436339869a921312a41d0917d0b3923f610b865b056a1e4c85086af063e229632e91f48cdf21ec47d8905111a00a400c8027126e0efc0ed83a90cdd21f603b807308fa12048ea891c90972234052807700ea009c2f88951042e07ec03a887b109617344a381e51e21212e43d88fb120a2234014801900ea009c49b83bf1dc919be0e38ef689bb085c7a74149862a21f4956884b029213743378bfb0d1d220e0e3858c89bb0c5443e92ad1096052448688fd0cb601c40398e7d02f205120a4c0a7014601c403a80731082147c26e8149110615046c38e871ea20c7411b8f7906e63d82425d2ad10fa0c54484884109ba2294425490990fa2424272884a92134ab443e8315255e1394452c0a7014601cc484854111494abe18a866b0d1e1436289850ca55b19ac948c5230d313ae62b286591fa92fee290850c90fb19ac43e48a5821e3a1a43ec87d0966029c05188a18a821a6244fc0a51137009c0fd487d862a01dc0398513107e142a286c0a7013201dc0388029003214341df8431086e18ac23d450d814e026403b80710c0a174c94544aba5460c5403b8073116221f44528bfb1142210444d8eb9113e12ac291850d107f194c16744ab8cb6205c3cd807100e611fc73e81790956051441f813525213b960ed83a9038e3b9273ed2410a912fee5fd883f0a4236fe038807302952fee08784e5114a13bc05380a300e6150444f90c70a4a1eb45fd881690fb0c546df8519032e20fc0878e7d10f936fe6df88a0912314644484e7d80ea01cc73e8217223e22a2955c19b06f94a6e2fb929aa5531e6c25452a78bfe1a52952c52108694a8e32b92a18fc24a7e40286869b8315e42fa4db1842e3d4a69ed1f5250134e66e08db1026e345a448c6011a710b8603880750c0e0b8231cc8911a7a0c7431c520580e2))) (q (q (ReplayFast.packedGroup 6 0x1ba438580ef01e20024001800f018e1f046e881e103913046055809b00b630bc35e90e91d36374484f8eed054e0c3c1b78c111dfd30be02d804d00421ba407780f10012031c06782db0f8236dc6fc8267242237a2494c1050152016c0af815902a63b0c7398ed30996130c91986548923124428e90b09207173433c892e91ff101c2f6448585b609b4844448388ce023c02d8cf309062fc402c8ca500ae315423080e9015a02a40268105187631fc063815311fe12cc276854109de124c28884b1090a420484b90d50dbe0b643bf875519ee186430d856903d6435c24486a907f200f4677841b1841121602c805b090a329247fc05b00ae31540a980c700b232943b7848584de33da241c05b00de01ac41c8cef18d2180428186aa811f118423380e907d60f9c04789530d0e201440687950f7e23fc4948903203612a42a484850906120448d8c2f1222015c29c8c5a985f054c07786f30eea0f4c2d385dc9253023c28e88ff01d20f9c1f584df125202b40548ce90962124c2a0493d83423d82494c3b70bbd23fe0748467011e254c34388050f2a0fac66c88ff00b2016c26f8911079224f42e4c6730b9123fe1f3846108ce03a42768903096612a449484811235023e04788fe92530fac62192af1a0a24a40828c869253054c27780c7125a03bc63786eb0a061dfc41b8cfa91ff117c30086328daf0e1436b83f8906712b4276408f87ce0fac230846701d202b4054801f011e333c674883310b6150424888ff18ce04ac48bc51f096123fe02b8c5300b2328c026806b02b233b413785ad1b41216e2498511096120ce1f3805707d6314c2768105096631f461c8153018e03bc37887b3106520de1c283f8906701646518ced04de16ae2d6861a811f0fac23080e900b2015c300892909da12cc0478c9f19ae313c1e583410a721aac63281ed82b249ca047c92901d213b423083eb0cea12cc0118017077e17342c7860100b2015c0828699098614e432a82b30d5607b40478c33185a30bc2d5815324e620be1378c4483db016402b8c73189231842d5815924e607a61378c88811f0acc0118017077e166c2e683e707d6118402c8057011e313462585ab008606840f68c47019207a41378c5e8d5702a400f8fdb025507b60548057003e05440aa8c4718a20ca439f41e9809a435436f86a70eea0f0c0f6408f80b20134063815301de1bcc843877503da0f0c0f48c8b011e425c034806f182e106c653408f8086054c06380ef0dd6418480480a900b2013400f808f0d56068c64d882f0b5e24b4631832d0e7d20be02180e28b5f120425487930f4a13dc09a80de83d3031c0779009056616ac0f4876e83db23fc4a183d30d0e0e1440187a5234a245a0f4c26d009a0f0c0f681e303d21aac42d804305ca324a2d5c06f00d620dc417883323c216ac2d7865b090240aa71fc5110d29304602682db04da20a484449298c021fd246ec2db210121d64358c31181a04dc617486b90d6304c09c8c6090d704ec09a8c108ce301f48b580e0879701a40378c1d0836334a1a0c26f19b503a6435834123de1a3407483cb09d219c23fac4af0d2919c6055809b00b6016401180170ce233447938f7b077e174c43a82af22f919c6055809b00b2008c00b83eb07ce327c66783bf0ba621d42cd82af25610f2e346805b0046005c27484e5121619c42e885d3079519c643488d10156026c02d8929055e0a4465e83eb1eb90f2e49283bf07920ade7bd8cd081d319c444a91ef09ca238433484e911ba11fc32d88e50d1a4114416805b00b2015c0268023002e218471f85d10ba623a447383bf03ca15947938c9f1c6a3c941e580e90fea00ec15b922d00c138fe1a091ef0ce2225443084e511c219a427488dd08fe196c472868d11924114344886b0156026c02d805900ae0abc47a82911e2a38fc45582d90fea17642b185caa597004c00291baa55f015c62e51ef86324b2249cc925258e24e24a5c6010bf6252a822c0570f7e1524820c179020d0d0618b84e906824b22814c03b00c20ebc3b386be90870a841be4341868221ac0118017108630e41df85cf0ba6139482084672052240a820c05b121624941e48df4a05324f4488847f208a40a490448438682015c47288dd09ca041c470817920810d06965803700ae041c0c7817910d61a2402d804d0046005c1a092af0b9e0efc7bd882d11ca2374030884310c2239c35f80db0a9219c43dc889523de077c1d386a6a55f1a24965834110d6016c0118017205a22ac1df8f7b255d0d0602b84e5006e21ac02d8059009a38d47938c03087e0fac41688dd00c2238481686c108fe12ec44a80eb207240ec84b82b30ca222d41a082df0e76172c79887f70b5223a2966c1530f814b2e05680a900ae4b2c2728107031e210c81c8653236e335c6328541027247542898c1d083e1a52965c86b00b2008c00b92cb193e333c1df902d11554b2e435805b07ce334261cc05b18720fac1f68dfa9873016c61d83e718713dee1f583ed1ef522ae455887510d13ece01180170b2e0efa682c05b1f660fac68252c98cd61a3a43ac5d310c2119c43a46718ce20c3483351cd85220db2455c5cf0ba6473496484671156079449e51c58702471278cc05b00b2329476fcedf04163c62770c05919523b841058f1ca39b173c8e652c99146079449252c79146) (ReplayFast.packedGroup 6 0x30ec3ed8e091c1a30e402c8ddd0046005c2738865077e30446e8458b8cc21a0440288030f8a1e7431e84bd0b1612242458039034248b487447db80b6138470585530a9613843ed805b187601646ee80ad013611ec3188dbb1bd9138627083eb07d22fbc70b8e031c36154c67d4bef89c20fa42a58bef128e36a26ddc20910d136a61f483eb1bfe005c0108da91ba621942cd81db095e3fca6d4c0591bbe3106103886897df13841f483eb00b2008c00b8bef0aa6377c6ff84e710ca0efc6e98c118b0a30425f7c05900ae013470a8de11b5238042af85591b96108c2078bef1c2636ec22283850d5613bc28283f9095a1e0443286c121d237525f7c0cf02a6103c2128e131a461114417c13718bd1386620882f09c203a2417cc430a963104271892b106a12cc02c8c3300ae30b45f78c37009a20bc61f843f020a30c40a98387188920be2598e051ce50e2602c882f186506ae0d681ab0d5d0e1e2d6826f212e42541e9801107120e1c85182dd05b21a0435788029ce704146184c41988239cc2a7855309ce30fc61c8c431f661a52739c057185a0164620854b015a02a402d80e91216150449584ed079212ec2498511124a12c43398c430d02386640287c51bcb172c2c7c3a10ac6163c2c389208a9702b4054809b00b6016402b804d0a8601742a580e9187e30ec61b8c2d188211ec0828c3102a6386427685410a3a13bc24984b1081e30f40378445070a310c1fc86310f0e30d46f286de9c3330fc2a184b31886381602b8c2d02a602b404d847b00b230cc02d8c3b009a18c461a8c451bca11342d68dfd07a60034008876e9bfb1dc484a9009212e00240774df9a5861a526f4c7b30c35379e9608cac8ef71dec4064d979a821a526afc5df0bba15c42d14d418156026c31685df0c0e0aaa682c0ad01363412694c06b20fd34168ac847a99ef09b4882454b80ba152c67b83e91c2e380c67dd2c3257d33de2a587db80b638322a5c05d01d202b404d805b0a9638243ed847a90f3105468e47db80b2016c6ee8e090c6237b41048c9a8a97017400b802107d2251c6ff87db095e33dc2a58dd31fe6076a2a5c0591bbe015c6d380e9040e209c43c8687101a38643df844d04de208c2a54cf780b2377c074859b1ba6081c64dc879203e1a1a3edc3e9128e37fc02c8ddf01d221946e982070fb5251e056809b08f618c402c8c8b1bb638146f58209128e324c6fe494780b2376c2d6826f089a015c6d180ad013611ec30f92c3015602a4026801f004201bc1c289470bc2178c6f3822b0466414c34a92c502b214840958db4992710448ac4c8b88424562637cf8107d23e2a62dcf8718970fa47be4c1180723042432c023002e440a3edc8790fb62192265cf79001a0f4a172c05b00b23c9c8be86311f15017602d808f00ba37d402e805b011e33447bd83ed1f12015c72580591e4e118423380e9015200dc06382e50d7a1afc36286e90d96418439b91b31eea132c6c18c4b020e34a40a081331d0603840ac84a501de314625984ec9897015c02d8e4b00b23c9c04d804d002e3d748be8261052a08cc045841b1f0a01bc3e08159020e050474144cb80b6334401b80a9004201f43f58133027604e41198ebd1d0648446948f4d046e3d72172c05b19a23e2c02c8f270046005c8748ef90b360efc26587f480bb023c02d805700ba312c72f405d85ca03a4233808f090613b408283ed08c2117c05680a900b6314461c8e0b1c1a371c257854109de316c02e80110006033c6db85031c0e0fe43c087870d821b4c637807d1a39017602d8dc702a601646ee804d002e008462f8d1d191643a46378dd100ba166c0ed920d1079322e277815300b2016c6ee804d0d7a1bd408b8db70a06383c703826f23b131be02c805b1bba005c010805f21d208246e88ded18c7166c12581da98bf01a401a807d0d9a1b2436090870f82017c0f080ec98b7016c4a58d1d026e36dc28183b7099610d2628c2e501d2023c24184ed094a04141f680a900b6007c01b80c718963b4c7d28153095a12bc3388d9718a204cc09a8e91083614140954c5180b2016c79f80370156038437286e70e0a1b0c0c090e9213e0d7c78490b31edd19c609d86709897120c17280e908ce13b41f680ad01521504249851109620edc2658694929710b434a4935926a39cc09c8d50926b04ec09a8d40899718044a58953126a159c482868685cb12cc24183ed011e118402d805900ae008c00b802109be0b941df8c391ca23ccc08280c71d8e200437590090d961b0c874909f1e023d9462581da85cb0b9425983ed00b6016402b8fa5187239447d38f33020a132c26180c71d8e200480486c321d23c042c8915c989708cc12587eb1b1d0b96259805b00b2015c1728d051e82398470684cb098604140638ed51002402436190e91e1616548ae42e58966016c02c80570b1e04141728e391e7e3a946ee84cb098600dc063865510021bac830805700b6016471c80c70152007c15d80df026604d40948e78985f144c35542e58b36163c2c2805b00ae0b9490a8e31006e30460d0820721d21afc38581ca9253209c3e042e5820a1614259805b009a24a46088233185e43a47848e9b1ba2132c26180c7213e19544008eed0dd61b2c3f582e51abe3bfc20d848500de3c12172c0ab01520b941b7922a985f016c02686bd0d7e)) (q (ReplayFast.packedGroup 6 0x98414a43f1827601f21d2c09b002e09240454389a0c21b2c02d805718aa031c09981ad184210948aa8ce2862701b40d486a6835b00f403e401580b6005466884e709d6041428c81cb00b6005463f83130136005c2b086950a46372c67181ad026604ec6108609011506b60e5804500b6015c62a8153002a150c0638059194a2fc402681830e0a1b9484380e1102211fc1d182d905ba12f43cf87a30fee20340d6868710761aa21c3c13b22e90c4e741805b002a157c63f83130396016c2a98cf30a32015c62a815300b232946d28695184200f46d1431387120056259805b19a202b404d801508f63a0c34692b309d9078e32784b0802b016c668810518fe008c00b8cf107e2151400a868d0d1613a41898dc9077e24bc49c401580b633c40e58cd100ae31540828c7f07e2151422084b50972054c25980c700b232945f884ed12560e1c1d080451b921a0440181ab002a1474258864b0c9e016c02c85cb0bb9005641a804d0c3e005449085cd124a4b1c43482d703c6420200ac3a508da1e4400a43f180b612cc05680a919e603a402e854109da24ac24985110cc212c41d083878d021dec1f841cb80b613841c38c39039630cc61d8c4300ae04146168c31096e3812619c387186d072e0e583871865373602d8c7d19060f9c63f4dc980b633d467583e71a0136e61f38ca89b4f30941f38c1e987f33041f38cc698730e1c0e584e1187e369c619855f190e1a3461c86951b57148c4834da7987e0e1c0e5805b19a2333c63c83e70abe33526d2c4290d29368e055809b00b6013401086090bf6104c1158cef196e111c13386ed046e0aac6614c3f89c2148c0bc81cb070e30e434a8c4309d6241a61ec04d0dbe251e13089468a5f112c0ab85430a5d30e62ac8c32986b015c62983e718b130ce61c8c3e920f1a4c4838560928f099c658462780ae314c1f38c5918ba15643468878870f016c02c83870c4e377243cc9070d29189e4a38c330c4e1c362ac86948c4f0e1c313887900b61c3243cc38700b637d2313cc330c4e00ec1c384e102ae02b404d847b00b601347068f3f0c62383c6f6844f0412017c35e92710f82381c03488789867189c1f6838700b63822608c2db0ff130268b4805e928f189c1f68387128e016c7048e0d0d1a241a4a3c62700760fb41c381cb09c202ac04d805b00ae01340108c5b18de392c315841302c23e1430485fb0852111c1158d831e9a099c376823705563d72483c62b182120c611d807e905f157c9614627870e072c02d8dfa8997202c34343c784c241fa1c3c3eb07d2138422581cb015a026c02d8059009a0f1c0b084b7105e316c6378f25070e11ec318887d1eb616b410484cb1d210e1e02c8f25181212dc0b0844b009a11d427184eb122220c47698913070e1a1c92a8626905f13840e583e907d60f1c02c8ddb1c0620bc346851909c6365c7698dea905f37fc4a38e02878f015c6d143898ab245620e5cdd1105e14640e58f051c2d072e27081cb1ba220bc61984b70a86112c1c489070d1a13840e58dd1105e30cc25b81610a32112c02c8d97078e30d4212841b1bbe37c4708806f187930d602c804d1a42344468a840f1a3e01bc74843c78896146461981610d1a365c1e3840f08ea01a425b81610896177c2ee859b0b4e30d402c804d1d22373410584e310cd30d602c804d1bae37bc6e78819222243a21e3c3c71be130ce28c80571e0a369a417cdd103960e842708057105e12dc6168da7128e36aa417cdd109c2072c22589070742015c6198c35128e369c0b0882f1a423116215894a987b0134748482f8742251c34683c71be2350434a80591bbe015c6d380a9009a007c2908513020a04ac6e4882f1b710f1e01a80591bbe013400b8021041209841e386ed1ba608cc2cd81da986b3c0470b4c338896015c61f8c2d1b4a103c0b08c3d188602b404d847b00b230cc0268631188a30d493b909517f1374627081cb0896241c02b83eb185a12dc1c485451ce50e266d283888d5b1ab42364da580d201bc606841b18790e261c48057185a0584026852f0dbd072e48384e100b633ec70481cb0a8a1c360828dc68397016c61d8e0d1e7e1a3402b8da502c2110402c8ddd009a3c2c84b86df0e1a1e440e5846d0c3e177a0e5c5850b36374401c82070342072a79fc05900b637741378e0e9e17016c034806f1a3a106c7034f09842e3efa67dccfb0ab23c12780c4211e09241e78089071e0b108c34a4f0180b630dc6fa83eb1bed14be3da852e920f016c61b8df50d2612bc28986ab082e1084270852300b6015c1f58e4d1f1e3a147cb84b709e6219416689071dff194c32684d88d6f1adc254482f819e20ba769c44b009a058425b88311d23082413087c10ede1af4001805e9d07016c67a4e798352416a70dc2672131386610391a29c2b254c14788d69c2709fc1048f189c1708447df43c784c2068411d86ed00fe0f1c3668e018e2607c26f0c0ab01360aba6eac4130d29372e01180170c0a0efa6d4cec707d63b22620cf9f23823daa608c6050bbd2fbe0118017224e0efa3edcf7d0aa63dfa31ec6030d29162e02d80591c31152e16d8fa089c3152c270805b18761f6c7048e0d1bea1a3431e892b106a0fb461c80591bba01345f784df076e242c2c5892097df016c61d8e0d187201646ee88651882374231ec4e100b6) (ReplayFast.packedGroup 6 0x8cc121838b1d550e8e00f80a902520c6c055809b00b60dbc9378eab21b60e2e02c805b1d4a06a413390c30e461b443f542d98396016c02b81891c4e031c02c8ea5002a02a400f909f04c21af485486e923663b0c16c81330716354449a926f02523aac18d92288717072c00a818900b60b6409980571c4e031c02c8ea5213e1af437491b30d8a1cdc13082090136005c045823305260d9c3af805b17fe1a4216cc05b00ae389c063805922523a920c4c1cb002a00dc02d805900ae0e8c16c83f507160244049815302aa392c71c8e5d1c860fb4231909f0412394473086bd0d7e1b0c363868d20ee418438587070f22062425c84a501c2003c06581ef1b02139c49544b980ae016c02c8e390046005c43283bf1c6216140d0846d051e07221c5c0150396016c02c805709723cf472e8f6d213e08241308827071512e600a81cb006e016c02c805707da118c0c187050d821b9402f84b90a96427c71c8f330a4e3d022a5c05b00ae3d947b88e430a4f219406384a501c1130602d805922fa3c9a1fac77907ea118c00a84c105b2072c01b8527018e054c83144638a86118a293c05b00ae398434685211b2d0fd626082d9074600540e5805b00b2015c7c38f3d1cba031c3cf83f506be0dbc2a590bc87eb016c2938e8f0156026c15382af0c06016402d8f3d0152007c34a8fb10a2a050c137873f1b2a0c6c03483f48a4f015c02d8e5d00d6492418d868a89830b641d180150396016c02c8057104a041c26085271e7a3974747879f24920c6c345835f06de42ec7d0468b80ae016c72e80591e7a00dc05580a9009a20f435e838b0dd209b43458810907b015c02d8e5d00b23cf405580a9013643a478382a70496499c1198d951eaa01ec86c90fb1f411e7e063803721c1149e00a83ed0f3a139c27184eb108e212442b847f0cc21adc34044c1904a00540e580a9009a007c0958527107a13043ce85430f3e055c2209148907b016c02c883d1e811306054801f0256016c136884d24de1302426c05b1f4620f6289856f8d1a365a293c01f015204a418d882500b6016479e83f504da099c7d0926f1ea90fd602b805b1cba016479e80370156026c1c590e91e0e0fd4244c315054d0fd6119824b0486365485b8f548717054c0638037009a1af435f86c30dd21f048308707100203840c184b3094a150c29380e909d90b661d18015039602a404d805b00b2015c00f8017026604ec09a82d91e7a39746ca8e8f02a6022c094823306360e2c84e82451e0e3d5487481a104ce43f21c5c01f015204a418d805700b6397402c8f3d1eda213484f8209220a1af47d090a924de489c7aa42d9839604ec099801500b6026c02c8057009a005c1f6883d05b2392c71c8d331ca23984045842b0d1a106c1198d971cb6390c426806f087a427c10486bd0d8a1f0439b817b05250b6600f81330152072c00a83ed107a04ac09d805b00b20b646b48f33085a40ca16cc1530396031c0548133003e00541f6883d025604d409d803700b601344278bf71b06366434685131b2e35e4426909f04121fe488286bd0d7e0b7416c8d8b0dd249bc4008d7300da415c18987c109120fd42b7838a909f026c00b808b0c1202a400f90330255213602d801f04c209b41338f6324de3d2241ec13500b624d46228e8a8f47099c411479f89ce138c27588471092215c23f8661097a1e8c480479d88c6213a3bcc057020d1a2e8b18fa087470e8c0a9805700b6055c72f81511c42154c02b805b015a026c961847b1cc20e966179158874700540e58037015a02a404d805b003e0e9423d868b0ef21e7428e85210a2610840958935104a211c3cf83a3109a1b341f88d990c6235e4104883c909b00dc02d8057009a1b0402f909f107639843188e429077421c063881103be1aa23cfc0ab0152016c02b8d8f1ca23a2c1f880c721f61b347ce908723651e7602d9159231600dc6cc8f7107e21dee865909e8ef34b0c8c6468b815a026c23d801500b6072c02c868b1ad2109c8ac8f408d17015c02d80591c72031c961803702760fc433886cd0d9e129484387071002060c25984ed01d2149434a92c50a422132270c13b21c60fc2260c26f04ce3d5a25cce1300b63c6425ac2071dd90e9625a8389002a072c01b87030d96117c02d8059009a471c1d2882509ce138c27588471092215c32d847f0cc21a0440588030ef21e741f784c10746031c1f886a7035635a225ac54303060e960548133003e016c0e58389126a04ac287813b1b061a546cc85530d1a241a1c4c5191b49005602d81cb19a200540828c7f0712150c02d805718aa054c06380ef210e1c1404d8017030604cc09d8c211f92022a1c4c05b00ae31540e58cd1002a041463f8153018e03bc84387050de21cdc375838919e2118c0c1813302760e9461044638a8a01721d2c05b00ae31540a980c701de1bc439b900900b2329404d804d002e022c11984b5196e0e94122846708c6330c41a8261012d12d602d805718aa054c06380ef210e1c14375909b00b23294054801f00da099c0d4876f2186118418d8183025204d4634438980b631fc056809b08f6187c1c484b5007a0114610842519c512d6365805b00ae31540638059194a01341f88c21084a338c20a83a519de32dc1c18312874b026c00b808b0466016402d8ca5074a091464a8cc3040a)))) (q (q (q (ReplayFast.packedGroup 6 0x36a47538ed9095e10ac4328d551d3a105c03490e903424a4c76b4189802a0fac0e580c7031212bc21581c9049e20040748c50839300dc02c86eb20121b2c36183f100be35b46cd820710ca358a0c4c01507d60fa402181cb0152007c7d4868d0a42144c28e812b09da3a34259892d026a215c423868709021ada047c51909d6139c2a183e907d604140478315031207246cb8fa883930fac055809b00b2005c6cb8f451db20724099813b1b36106c04590b31f6a091495a8f0d00de11143d18f588393054c01b80ab1812060c95a870321661b2c1f88d9a831300dc04d80590046005c75a8f731ed23c740a983bf10ca1614778820721d2068460486bf026604ec3858d7b21260722047c4e707d60fa4047827f00b208247a28ee110ca3cd2047c4e707d60fa40478bef1f51023e01b805f0d7e418435e84e309ce0fac1f48105018e0164026808f01c6209c4338f351d920f1413092cc811f00dc02f86bd20ee1ba4063805917de0fac1f48f351d923c0c130880103420f240f84043802a072c02b80170042062462780c7068233541f3843f19b2333c0478161096e0b7465e82fd007a010c60e8c6319210bf61e581890396015c62780c70682335400a843f07ce333c0478161096e0b7465e84b90dd641843bc8cd900b2327c02682fd1b96219464881a10d4e0e141fa8cd285fb015c62780c700b2327c054809b094a038409984e7033a0dcc26f82fd199a0b6c44e43cb831200541a08cd507ce0f2c66742dd80ae313c02c8c9f04c20f2c3b7408f8ef2062400a834119aa0f9c6678cd900b2327c02d805719ae155404782dd11460bf434b8cdb060616b432885cb12490b76074892b19ae015c6278059193e016c16d82dd199a1a0440286970f8a336c2d68de5124912e63bc8189002a0d0466a83e7199e33640e58057189e031c02c8c9f00b646cc666824f19ae155404780e912561a5c66d85ad124a172c328858f06061f24451880b05ba1a021d2c44d0b550d060c48cd90ef2157c056809b08f612e460e8c93002a0624669844500de072c2a58ccf008a0e0466c8057189e031c02c8c9f015a026c02681e70ab631e4417855f08f60d041d28c6502b243522a5c189015a026c210854b08f6456466c455b80b2327c055804d00421dfc365831307f632cc2f0822b046601fa0f3c03d00d2031c0a983f10d9a1b2484386a90f82079c076454b8abe1de2293c62d0d29062600a83eb0396016c02c8017004206242938c5b1e563e5c874909f1df63d7c432859b095e46240ed45278396062400a83e9015a02ac04d805b00b23c046378f2521d2427c77b8f5b06874374318824d05cb1c3423d4189802a0fac0e580370156016c02c8057009a008435e86bf0ec21b2c0c48c6f1e5e393c7cb80c7081e10947c88d89088a0e141fd807f06261784119822b1ea506260c482e50686130620c83f5882e1a521a1c1cb002a0fac02b8e4d018e016479586bf20c21af401b8f8f00de0e1493c80e31df50b960c48779015a026c2af8c8b08f5093e0b084b701dd062635e86e9002a0fac1f481cb00ae3df472480c70312157c3ed8ebb096e20020c4c01507d2016479283eb1efa1b1439b86bd0efa41dc05680ab0136016c010847b0c3e18c443e8f5b089a16b41328209052a426430b823324da3d2a00ac1cb015a026c02d8059002a06241fa8f2706863dec6378f870abe11ec30f82e50c623e347ae8265213e1b1439b829706be093c8ac434380b60fd47c581cb00ae016c1fa8e4b018e005402c8f27006e0d0c35e86e121d2038c77c434387ea00540e5805700b6392c06380370312149c7c384c10aaa3e240b084410aba156c2a58f5d06e60d0c34a454b80b60164793804d0412098449444c1802a0fd402d81cb006e062402b8e4b0a4e3e1c02c8f27009a152c7c4816108821a2c7ae84c104c2427c49486bc8d170fd400a81cb00ae016c72580c7006e06242938f870a963e240b084410aba016479380a901360dcc1a1819d02661a2c07780ed09660b5c3fa8023002e0efc45584ec8d1700541fa805b039600dc02b8e4b018e016479386eb2012418436180e121d212944328ef88abb015c02d8e4b00b23c9c02682fd1eea09b416d88292101152e1fa805b002a072c01b818900ae392c2938f8700b23c9c29180e900ba24ac2a5855d066e0b6c17e88a28abb016c7ae81791eea0dcc468929706d5152e00a81cb00b60fd401b81890a4e3e1c291805d00b236ec793452780ae016c72580ad0152026c026855f097211ec6c1840f0c3e0b943188f8d00d23e1402f8f5d04ca112435e86bf0d8a1f04365873702c20a5c7c4835f247d038e43284a501c512e605684270ab9122634688650b3612bc8c085de87eb04140c44393851e0db21c5cfa707da3eba1a1c0ab01360b6630086090559093e054809b0a420e4a0c4c0150396016c0c48ebd05b23acc1a183f5049e016c34a842708560e2a1fac05b0156026c00b808b0a423b541d1c6950c5a0aaa1a1c05b006e35441a183a30d9a01ec11980ab013612221d1c34300b6015c71380c700b23a9401b86c10dca421c87480e123663a6c2528ec31daa21948e0838b9d8e0fb4768434380b6354402b8e27018e016475280ab0152026c00f8133126a04a418d83a31d86057c13682db2366441437882070ea63a6c1a1835f054e) (ReplayFast.packedGroup 6 0x18da16ec6eb05ba43520e4c01500fe07240c48c3f04c2010c0828dcd02a6072c063804d06820bf4231818705ca0c5441542fd839209840828dcd02a6031c054801f05fa46cc16d86f1210e1d4c3828f8303020c6c0998135025231b217ecce7008a0e040828dcd0392338418a8153018e013441582e503020f0c17e8cbb062643521a0c07f002a0d04226843f1a050d0603f8189002a30fc02181051b9a0d841af83411b4e07241308153039602a404d804d003e005c1d283e708c633741fa8183026604d40458c67046604a4937831b196a06a4861872324f90fd60a980c7009a1c14172908700da01ac4088cb518ce0f2e16b9212874b04146e68361039209846e4868d02a6031c0268ce719c20e0402283a505ca43541898cbb0786060c2a180e08787007c099813524de31b21d2c8390522209a070c0c70ede1f0425986e101c10d0600a807f0392062461f8261008604146e681530396031c026806902760b940c1846319ce0e040f382fd889a340a172c7050e02421c3e082dd878a03ba0c4c07f0086041400a81cb031237346e481530d1a350416e80911bc2357c119835f0496369c01e813b22e50b7600a807f0396010c0c48dc905ca11340e485ad0c3e1a340828dcd02a60b7467384631b2e0bf428c883485fb09bc0268da085bb005403f81cb008606246e482e5089a07242d6861f0d1a04146e680c707ce0e046cb82fd05ba12dc127900b07a50b7600a83e700fe33fc2a782dd193621a217ec06900de309420e8cf885bb072c00a804d05b90b9668183e719d90b7613785ad089a0e04022883b0fca186a0e4c0591b72328a0c4c10500b6016404781890c5e172468381a50ab24b143558521084e21ac42985ad195906968c58189815a026c23d80910ab23fca048c0ab01360aaa047c0ad0136024203fc043020a00540e580ad01360fa4047818900fe109476681a51d6210a431882e4834f156423d41a580b2109475180c7015a026c84f86bd0dd2093c765855308f6109c8ac407f8312023c00a83e90086041402c807f1e023a8a03fc189011e00541f48043020a02b404d807f19f63b34048c68d0c623504172407f8312023c0218015039606942078105018e02b404d8091213e1af4374824f00fe0b746ab861f0aa611ea03fd09f0d7e1b2c01b81a700fd024601b80c7009a352475b809103923a5a16ec037018e427c10482610d7a1afc36290610e6e0a540d38d591aa6038c037838524f2350a0d3c233018e427c35e86e923661afc83086cb006e013400f8021012201f411b81330272069c0718e751d8a484475641a79d323a549378e66834b0624047801507d2072c0218105018e02b404d8eb1213e098435e86e90efa093c765855308f63b3c30f83a48313023c00a83e9039600dc06380ad013601340a981890ab211ec210842708220b741e181a71aee3d9c09d844518bd0626047801507d2072c021804d03120f0c0d28df8834f054c06386311b263eb409d844d18bd06960a98037018e02ac2a1855309ce069c0d28475070e0bf412791b31b3e36348e08d7c85fb02ac04d908720121c14361818721d20d7c1578d7f10ca35720d2c153018e069484387050306061c09d835f1b2643ac6bb41a78a86054c055809b002e10940d2908720121c143618183030e43a4099835f011611d415791571dd5069612791b318823eaa0c4c153011e00541f481cb006e031c02c81890aa6139c27184eb034a069c12784251e6d069e2a1809b00b2005c8438705030604cc04584750852109479c91571abd06962a9854302a6072c063801500b206946b38f37027641c412741a58aa6150c0a981cb018e005402c804d081e0bf41a08865070e2fd46b58d6f1ab611141c284b7049e244c37586f30d0e1dfc3538775100a0fe40d381a5103213c432f87f68683031c6b88f4707e24744127418982a600dc063805903120b742078d051ae23d0c1f88671088a0e1436686c90dca421c3b0824f0b5e0fe217ec06900de35aa16ec0ad013611ec02c804d1e72359c318806907e23cec78b86c9089a09943e04189815a026c23d8059084a456479c40e187960382047c01507d60fa40e58043020a0164047818905ba0bf41a0894b1e690d061f483eb0682252c7d443c382a6031c84f820904c21af436086e920ee20041e483c523b50d060a983e907d6031c026868d1296365c7b4909f0412098435e86c1104e425c37483c510010bf61f483eb006e031c02c834105fa36446b68d9b01c61a3437386c31b2e427c6bd42fd87d60fa4063805905fa3d140e48f3485fb04ec0348037018e013417e805f229a054c01b80c7102220040f081df07820f14839434187d600dc0638059009a0f0c1a08f4501223c321e1c3eb00b235b46b1820721d21af4374907710020f247878d9c86831a341f58037018e04ec1a083c300be1af435f86e920c2200407084b30797129427643c39b2e3b821a0c68d07d600dc063804d01220bf484f8d971de10bf609d8037018e4342048c06901210b761f483eb006e031c02d8059009a36a47538ed91296355403481c91d3a02460d0809121d20f0491641c9806e005c010859b01c6076c37282330d9a1faa048c1a1040e01a487486bd0dd241dc93c80ef078602440f8418983960054021808f07d60fa401b8105018e016c02c804d0312)) (q (ReplayFast.packedGroup 6 0x15c34a83890846389472b8d3102ae0e1a0e4c07f002e010c00a870d0846189a03fc017008600540d681c9255e1a3403f8fc683c30ae416941c9802a005c0d680570086072c01b83eb1cca1a3402b80591c7614642448e33040e06846cb8e4504c21a5430085970baa10b42d38d3503e21c5c41841ad80ae30d41f483eb1ca9069628e84b081c718147e340e1890212a2048c03d070d01fe30085970bbd017634685de802f072c0638043002a0164082807f01c2072400b805d00d201e401e809101c61a4c28c84af0a262194355852110d61e7403e8c73190231c40c4c6c9070a49e2071c1cb002a010c082807f0392038400b805d012201e4034843f08be15bc0d6818918ee06940b080e2835b372c21a41a583960054021807f01c2072400b84e709be120c0d2409180b2013464381ad1959017603f80e100b201746228c1680bb038402e84e71b963f1a02ec0150396010c03f80e10392005c21f8105018e013402e84b309be1394048815308c603bc41a892b210e12143b7870504c24a640c340919b96304c215869480bb00540e5804300fe03840e48017020a0244609842b034a017423384b7230224420d2c0e10086041403f8015190e1a34485892b079212ec34089250ce6162a048c1cb002a010c03f80e10392005c231890b079212dc25d80e909da00540e5804300fe03840e4801708c603a44958681101e1d7c4028743124a20d40a9843f08be0e84063804d091e248404881e10d5a0b940d281871f9e0a4449e41e184c209bc665409183960054021807f01c2072400b8463106a054c21f8105018e013413f81a50ce607843ce8183241a1c2404887910c3e11b20f0c26704da04d419188b9256e228c0f08868834b054c21f82e52102061c16d8364802f04140118017034a0efc25784e703ce07a44a58c2483d304140d28023002e0efc27384df03ce07a406380ad015201342128c23182601bc222838503d6054c60d8261074a0b7425b877f184e0bf41fc41e980b232a42128c1683cf005c01183bf094a031c02c803d03ce19c463941e7807a031c056809b009a06b46418c8108f611141c2861f03d20d040ac815f18c231ec18987e30b5632220d2c10500b201340f381a5195206b464141a583ce041421083b7034a0f021e1d2410a990f0601e80c700b20f042708c72878300f4063804d035a31dc6408261088a0e141a0816102b2057c6428c6118f6154c07484ed09660c4c3b6927719110c4e026801f0d960c4c03e8c75026649ba1a0c04d035a00f403c8069018e007c84082dd05b61b2c1898c7b00fa31d4099926f10d506b601e8069018e054c0d683f083cf041406380ad0152016402681e7084a308c6098c1700de11141c2815303d6306c13083a505ba12cc25b877f184e0fe42a982fd89de15020f5c4210349079e0828c83184a10ac0f38cc70ade34020f3c42b19f2111403780591952031c13083a5096612dc0f384e717dd079e07483b709d9072626080e0835b1b34365908705ba03bc04a83c103cd038e01e805918e60984063804d05ba1bb4830823b01c631c20d5c503025506260a9807f0396031c00a8059009a00f409d81ad070e1b2c23182dd1952098466340e180fe010c08281cb018e005402c804d0312072417e81ab0786054c1a0841501c2328c6608c1f04c204ec0d686cb05b9038620a8153018e01341c08045078a148c07480e1012a113416e86cb07e230aa070c41501c207ac61440e182a60164026813b03ce038464e8265195d0f16022838100b201341fa84b7078a309c0f38caa87eb054c063805901de1bac36583f1182e306c613826108960e921a0c10505fa0f0c06385430aa60fd41c0804502a610541a0844b070e309a1a0c059009a0d0464e81e718350d060a980c700b20e1c60b8341184d0fd60a98059194633046748261096e112c3b743c3990e07ae20980ad01361c34649847a8357005403f81c905fa062402181050396031c02c804d03560f0c222838503d6328c63e8cc119ba09840a988dc83d7031c02c804d03d631cc63b8c7b04c2057c46e41eb818e0164026815303d632fc64e82db04da42020f5c153008a031c05680a900b201340f58cad19421a341b08263074a0b9425984b7030e06046558543027613b42a08c17084e47b20f5c153018e01341309097210220ec35481eb121a21b21e1c059009a32046538cc519be054c13082db19fa42020d5c01500fe072417e8189008604140e580c7015601640268021035632046538ce5198a054c1c0804504c20b7437b86cb0d4e0c4c0d08cb9192e0f0c908822918d60c6c09a9248878708cc12491cf18450e960a9876e835700541c28445008601fc0e482fd031204140e580ad0136466c1e192c308f610dc1d285210a26147402286ab10d6211c25383a910a20fd40d584e501d212dc42441ab82a6211c32d807f0396031c02c804d09da215c25989030d0e03bc42988030dd6197c36586a707e206ac60b43f590d601640268c7318ee321c63082610d1a056407043c385fa04142ac855309d60f0c0a9816119090f0e34a80ab004246f42fd822b0786321c6d58c84878701641e1887919590f0e1c28445009a079c61e8c27096e14ba1d2c059009a328c63e81e7183d0d060b084b704c21dba17ed19b00de01a461184111ba907260c481c90c02) (ReplayFast.packedGroup 6 0x353263fc45f086131f63fe8567251d31ee1488a7498f315a4333860b0b6307942d840ff81fe051a200c53b08021422600c1e51801247622c85408bcb478448e85e498eb0d6481746b38a3e048c3594c6f8cd23f52633c92b066600ac6334c6d8ace16248638c6b8f4a1f0a634d1a907c9319e01784a3037d319632c885298c720a42c64c618246315a62fc1230576315a3aec6b50eb9317632d92a098b719848f44c49869a47e4624822a8adf15c42b743498cae1f843f68759051e36cc85f91ff0c463f8433181550886183c1a44c598212315e80b82d298a7079c1a6811b23f231241158c4f83620b4a624c0b3189112be14884ae989b4a543d44c49a372311e2a0869e98830a3c95e8fe0987f0cdc10891f8987b126c4274c3b802a23d261cd2550c5118961478624917322e43484c378d0e12bc402880b0f2a1c6c07083ed05a607041074c3589361952619c2bb062e0b3a3f8c28f0fe130c61869042985f1e9427b4c2d8a460cdc35b4c2b851e188a613c105028d24f60e0824083cf0d3449e40f981f2079a3b2c6a30eca0eba612c5230d39308e24084f68b2f14e42cb4c21851a47fa60fc28d047930761458364982f2efc2408b98982701c403b8099014e4a2a607c3dd0b913026039802712552ffe22c887c97f715a430585e697ef09cc05c82aa97eb0b1c0188bf1823e24aa5f7c0a10a812aae2928bba92ab29948638a5c92972f242928bb8858f0b1c1648030928f01bc91e493d866219348fd493b816602841554849909210da49cc437017611ea183c6610cc62aaa0f3c2c106ae19dc0f38306926f14948b08fba8ab30d2c18785588e571cac3ad836506da0cdc0bc832f029a084403c823e92630b041ab8330925f1f843ac836c925b15f432a41e783ce0cba495c333066209ec11549298c02460a493c5ff0ae217342ce49258cf2195217ec67b05f924862888493009612c248cc60323ed0cd61608334922707047e847cb8f9622f2488c47f11830ea446087cba5521f2a487c481121711fc5d54907866e0d9a482c7c70eb5240e02583be9203071c7e848dd9a3a12dc69148d188fe1aba464c5650cbe3f422d2c5a50b3e0eec48c48b98ebe42fa455c65b1d01228e2e8868e913b05fc09e823706d121f633586988d071964341487981820a9a436c17f214d21ae13f825490d308141b248678dfe1d7c0bf8333065e042419b813d06d201e413f825690cb1284093850690af121c7ea48538ace21467fe8588909f19d432a484d8cda172a424c40d08a210e2423c9270a9120f628e83b9096120ee19c877a9073005447c4835802a2322418c6610d0520be1ab86770d4120ae33985710b9520a63cd87ca904f19cc2e5482582da0344095481b817e11ea40cc93b0819204e2b28dae9023030415747f580620b243f2c49d0ca91f8e3af83648f6f1e943db47dba26a0da23d1c3a920351e7e1ee85ca8f3b05fc3bdc90f0d09075e1dd81d70b451c5e0b280b48e1b0144844470b82fe0f0a381c6590bd11b5633091e68da306dc13c82308d6f19ac34e46ad82fe2d1a355c165033917a62b385e88d5305d48d8450d90821432345c44322290e2e22f838a807f00fc4184671889a49d2317c0c121b9189e01e91ce843309a410c43ff888a0ffa2d7c26b103516ae02a88188b4300d440943418a220d02260c1b909810e26025838883d710f40f541ab82e206aa1f8c03d07e1165e28a89308aaf05ac2ab458f8bf240721e0c171078101fe2db807e8b1709e47e9457f8b5a118a1a0c123068115be2e7868f0b8a170c13e82e908b613248e985a10abb06bc0fd455b9f9608fa2acc2c105fd15361a78bfa8a971fb4311452f838e482a278c2750401138636a8001001a494a260c2e703fd12ee0d781fe897315cc2fc859e896b17ec2f744af8c5249543434489a0d20182242c2bb0661120e11a90c888c74b2c7a843f5835224da1e3c539240d0e2e1f5838a878b0ccc1219016839700d40e543c181ae25521c4c2430b360e1e0d881da8683124c283431388861bb217ec65507220b962be803085bb0e347f141eb87060fe20f3c1b72045072e921805e83933b7c10484b4835b0c6434741898bf615fc20285ec822b146c31e408f806e017a03fc6490c9e412c13a81fc8087197c2b289050d01005e2d68ee4802b015c00b8043002a01fc0478115020a312208ac3e907d6062402b811500ae04142108e248313015c056809b031211ec08291591c5506261f58057022b0414714408f80fe015c00b8043002a072c02c8115006e0fa41f581c9011e37e471d8e651a6a1a346cb83f10ef63912047c05700b2013434985130d56062421084111c6e39646988e1f1ca6023c0348445078e39020c4c51d00b2015c0d68e3b1cca34d4711841710ca01a41f880c91cc6062471941c9839210ac21381ac83930fa402b80ad0136072423d842522b239620e4c94b035904560e5801700ae079c607813b007a01a402c8c4d02f201fc0218015015a02ac04d804d00420fc436486f50ec207a43ce8c59258611ec0e484210a26104462986ab18ae0e04623844507f63174064815120fe04542f0808f128e0c6c11841c980ae07220f4c5210299079e00b807f002a079c62281ac83cf015c056809b08f6109c0e4d15918b901fe00b8015039601fc0e483e9006e15642a9855f0a86))) (q (q (ReplayFast.packedGroup 6 0x1a5c0da81e702f222ea0dac659214e13e45a3402381f245e46308bf118121964633802308ee1a6c19b81b511ae222c70a8a80836b03e46048bf118c2319c011869b06b2132c32a811b073a2fd40da82d2873b0e441ce834889f32d142578b428997021c0c881e888ef45e463a8477004208ac1978337002a30ec44092571069071663084cb23f6318426591790cb2071401080ab110a233c48d822b18fd132e3358673179217a45328bc5095f182c39541c581f230245f88c610cb245e40e2802308ee214c5e444778236318460480f918ea0b4c7fd81db003a012c1a48bff0819008e08d864b0946008c1c8839b069211c61ac869a8693146c0f384310282020c45d85350169079e23b8471016907161988c67066e19ac5c58b3281f303e488b81c520762f4c32b904d115a2af20e2c2bb03ce0aec0e242b18cae20c20e2c8ad095e0d2428f82b10cae03e488b82d30382405c08484df038a316c5948a590fc21ff450187590e5a0a2c85f824102f201e40a641c589be147c5978a610ab61a040e28a08895f0d242498c94856303e481d911705760d24169901702462f0c08d8109038229bc27c8a1b167e0a2c26f8bb3218e1eac3d7872d0ebe08f4158836481f30aec07c43f7a04e0df2183c6790caa0b962bd82e481f318941fb830709de12bc53480f90a3e0b4c80b811b142213e459b81c50d0d12be312856705a607042574341876212c2183c3f711a2132c5de8341060d234626f80f8899718941fb83490682297c5d486610996281a3d4c02f03b518961fb903b06920b4c80b81230236070428f8a6b17b613e450a8c811671165e64490c68997159c48044af899616221a0c1230662124c1a0869719090fde1a482d3202e046c09184f9095e0b4c80b81090b2e316c45684df0cb20fdc8268ab08b2f12bc16990170246070428f88ad0b2e298c5988a0b15721a140e2c28b0389165e26f92610ab719843318aa889f331241a681b1065d12be81d82d3202e048c084865909522f243ff87a5218e137c5dc44a985a60fde0e08c64875b23443e1436b893615ec492434981f218941b582bb0692079e0f3834d0246156a1a4d117141e445c5338bcf166a248c48f831b069245e45e8436b86d6079c091811b069a0aec1d6436b8c4a03e488b891307ee445c45682bb14561a14402875718be29842cb8a590cea0b4c80b81091846148c8bc8a6d0d4228e45158685101e1d7c19b89cb052212bc2a2836a87ef189488b80f91226195c88b83f7209a22b456243f7a22e0fdc45686570ffa1cb482682bb05a607048bc8ac71f7230fc92b43f7a22e22b415d8a850cc6317c597848123ce1ea48f29017021213e41fb9179167a0aec5428663090247940e08681100a202c3ca871b095227941468c372052083a489d259115a2a82312c0f92076445c5ce82bb206e445c81d8a6f17a6196c59f88170f5a317c5e184810b2e2ecc33a89d5066e3f841458a1a8b2f0aec62c90c681f30c1c52889f90c4a03e418385970cea244c52f848112aa28a41ab89310212284a4aac9550c49244e312830701f219d4489869a94a742e42344a1394a64a7a489c35712260cdc32c917914252a0632c8fe092272cdc54185670cc6244c8f249f9860e27e4528c34d2371171e2ef85c693f303e45908a51172a189454091f9042245e45cb828f13f2071c641823c95030d5c4aa8a9e8c4b0c1c2cb80f90cea40ec5df8c170c4a19644eac4850212275440b462581f240ec1a68b39066e29ac32c925722f22f7207cc3070c4a03e2513c8c50c6a45ec31946258cea47ec62e862489971f2426546258c4a46e24eac69d11331eb494e4625a076165c3128a65090229dc4608a4e912f14f434c4625a0760cdc15d86590c4a214e85788528e5719643f087ff10a61fb43eb8623046a321a312cb451fc20a2c51045e9a2f22f2a07cc3070b2e0aec62980f88ab7046c1d6d1f9189e31220e2c8070e5503e6636830701f20aec4ea8a2723f2084424281090b2e19644aa8a811546225c44c8a9d102e17a43d6852122f2477c5528523051e156c31284f723fe22f402081c508ce0eb2529c757184a13da4eac2bb13aa289e5298a270ace198c48982d293ab0cdc32c895515023f8414589d498db0c1c81d867523f6295c32c91f5164a3f841458a00860f0c1c443c2bb206d21fe10491b4860f45e4443887f115a0c1c341487f910e196481d8a6b16722f743f087fd0eb21cb41c98179142a07a403c887e910f45e4443494b820a0532443cc5f057640ec290888705a6070480b81091722252a4aac6592099252e6368c971936255461191e1218e252c3128bba993719647eb4c978cb2214c5e44c6d96662cb46368b44972319649504b8b94ca495c5e5488798be0aec81d88ad05a6070480b81090236221c19b91f9036208ac0598c46910f196464b8c9b0cc6221c3e287571fa235343218b91218a2e2a64dcaa51502495c5134c9794ae2c9492b8ba6992b048c24282bb190a1a5c49f48a38cda228a5f8c02b17e132061458c810e55284e7f092570516284a649c08703d13226084814698ff0cbc19b92568c4b0fcc14786590d221cbc12080791f721ff43e4925d0bc60e8463f8624990f159c2f34c8399063532642d27f125522f67fe88bc99071cbc3e6455b851e156a3aec28f1f821d741b24c818f8e) (ReplayFast.packedGroup 6 0x310e6f98c430412378a699c0d5025133ae1f583e719d534c615a83392501341e03880732469297e302851d076e297a682c07100ea448a493c9270bfe18cc31a8421231532e605280a306ba2432658c269164d1c9e03b80751b81170e32686510b85179e11e82170bce1c9a647d0a11f7d306e03880751cd504360bf892e8217042c0869072982b04e46a24935926a32e259bcb37191e305411a8c1a991f08dc11c8c8e991b0294051814906b9306603a807322812cde60c8c8d047632c22d2c6050b491676302859c83c714741db81e3166d24b6339892c9a0700b424f8c83a3aa320c282457780ea01dc8b641cf8aee073c59b4cff8a7244da67ed205029133ee0cd84ec99f3031c0b080ee99e7140c7fa47d58d721f52678d111186d33be82f858699db1af402f4ce98d9601f2673c15f129d1eae2ef87aa8b63199c2d84ce589e218d2671c5790bdd21ae19c8fbf06ca08444354ce186723f8266fc27f04a933767fc884c89ff09f482781fb03720b321cdc39b09fe103266dc1bf0455335e32a85cb209609f417781fa99a713247fc4433a05e10cc43e4a9d8b9a17fc54e863299a319d429f869c999b11648e5433182e20cc217ec6730b890b0e16182fc981f07946074c99999a379c64c4ccd999a08241038ef2999b3b8c1058f1e98ab013c028805518a906162a281849997013c12f8096993b32541058c9c998f143c28d812a996b0e0c1fd8ea9075d2e2e2bc8b8a9967331c6598cb4998f04ec65a4cc5827604d469b457f889a15fa661c66703ca2f42660c45307c532fe7df8339215532f632d87e0997732ec09c81351a9d32ee69f813b1ce132e665c8d1c996f32dc6884cb99b8e04dc6db4cb79b5a04dc6de4cb59a9604d469d4cb3827239b2478c5e311e1226e44d80b4995f08246b84c9580723252656c03900c11cd638387349957082438a4ca9819e03ba653c0cf022d32960df8228994705bc195912a994306fc8124c9da1ce0a4a64dc26320dd01762cd805c992f351c34a4c958416017a648c385088a0f3a644c03500c1321e6d986630cc22a32642c2b50641320e0b881288e3b3454687871d1a2532062b885cf0b3d31fe0db827903f50f9622b839507c9004e006801320b51e562fc879498fb101c8ea4c758a1e14c42834c6f8a220f1a2a4c5250a9131b621e846a8817102c28247dd8612468212ac5670f921f7412a858898d3012c1c74c678cb231f2630c4f31ced317e0b28073017e422a62ec1650251316630086090551315e02790f498a7412c0ff4c4f8b7a3f92624d035204930fe01b80c9026a045c51c8060987713041f28c69005e0bb40ff4c3980ea09e405a4c37888a0e141e64c358192054408b4c2f82c2452a3cac5730bdd1dde3ca8776984b0cdc61244bf8af21bf2245c0c7091612fa470c01511c1305e08790c6981f0ad416f44bd88fe12f2604c181214a01825ffc3e91f512fd60e0920a97e3197c6d94bd1856a0ce416f4255990e0704108825491cb005447246fd8bfa1bf25dcc30920592ea621f8ffe972f099490f4b8b8bee17ba200c5130801075e30481d6966f181484247df8a2a1f7a598c6591cf92c9e0289080964305548e44ac5887a3e4a2b7c0511bf910ce336856e886310cc34984309573054c4a74ab187da2aa601d80608e2b1c54361805f000a07c2552cfff07d6402440080110006494a0f6c06b03d92a8e32c87e0853f0a7c14c80b48ac3143c2b04aa198721a0254fc2911fc12a76462890d0b9a45ec31a4a27944e2432541c1c10b192a06147836894d30d4c1a880b48ac314c42b04a6782fe1522531c25b04b20a641184a618bde162c2e54a5f80e201dc21b450b80e601dc2854a5986720d9251cc6f70d7d0b161de82c494573c8c1038ccc8cfb19f461a4a2983b2248a509c59b073d08f610b823c94170ed424a84b08fcb19e43f24a079ac23bbc11b8ee6871f01dc1c7433182ee0cc24fcc09b01560a9a3efc1210fbd08b6139822c93ef1eac60749d5816627524f2c0af20d9275605082a68083010403e4955836208ba4a9c16f0e7d0e3e1c78030929f031c077494b8bc6086a4a1c45b07bd24fe25b81ec924b0fb4107490b873a242c5c9492391a20b3a48fc67b0586195248dc8d10ca91f5e01b80608bcf1f5c2f34913871a2342440c88119223ba476e48d1857a0afc01842c5876a235a161c2c3058922064688880858b0b14018490180a63a4246bc89f05a60af401848d18416081464f48cf84123cba0c5c14d0296062c39f489983aa096a445c0892549221618c82d491033c547748cbc89c3015427048538a3e252a3efc4a10a0d1f2e13982aa8f5f120426547ab8cf21712395c0151101072e11d81ca8c4b0e341f045e5869a0cba011c5e5004517a685f89f68bcb139c07c457b86ae2432011cb910045156e240847f164d008e15d802289f3159c63744f78a6224fa011c02309c603e2265cc2f0ffd11de28d869486930c5c1bd41c5a0be482a0dac1911175046e9058b428047071481b9179004619ac339839d0236253c4458953095e250a08dcc5702360424339866b01f245e460481b514ae29dc53c8a730ace182c3e585e507420fcc1a48359065e0844643869f11321f7a0dacc570236042407c8c09036a19643ff87a509ee148c34f439d8902121c5c741b58ce619ac8bc833706b2)) (q (ReplayFast.packedGroup 6 0x150c23d481f81ce3444029814f0f821cc62278d268c2b0d7c875439b868634240b38d0d02da342c03581751a46039c688814f0162027410483610736061c2a1847b01ce34441368053029e187c40f8d271a861cc21cdc3431a1205b4685806b02ea348c0738d1104da014c0a787010e0e1f0438a844b0b4e185468e434381ce344416d826d1a4a02c404e80af1ada0e6c6868c111c3234541a18d0e9adb039c68882db04da34940a780af0de21d4c6b682091a2a43ac1a3c35f068d35b60738d11029e33da6b3cd131a2a18be121862e837f06fc1184615888e13569008d1e8737059c0b286151a11039e0738d6d1aed0bce6b18d1881f716f40fe40e79a12349c606814f1be237b407d8001000600e45938d0f04ca09ac1cd8d1501ce344a07dc0fb1bda053c179805f00124a1a179c04f01f6053c6f6908320a2342c138816f1a3107e62268d2681f7053c0578c0d1a4a03ec93d81fd251208046878d1305ae082c6c88d2700da09ac68a8d091a2e37e417490eb09aa34846868dab02ca48c459340fb9a4a3034027814f013a02bc2d385bd0b76349c68e844d1ace34240b9816d1a32342c138806b238a435436e8d1b21361ecc30d861f01f607ec63f819f1a260864119828d0556345207dc0a9014607e46c882f301f6363c6874d679a4a349c2de8d1d089a37ec6b38d2302ee05ac6fa4dfb981a027405781fb18fe06bc687820b1a2a45fc6fccc0d1a2e082c68a837506de37d626a8d0c9acf347425b8d270b4e053c16b80f10de61dd41e9800d00222c9c138826b1ace34626f8c44d089e112468e8d2319a6347a6f6c2d71aef02bc6bb81fa89ab34946068d19029e02c404e80af009e135416b855d18fe08046878d130b7a082c68e8d271a2a11346ca86c1195a0fac6908631055630ee7e4847a89ab349468c80b1015e345c69382711bda34742de81fd251230ec68984b309aa01b4691844f0e1937b60a78271089a37b425b8d2302e2342c9188def80d62c9a6f6c56f0e1a01b4496c00d1a260f4c2d39288873734946068d19015e06bc2ae8e8724f6347433d8d2704e211341cd8d0b104705c435046d9992a343a353cc7f00da344a2bec24305550e6e067806b029e02bc36c435585ae07ea073c7a706aa499a013c5bd1a4900860db8d1300da06bc6878d091bda09f425b8d2302ee067c2d38d27089a00840138d1f01ce348492880c11a1a34541058822804f02840db81b90afa24b425a839a8043343c68484b71a46067c0138021016a115422c8d211a3e3034073c38500aa00e487c86b10eda039c3534ded836e37ae6898de784d6349a6f2c17301f9359e6b38d129bc709c46934ddf98fe344a6eec0ed02a604146864ddb88b2348a6ebc275250608046c88d0e9bab02f488d4dd3887a0e0c1fd4da18b4e368469082791a2609d468a8d2700a2097493e8d950f66425430e85e31a4a347c2de8d1d07a60e046ab4da184f2344c03682751a2a349c028825d088618846d043059a4e188422185a704ba02cc25983051a1201440af8dd11a2209e46898de924f937460af805105b6373c84b90a30e26003c0fa4dcf8012002c8ad4dcd84fa356c688430587b20c126e5c06d035237266ae8f609b7b349c226844f089234746918d1f1b7a15e425a4dbd8a72404a6ddd0071a4936e612982350416271a6dbc3610f821c0436e875305ae0bac7c1912f1a120c6c6858b27030203146cc4daf82a605546d6cd0905ea34626d5c43d087e110468f8d1d1a4613541f24c9d84be08d464e90f3218536a625984b71af1369e2208fe89b4b345c83d8d0e9b47003c0f84d9f8c3e0aa26cec3eb0aa634826cdc31b1b3304cc0944d9782aa098c3e04d9580da09a484b4d938886349a6c8c2071a2e0bac6884d8f872248926c6c059192a017c6878033035e00ec01883911a35362e68b8d8985d634226c1c6211a4d360668a820b04ca18849448295046a344a6bfd251181a35c4105803900c535f60db81af0c1209626bdc36f1a2d35e607e8d089aef06bc0dc82d29ae70dd468b4d7187d630326b7cd5b1a2206bc3d9844d00aa1df42d3928924f6344c13e927d1a32057c68481ff1adb0bac68b477d87d61df2392c5e324421c943aa8d3e9ad71574687421b84d6086c92586169ad309cc153865304860b4a6b3cc7f1ac70ba468b4615a0f2342a156c327014209ec12183c5055a178430f86151a4d35860368e789abf0b5c6a5cd1319db484c68545018096053c0ab815502a605446918d191a12342c22a8553099a015c03980d10a82486c34b850105e23fec6a5448d83e6123483b800119d935761048c0c9ab730346acc26f04120fac2bf4d57881e346a6aac26100a6416c36e9053033e06a43d982331a26185c90890250bc20c9c49544ab8002002c255477d887e35543be8789222535561328621087e186a6a9cd4f1a1135461058d0e9a9f040c68b4d4b872200c26a4c5ad070211341e94081810205326a3c0b50d32115431b4d39856a4a02659ccb31a7134be26784c50ca9135626984d5209534ae6958239046a34ba695cd2b046e38ba6a2cedb18d932c60368cb08a6b14d434c4d43889e1f023c5cc6d0bc61e2c3bf83fa9a834a2494182589a7f09ac91d4125824a121269dc76f0ade34de00883cc9a6b3bf4797820719b132be199816f065d30a66bf8caf1851) (q (ReplayFast.packedGroup 6 0x1b7c3ba86dd0f66435437b81ed0b5a0314016805d06de0d7418d861b0c3a046430f85e109de303415788110142348420690f91a3d08c607382311a3907b60738d1d089a353c684815900d60bcc06282d7164d03ce07982ad0056381c0f642c788aa154c2a042ad81ce0a5e0fc8d1c81e700ac079827d1ac607ea079c5a71a3234942db80f301ce34746938231889a07b66a78d0900d6056406282f3164d03ce0738d1d1a4e11346a78d0902b201ac02882f3018a00b401582d703f631fc86a86dd0166344c37b87b3063a046427784b5081a24fc68f40e79a9e342401680e702c205646918d0b08b636ea073cd4f1a1203cc38a8d111a2e0b6c68c8c0d01ce07b42d382d700a20bcc016801b003e009402e8dbd046234541b7835d0ce60b1c14b82071a4a343c2da86551a4e035c685806b0dba1ecc30e85e107890a5e0168025003e006c6a78d0901e60b6c68c82f303da169c0738c0d1b7a0b5c02e8d17046234541b7835d058e01446b08d132426342c06c806b093a416c36e81a10f66343c15683dc84630bcc07381ed0b4e30341048d611a26353c68480f305b634646de82d71a4e34941188d55052e01ac1af8cec846307b42dc85b51a4e00b400d801f004a00ac3108d211fc612743fa8ca1046217f434a841123950a5e6aa8297001638043994dbd84ee09ec68a8d130412358238ac02703d9039e60680e703da03cc6a78d091a4a16f46888d2705b608242218d191a2a37f469040e7812610ec0f685a71a9e342417980c5005a0f7425980ef20121c5407341ed805a0f7c6a78d0905e6031421d845b08ae348c68f816100de1dbc01684b307c103ce079845b1a46353c684843b02c2031417984571a3e01bc59340f3981a36f468a802d07ba127425983df1a9e342406284c91a46058407990090b4e353c68482f3195634442df80d51a4e342c22781ec9b7b3844690802d07be0f7400f805d1c1a03048858dbc9c2300b41ee8e111c2713246914e11805a0f7c2d383dd093a12cc6a78d0905e603140b08441214601ac6e78d0b1a2203542df4e0f989e3492706cd4f1a1203140168e0d04ea09dc1398d111a32344c1ee83df0966169c49986ef8dde0fd2706cd4f1a120bcc062802d003e009402e80b5017a34340a98b2700d6342c6ddc0d501ae36ea704d0a31c0f0b5c0ff4e05800a4142701cd710afe30326ffc4591a3d37f668b91c11a49170620685130a0d16fe2df85c10ca937ee2db8d2485e737e412e802b03f637e4693827105e537e66f68d109beb12cc6f7d1d31a3937b61378d269a5f1a6432485ec837737b40dc81bb1a5d37b601783e09baf055c6d34dab8bc6344a6c8c443089a11246908d1d1a3e01dc40446d9a4f61b626b6c153018a000c9188d99219d359e0af80511ada35dc35e86c10dd203b40048d669aef2ac468d839100c20fac68e8d2500fe16f469783e09adb057c0288001000603b48438d679a4e350e2218271212d014e0298d1300da1af43e08d17199b34640af8c1182063422317c2730c5d0c3e1878d169297252c531c16102ae34240808d0c92970fac226805504d601b404b87c10dbe402435e877514c6252c2d68d11250613c468782d70072018c6eb8d09096e34dc617494b80da09ac22680550dbe1dd43e086bd07d6252a531c0550dbe1dd43e086bd07d6169c4a5cf9b0fe50d2e13a82ab055e10fc22c83111a3e43e43b987b30696344c135893f8bc618721a5c2750466116468f90f90eda426c49f87750d8e0fac1218c7f036e091c6878ccd14c600e41a580631a3236441388d0902be1ac249fd28903fa15be689819f091309ac4a543118b4e0d0c688827509e20abc1558d410c0e175c1888d16868716b4693414f8ade0f32073c0271a210176606814f0686348402e8d1d01ce344405883ed1a363f948e991670b4e12cc2688d231a4e3424398826f1ba207b468c816f1a15053e1a18d21029e10f468f84411a4601746698d1c829f30340738d11029e01ac00080091a1605b40b78d091a3212248d9414f9a4e0d0c690805d1a3a039c6888053029e02c413790970d822ac40308d1b00060e341ee84b30ede20762688d0882d7018400383ce80bb039c688816b1a1205cc68c826d029e05b4685806b068634840b38d0d02ea348c0298c0d07d6369c30f843f212e425440e8463079e081c1c08d0f1a2e349402e8d1a903b0d0c690816b1a12059c686816d1a1601ac0a780e71a22014c0b98d1904da05d46918c0d07d6369c30f85a71a4a1adc2ee461587ce45da0b5c3431a4210fc0738d11029e05ac25b8d2302ee05c468c8d0b246209b416d8dee82d70d0c690816b1a1a10fc1cdcaa5181905ae1a18d21087e039c688816502d605a46858d231a3212dc40e4343981a039c6888053029e34941a18d1902d205cc0b781771a1a342468592311a4601ac1cd8d1d0e62185480488011a2e12cc8e082dd1a2a346c1308209103f00ec82846159a4a0d0c68c81771a4605bc3988d0b00d6039c6888053029e1b0c8748d0f012e039c68880af04ce09846b3439b868634640b78d0b00d605dc69181731a1248c469280e71a22053c057844b096e093c480893f2012345413386c31a2643a43178d0e868734940738d11029e02c404e80af04da0d0c684816d02ea059c6858d231a1a01ac1cd8d150c62185440f8701030e) (ReplayFast.packedGroup 6 0x480468f844900de016c1378c0d009e017414e827322160a9c22d82431a46343c103803914c6414214ecd25045a349c0dd8d110b5a34742d392011a3e1124037826f181a344c0d482991a360e347f283e112862754691823309121c8c4a0881c8533178c224803b07da0e0c65a878b0b0a4592116c1bb1a22169c14c861f053a0a84693826f0b5a347402e8d9106be303402784f12402116c68f8d2300de35ec68c8163012e1b7c3a88755068a186469f831b0bc208b468942998b4e349414c82ab04ee40bc2ee42998532349438783111a391c3e69285a70bba0174278845b10f913c602d80b500520f7a0ddc5a71a4a017413a890903763474188862d09e235044ea44f1a5061f74278470d9a2e12dc6c48da8837709d40dd46ef9b1636a2355c3731a190a5611a82948737376c68f4129873604a2338c4d11a3917ae21f83e722710cd66888d5b1a4d0bee0ab8d0c84d305840b18dac8067345c0198d1504ea09a40368daf05ae016402e82eb05d2342469082fb0e1a32c49188073223a202446e42fb84ea0b0602e8d911a4d00ce134821100da36bc16b8059009e004c02e827f0582082c68b8d251a1e36dc0d7843b05f600cc03083351a36012c2f540338876016400980330076346c2f5c38f189e347c2228d1c85f70d8435e82fb0e9a0e6e18d8f82866b0fa43988d1d1a4616f490c42fb8026017435e86c30e9a1c1c89781811b32342a160cdaf05ae3454009805d1ac634641b082fb0582345c17582ed05ce34246c68d6d250d0bee68c8d1300e6342c19a831d10bd0b066d782d700260c6c1608f830e9e1d4c360908f1b1a0bec684435589e2030469083479a2e0ba616b82eb05d20bb41738d091ace3462179c5730b45096e06086950c120aaa0fec2d70c620bd440883471a3107b62de81bb837607f2079c5fd04b503ae39f8d0a81cf055c938402585ce345a009c0e71a3a07e469381ed1a4617ac07580f31a16039c68e8d4f1a12007c0098d15223a3484012839b1a19009635585eb03da348c00f80f31a16004c68a911d1a4203ac6a78d0906aa344417980e71a3a16b46e88d19004a49ac1b980bd1ae2303422c89d5055e19c41038d1f0c3e1dcc68787b3048636ac30b46ab8bd607b4691801f01e6342c0098d15223a34840738d1d06aa34441798e028027039c68e83551a2216b40f68d230bd603ac6a78d0905e6007c0128d5d0026054c686870f181a356469045eb81d60d5468880e71a3a353c68482f31a4e16b46e88d1904ee09ec68a8d131aba373470d8d210e321dd493b8d4903bf355c68f40eb81ce34746a78d0909660d5468881ed1a4603cc68580c5003e00940ef815302be03ac6868d190aaa30341568d271a3e16b41c285eb0e1e34843f987712012377468b45eb8aaa027c0598ff506a2048435541df86aa34440738d1d0e2a34640ef827704f634546898d2700da06a42d68dc883bf077c2f58d2683bf353c68483551a221bbc68b82d70e2a34640738d1d01e6342c02882f300ba1b7c86a875521360d0c39981df1aba34541b78d2724260d74689831b2186186c1198d9e8e670d5468880f31a16353c684805105e600ac6b0905b1a26068419592112426343c933823306be415468a47159a9e34241aa8d1105b61bbe6938d4f1a120bcc0628b270bd7039c68e83551a2216b40f68d2301e6342c016806d00de019c6898d1f08b2140c20685eb104d0d560f68d231a9e342402882f300ba0d54059827904fa344c68c8d2700da057c36f87870e2a1ccc68686ef096615542a046ef8dde353c684835504fa34640af8da08e670d5437781ed1a4609e46898d2700da0bcc13a8d151a9e3424028827d1a32057c36f87870e2a1f0438080b300ba0d843998da08ddf07b4691835504f2344c693806d05e609d468a8d4f1a12014413e8d1902be1b7c3c387150f821c0405980c5005601743778d0d06c23824399c15f096615042a181868e2b03cc68580e71a3a13bc28183ff1a3d1bbe1aa82791a2601b41798d4f1a12014413e8d1902be1b7c3c38d27016607b469180f31a16039c68e86ef096615541568ff51a3e13bc1ff46ef86aa353c684827d1a32057c13c8d1300da0bcc062802b1c110d560798d0b01ae00b400d801f004a00ac0fd81fd1bf6247a156c45919e507b601581ed1a220ab413e835503da3444156827d1a9e34240b080e71a3a12dc0798d0b01ae035417980c5005630bc3798775214601b4037800d1a26347c1e9832b0b4e1b4410185eb05ee19521e2c5a703f90ab668c80e71a3a03146a78d09055a30bc3798775210e07b46888161096e014417990a31b2a24b2156c1ed1a220b5c6a78d0902c2039c68e84b7005607fc6d081fa83db0ab468a80e71a3a349c2d683c51a9e34240b084b701e6342c179805d03da01b46e78d131ba20b5c68c8d1706de0cac1ae43c581ce34746a78d09018a09cc13b8d131a320b6c3778c2e855b349c6a78d0902c2039c68e84b705e608c62d68d5d002507b66a78d0905e605840738d1d096e03143b74013a3ba004c1e940f39a4e03cc6888d4f1a1205640738d1d05e616b422681ed0462303416d8dbd1a3107b60738d1d089a03cc6888d4f1a120564035805105e61b7482e81ed1a2a357400b8e05181907b66a78d0901e634441188d1705b634640738d1d089a0564179806b00a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b413f8c0d07e6178c1c285f5034227cc1f48d1b034e343c12981bb846a27320d3c01302d6345a0d0c5a7089a303402780130416343c68b816b1a360fa41e790950206425c0af8d0882d70b2c6c7407f80b2005c606804f00ba01fc690908d1a3e01bc0d08d1d02d611141c2820b1a4a343c68b8d2724f641ec2ae82eb05ce0bb413285a70b6e3464684865502be425c84a83cf07a616ac1f484b31a46346c6ce868d1065068603f8d2100b2017422980b5005234942de91a682d701fc690805900ba0fcc0b58d2308aa30e405a8d131a4e178c0d08455181a11ec6ce88628343349431585f110e505ae00b8d2714c609941c2844500de3034027801300ba425c84a816b0b561bbc1e9416b84ca303402791d90d7a169c36c407f9a4a005c0f68d1d00fe169c693877d181901fe0f68d1d002e09fc606927b1a1e00e410583110d8a1cdc6c08d2680a7097c14a40179a2a349400b80531a2209d40f6405380a634846c98d271a2a06ec03f8d1304ce303402781a100da425c38983f502d6345c00b805b00ba069c68f8077016a09dc68c82db1821069e68a81bb00fe344c1338c0d009e068403686df0eaa24fa0d0c16b00fe344c0d48d171a2a005c02d81bb00ba024c666827706de02d415782a700ee349c30f82331a3e178c10d416b80fe344c0d48267181a345c68a80170376013c059843b08b6115c6918d1f1a4e05ac08181611a1105ae2f1806d0dbe1b743aa87230c2e122430f8233055501fe606807f1a2e081c68780531a42345400b805b1a4a013c02e910b048e00941c4845b08ae187c1ba836f1a36348c68f8d271a1a34641f6806f04de05546d3407f9a2a005c02d81bb00ba345c0b5910b00fe10ec22d84571a1e348c68f8d2700de3c3c137905d034d05ae68b80531a42345400b805b0376349402e8d1300da099c70d871320ba06840b580b50876116c69181a782062504684416b9a2601dc438816b1a3d0686689806d181a013c13b8d271a3233346a1416b8b6a17d469385e310e501fe0298d211a2a005c02d8d25181a017488582470712115c30f8d1b1a3e00ec1f68d4480a734546928631002e114c693805d00b6442c689826b034e06ec34a84130846347c68d84490bc60e0c1fd87850f66187200bc1bb1a4a347400b80530c62349c0d3807f04b6113460682731a261a5420984231a3e346c2f183e907f644341e7407f870a0e040ef4053802e34740dd8c0d00ba34841f5843f00a6347c87c90950f1a01fc689807522164424688816b049a187c235416b80ae3424606816b0d6209b41a2416b82a6057c116407f9a3a06ec69081a100fe34440b58d5280ff06841088d1d0376303469080531a3e43e43b6877f002e349402e805900fe09d444d91090bea483c693807304d6178c1ff8d0b0d62044446141a18422014c68f8d1d181a34841f580171a4a01740d08d1100fe44242fa88f11a4d06860dd8c0d21f21db484d81a904ce1ac468b8d27199a122413b90da80a73474690843f181a0fac00b81bb009e004c02e8077221234440d08053049a344c1578d1704ee349c68c8ccd1b2a425438983d10b5e12cc16b82db1af1093602e8de12215014e00b805d00ee44246888d1d00a6349a0b5c43f181a013c68b836f1a32333416d8d950e260fd2029c43f181a0fac0dd804f04de380c1038d0f1a2e0dd41b78d0d1a3205541238d1300a6365484a816a848f09cc2be41a19a3a3494690862d0d2a303421f81bb082e471468d402584e64aea00bcd1d0376349460680b30876005c3498247049a43ac1578d271a42187c0d08d1100fe350417485bb04d2347c22c8d231296344c6b480250ca909a660683eb21f242543c6846a834308cc21d8c0d04de380c1038d0f0486344c4a581a90341093612381bb049a34441348d21061e349a1a2cd7b1a310c3e606826f1c06081c6878d1704860dbc6898ccd12961ac41cd4269981a35cc686843b016602b4053804f0026017487884511bda349c6918d1f02ae01bc84b909524ee0c3c6d4424d848e0a840dd843b1a4e09341348d2085d331fc3d3825884d330348e284211a3509366928c0d0696348c4a58d13068e31fa123c1bb016634941558d27181a18c469083eb0c3e275421d804f048e34440fe8d0f1a2e0dd41b78d0d1a320ba40aa8c7f1a2632b43608d94848f30341f5843b04de345c1ba836f1a1a34640aa86b11a3e116469188211bd21e3a0fec54d0f4d005e0598d25002e0e8c0598d25181a1a5431682d9048e09346898d0f040e344468b8feb06de343468c80331afa42b20d0c21b1a46178c6ff40178876347460681bb034234841f586a52596349c00b8d1103fa347c22c8d231296325c68941fd887634740dd8c0d034234841f592cb0d4a349c00b8d111a4a0fcc22e8527069506860dd843b016602b40538d2500ba18c487884511a4e0aac6918d1f046607f468881a11a1e18bc68985e30fd107f61c2834507a61db43b8909b20121d4427882d704d207f40788d0889e342b463f856e83fb09a40fe82f504e234621a2c01300ba1c320d0c2331e1e0684388909b09121a541238d1286230fac031429d87da35141c180630c161af43b083fa845b1aac68c41bb837634442d38d25045a349c2d68d1d24020a7469086311fce114c15481a723790a761168d27037634442d68d1d0b4e) (ReplayFast.packedGroup 6 0x2e6a78d091a32057c606804f00164142075cc0d007603b2005c0091a32353c6848017013e01b4000800b1a2603ac68781b101f603b435e907702521574688412985b607ba07dc017013e303410481fb1a2103b602f8c0c81d700246a78d091a32303410580eb1a220b6c42e40eb8d4e00266a78d091a32057c00b809b181a004c16b80eb1a2206ec036806f0012344c68f81b701f6346c6348d0f0252348406080ed1a2904a6009806d1a2606dc0378d1f002e026c6348d0f00d6342c00482d71a9e3424050845f02d6345406181290d7a1ba449984b323a634746178d2303bf15541564129802e02840ef40ed81da41a464a40fb8376002400082d71a9e34240af8017181a03ec68a80c11a420fb4943806081f706ec0358d0b00da344c00482d71a9e34240af8017181a004c02e80fb24a234341b080ed217a1bc40998753025103ee0f9876b1a4a06dc00b809f251203ec0fa41f3981a0fb43c481eda226349a0ddc2d71a9e34240af8017013e303402787c1212e1af43809095210e07cc0b581ed1a2a346c0dd820b1a4a343c743927b03eb34742d385ea83e7353c684815f002e3034027801300ba348492880c11a1a345483c83611642342c6cd818083db353c684815f181a013c00b87c10d7a028404d80990026117c0b58d150186345c17382ed0342343c0efcd7f1c1e34720d0c1af1b1d05ae1a38c0c81d70b5c6a78d091a32057c00b80a1181a013c67b8e190412343c6928d1501823484007c0670f82425c59386bd0e26000c0078ab100c207d468d83eb0b4e3f9468e4067802e03046908d4f1a12303403680091a2603b41c490091a361b0c55840338b36176200bc0671a3a068400b845b14c6348a00bc0671a3a303400b80331a2208240d0816b1a12057c68c805d00b603ac91c8d1303be07b435e90771c36169c1f29143086105ae0ef80eb1a4205ac0338d1d002e00cc6888261181a0824009805d01fa0b5c0f686bd20ee07bc0f980050b4e0f948a18d1f1a360a7469341ed83be03ac69080671a3a303400b80331a2208240dd91d31a35077e0d080671a3a077c68481611c25077e0338670834303ac690816b00ce347400b80331a22098460682090342346c01d83ed18ae12ac03785a709a906860338d1d071a077c689807501d634840338d1d00b6005c02e81a107be48e405a83dd060a34620d0c0671a3a115c68f806f03da0f842d381a083db005c0198d1104c23034027816b00ce347422b8d1f00de1b7c3aa820901d63484693862120a608cc05981df1a2618642f084c5099e336a0efc0eb1a4205ac0338d1d002e00cc6888261181a08240278d6124fa169c3d992011a3e349c2f186210c3106ee01d83ed00c503ae0338d1d181a005c0198d11041203ac2d38fe71a3600ec0dd87810d82017a0ddc0671a3a114c07585a707be0dfc0dd8d1f1a4e017402d81ed03be48e468985e302d60fea0fbc1531a1903ae0dd8d1f1a4e019c68e845300ba016c0f681df2472344c2f180331a2206a40b5801704c2303410480131c361c4484d877f043e0c6c1fe84ef022203aa0f6c1bb1a3e01bc0d080170066344413081bb1a3e01bc606804f02d6019c68e82090b4e3f9c40f8d1a834305ac00b80331a2209846068209009e06820efcd1902be058c6848d23121a45ba0ddc0671a3a48042d3803300ce347400b81bb1a320e54229816b1a2209847fc900d0966374468484d70d4106ee0338d1d072a114c0b5805b002e00cc688805d2472344c7f192010b4e372c2688cd31a120584691416b9be2349a033c1bb00260174033816b05ae077c68480fd099a040417d8d2283bf019c0a981de82d700cc688816b1a420d0c6068017041209840f987190eaa019c693846307d2346c70c8d0f0a0234340808d0902c2348c91b8ff080cf00cc6888343002e098460682090026017403381ed096603f416b848c83db07b40ddc4450376347a0f6c0170066344413082311a4d06ee0b58d21181a06ec1f48d568377005c0198d1104c23034104857f1a4d019e69380670b4e303400b80331a2234240b58d2104c2082402e857f089a08c400a8d61096e344c691845524722432033c017006634441308c0d0412013c69385ad089a019c0d0ce0520b505ae00b8033066901fe6ac8d268067005c606807f04ba09e413e8d271a2634640198d21088618840d08d1d07d605ac6878d6f0376169c30d41bb802e00cc692827f1a2e1a342ed85dd0bfe18da0d0c0331a4201fc13c8d131a4e02cc6068d25189e16f468d92010532347a0b5c06d009e00e410582350346018c35e86c521521cdc91090c300a60a4c19e860d0f8100ce692807f04f2344c6938017006634742de910f234e48041cc8d1f0bea178c0b584bb0cfa130468b416b9a2609fc6068d0f04a6082c0dd4033806605ac2078d1e82d701fc13c8d131a4e178c01981a1089a09f468c80b3014a005c13f816b03da343c38e872506c2187c8928d0c83db166c25d8c310bb505ae02c8c0d0026082c6878d17035e12ec176816a8067303468d83e9034201fc13c8d13002e09fc01984bb1b72343a019cc0d00fe09e4689827d1a3200cc0efcd0d034f041468b41a180fe349c22682791a2601b413e8d1904ba029402c8017181a169c2dd85b703ee069c68f840f1a3600ec1c083e9034246ea0d3cd271a26)) (q (ReplayFast.packedGroup 6 0x12c2187cff905ba10d2075c50301d50ade0ac8ca884e708a40c48273016627dc1ef427d856e3e1a100c27d04010c2646281f512190c1632c810c86030a24308862285ff14747f942fb8c0646aa17bcfdd01f10bce32c8291125d0bbe2b2856d0ec90bb63338c0e85d73ff429742e98e5a0902173c6211d810b5e76c868d1d7d0b062978905217d0ab632d88be853b043c2654299856a454a14bc8290b0d0a560f28f4084f3124c490914e84eb14c443e4273845e08a42bc80b307bd09be32c865b169909b6036871e83f307e46958d2c840709f41014269861a4682133c605230509860878c8481e70d3c079425b8cb61f6c6168e7c84a740f416f424d866e3212123c5f905e508d60e082d484630ad43fb422d8522271a10fc5390932251210dc0670c9e31f210cc43f1549082e0a98182840f15943328646840b19cc29a41fb80b6244a0fcc0791a5638b411d8e3c83ef46a41ee41f584fa46120f9c6730d3905ce0b9827d06b907c6223924c83df011c0a541a983521c8410c419d82d2067404f835c83db085c5fd41bb981e1f542d841b98c76075404641b783aa1a4c16291fd05a506be19c8fbf0d760da20c4c02f031208ba0d3c5d1144d068e0d181a718ee081c74f41a78416081463941a39d2e31c41048e92834300ac00d81da832b05dc48641718c023f1a0b5c1d923c904fe3408291218104a615c830b060103ee31f88be81e70ae43ee830906f24a1417f40f183a64792076c07708b249a2075c1711239030e1508378812b03047f7408d8c0e168a040c64d0c96245c16983a1150501fe49091e480cf101c8ca405f83a60b4a02ec0311f860ec448b40538bf6182407c4027885e10dc05d808a8043196c3d740178c12222a009c60b0ad2179a007cfdb2139002e13a87a70a9a0a9a004c4310c12404c2898438800f01241c740058bf6472a001c00505ae001c68880031bce377a002c003000a34541328d26800b000c6f5800b1a32001c68880051a9e342460681a7002e004c02e81b70012342c84180391a1e41ec1218c488017378c0014009865649bc908873f0a2a0202003cded000500160018df9000600146f18d18800b000c04a800a8007005c00280070006364c9284007801e34546068209000e3442001c0050042347c68681f91a3a353c6848c0d0012344400186bd0dd241dc7fc92010966169c6d188008043112469340039a1a00246888d4f1a12303400780170186345400281f91a3a017c07580031a363f9c16e85a7096632ac80488008013002400b809f1ad630340078d150012005c04f805d192a1af436290a90e6e0084689848300ce3462010c009000a07e468e80271f79001e0078d15000a30340038d50801f001400b809f0581002600282d7001234446c98d4f1a12005c6068d2124a2030468687f91a29002616b81f91a3a024c6a78d09002e30340038d0f1b2634840608d15192a1af437480f10966443c6924007802e027c6928e87052d001600480051a22001c005cd631a9e342400b809f181a07ec100904f1a1e082c68a8d25018202f42de8d211a1a34740108aa4800f353c684800f03ee003c04686c50e6e1af43b58d4f1a1205646858009000a3444003800b1a2a005c928807f05de0bdc0768d1d01f6343c0298d13036e0cac90880f30da1014e6c1805281f7005c928809f0136026400981af0342346c1e285ea81db005c6a78d0902c2348c0ac8d0b243206542df407f802e003c04686bd2152353c68481591a1600240028d11000e002c68a809f181a004c02e807f1a26019c6d2407fa4de064c909406783463272007c009000a34440038d4f1a1230340279051000600e45938d0f05ae03b2003c01300ba01b4037806b1a26347c68581b706564844368873f0bfa13f434a40058012353c6848c0d009e2fcc007835f000a1af436180670e0e34340a981810f8201ac09f4005800e303402f808d00020012033c3711a2d003e0078d15000e00246a78d09002e3034033800502a63434928808d0d8e1e4407d807f1a3903ee00b8d4f1a12054c686925103da005c6a78d0902a6343492881611a4630341f691671a35023600b8d4f1a12054c686925102c2348c6068ab100ca346c6b891671a3900160078d15000e353c68480170142303402787c1212e414448086bd0e260014259806503e20f242d383e31a39019e6a78d09181a01b4035808d1a26342c1e5906a801f001c0048d4f1a12005c60680bd1a1a054c8358d1705ae0dbc005806d00d6352a005cd4f1a12005c05e8d0d02a6030469080a1181a013c3e090510d7a000c01d80650ede346c1f58df4800f00246a78d09002e0284606804f0412081c68a8d251a1e345c06080bd06de34846868153001e1f0484b86bd212a2ac40058d1b000e000c593876f03ca12cc3f98dee801f353c6848017017a34340a9806d00d6357c033400b802e02846068ab100c2346c1f5859b0096347486684df23a500266a78d09002e0284606804f1a32057c0058d15018234840048d1105b63864692800f1a1d00260058d150012346460687a71a1e00e400b83551a9e34240608d2102be013c8568c7f1a4a06e468985bb1b2a1b046bb400b80123034005820b041203ec68781af1a21002e6068d4f1a1234640af800b19ee3442005c009181a002c01c8d0f01db06bc00b809f03f5) (ReplayFast.packedGroup 6 0x26c02d8059009a239c43085df055e0a4464c8f711e3e332455081c1087e07948e28fce809b005447a8835002a2254430868505222014405880f0e521c6c35a875f009a479452c88b4809b20d41488015105a01340e081d5041e1cac1208c2b1f823074644833f0d82350a2bec105241915be41f89168adb15b400a889501d220e441a80572082005481a883b116903a633584eb252203a22b6c67720cd15ae2bc882685df15ac177455d8cb2204a2a8d1bf0ab2486a196c655065a329229ac66916c1131e534869a814b14040529037057e194c26391e3062a1474258804b0062282c8d74527871634045ff8fae8a07193434d4501814a40dc15f8653098e478c0e98341006105a60b48106814b40dc32684e90ca2194c18a9043206a00a405281490586254433782e1240a171a27ec04b235d13865bc9281148d06fe13d81be87170e2c6758cf4898f0af481b44a19ff2163a24fc67508e246e431986350d320d6c878440994d246e21cac339181e4a34824431d81da17b211ec0730e2d053e397823c801b34ec006814e86070a2c1488a7885cf196432d8b9c852701b4034806f1ae909467e184b08497121c58f421d8942127c018420985ce3aba0f8cad3168e0ce458441a99446274414789e882eb110c310846e82cb4ab44d784e9132e13944d0898d25921ee4335854708be119c4de86010ba626d44ad83a90f461e643e4869b110618dc19b89630542256c4bf8759135e30744b1887d0a461ee4304816504fe0a444de863708be151a0b2c97f0eb20d920a2cb19132205fc5b94143868e28e4047411d824e046625080d881df01ac84840df82de0ca469940b1813a02c423d4017939627241d489c680170b546fb811d206a002c8df8e850192005c0a18d85007a04e406f86e50d9a01f200bc11d206a002c6fb8017237e3a1466a88150729002e08e90351bee393402880c7020e05e40058071028a3d7c82182d5059e011c0a1865103660afc119824904a2056c7a78e8500da097c0ac8cd502ca06a418e8f2b00b212ec2d38f990bde046437590d501de113422484b31f0e3fe47c74119a1361bdc10e81190bc613bc7c7901318d23e1c7be844d2389059612f8c0b1eee413c795909f04121b1439b90a705250516005811d213a0b52005c2d51bee361401e81071c9a031c08e9035001608cc16782bf18ba3a1409c90e4801737dc6c2803d020e3934063811d206a05147af80bd00163cac0b48f7723661bac83080df02723a140b2817282d305a41b9827706ba0ae433b8302828b37dc6c2803d1c9a40d40a281b10b1649948128f2b015e3ddc16d81751d0a04e4063914d20f105d608e8173a36e0b3a0a2cd851bee041c08e90351e9e051409c8e8518ba03541674145846e37dc01e8e4d018e43920a1c11d008e05cc045414182ea051208ec2cf057e0b540d981411d7e410c09990351bee335401b824b1eee05540f885011c9a13f407281310a2a0534023817311a201c40a181310d523e5490d84d11f0e112c2598cd5023a131c63484091efa02d41f4825d09c114060aa80c701be419437083610dd23d7c8d987a71e5507c66fb8cd5006e015c00a81f08497050416782bf206a092c0a2814d0a2a254a125d04305aa413c7958df719aa00dc16782bf0266092c7af909f0d7e418406f80c701923934742921b0d5244da1d1c18f06f9092e023824b235e18140074173a06a37dc04f809d017202dc7af8ebf19aa00dc0b9813320860b3c329864d12a23cac43f913f1eed05ce05b8ebf1bee335401b80b91ebe40d41d18e4d237e3a14064813502a2037c83286e706be0d843618f77213e05cc79543a3816e3afc6fb8cd5006e02e47af809d013e054c6fb80c7206a410c16791b71d0a04d4832835f06c20d747bb41f1826607c20adcd33074602a4289838911a105060808df719aa00dc16a9043026640d472680c70282063c06f8e850dc21b9c37486f50d86056c79590b5213e3ddc9318f5e82b7413c63f8f7702b63d3a0a0cdf7006e04cc06380df0dca1b340a0807d1b0913f6080913283e333546fb8e4d018e1b8a0bacf1b0261005e66a8015059e0b540e99043206a0394468837f057e07346fb803702ea3e1c1f48f7d071e3e3c00b91bf1d0a07c41cac1011d7d07c66fb80c9026a1aa406f8f950dc21d840f84175806e0054468837f057e134490e839501fa04047428f8f02ea3afc0648f95026a07c406f86e70f0513c6036825f212d135e060847a89ab0224304884887df406c3bb83ee899707dc2e544b98bba12e2129c25306cd13060bf84ab821e10ea246c10f07c9122619c91931985120e19c84639e42330a22ec3e51cde330a22cc6591179114624088be88770ce43a083e4849b19d4126869c886b308c3db8a668847257c14889c48827043c24083ff8e9232121fec04b21a50fd61498735030d0f9619c8c84879705fc73e43c597ba1ab44e241bf8c9a194c0df43b181a637921d1c0d5025d0b0e26f83dd08b623141f040f581ea0b0a17bd19105ed0e6e0a88c3e8733173449343898806340a1bac06d1995008e2c2802286e3111441b436f887e185217ac609206505ce17a817286ab09145fb434b849240fa1a0c51d06810bf62bc82fc80c700d40314347826a30d21a2c5110aa10d0e33a8896826305b409843358cda1e7a18dc38d072e))) (q (q (ReplayFast.packedGroup 6 0x59613781e1029e0f5c2d6866b062e03cc34d833706a61384272856d02ca290c5478b57056a11fc334857f1faa3ae45b48563061a2d9a0b2c66b09d6139434d833709020a7415a82d90bf616c44c289890a4a19a47ec8eb90fc20fcc8e58164853b0a744b4457f842e0c7c3a287c70afe35322dac7e70e8a321216cc2b505b225842e3898e89c319ac34d80f31526138427583fe89c30ad419b8521223e13822d6cae315be12042da897309ca13ac56e85ad15c116d6335869b06a615b6290818f206e48bc0a343d783c2053c2da866b062e4b242b688e307ad15b63048fc704de12042b684e50a9a0a7616c829d152216fe2928a8c8adb0c5c9648fdd0cd621141ebc4e50bb200542a6869b09fe0b3c16a86530ca20ec40e9892302d20df40cc8a6907ae335a1ffc66b16ca262c5b784810a9a1a6c0878a93066e0ffc292856c8b6b18247e38ae115be12045718fdd12e6139456e85ad8a4a008459881350559053e0f0814f16a62c2c56d8b4b04de093451f8c41161509367ee89830ffe043c85083e518622a2a0a7c1e104de053c126430d8bf6472c7fc8a6085b3043c3ff829d214217920a7c5ad05b22d945b58b0f1486053c547833924ad053e14782b9061a053c4c38aa30f7221f42918a6709d62d8a0a7cfdb059a17ec0e08b69029e353216cc5bf05b22c645268c3115320ce46988b850bf63f6c4c885b1a55a104a16cc5b109021ffc85085e70b6212042da87ff21420ad44b0897b05b2171c7df83f3131e08442fd85f08b6b16c415a84811fb617ec2da8a350b8e2c5a2dac33924ae292c63281c1110916c624085b1255a0a722d8cc310fc21d643fe872d090229fc2da889312d21fc414782d91fb611242fd902f10fa2a5c19b8523042e22f43078a810b6200822dfcb7b0b7b2c4c6208a468b5b08cc3048fc70b7e2dac58785bd16c605fc2d645e3867221b22d6c5ad13dd16fe3048fc71fba16fc58c899116e6043c27284350a4a2d7a2dfc4811fba1ffc2df90a10bc6179e087829d0bcb30b464245e392f6255c2e6c339153d16fe3048fc7046630c453f85b51522274c0bf85ad8522096a14ccb1313162dbc08784e5086a14945ac424d95d22b543f08759049a3104518424d8c123f747e3897315c205fc8e689da83c307841268b550a9a496454542598532260a126c1e104b216b42dd8b6d090209bc2a68a9b056a093452785cd16ea205c34885c70f5a1d2c5c385fb1fb6264c087829d182e321429185bf16c11736137854d1536093452784810a321a542fd8b870ace085c29a8337003d14d615a831f0e8a1f9c83e85348b8f159c94088a51fa909363048fdd1f8e264c5ba810f00421a4429185250e9609345b045bf8cea370a2deca431fba261a2daca251fba25a22d6cb9115d509660f08b7d0a9a496454941e183c209bc12c44f5838e27aa12cd2a116a9078627a81e116ca2db45b49259151e16d463241e184de13d42d685af0b762e1c63281c116361a443a5825903c22a6a12cc2b506723efc1f292810422043c52789930c12022412c45bb84de4a822dbc6b519be188a2d8c23f075634a22d7d2a316f916b613785ac89eb09bc27a92a116d913d6240826f09ea16b42fd85af0cee1ff434887c90e9616dc9518b830af2472c2f783f304223f6429186a1066e0c7c322888d0b6116de2d685af0ffa1f2490585b5838207822d8c2b305a516be24085fb0b5e1f8434888050e9616c42da8685163516d67df821124b2338c5c145b18d221d2c54a8a9b0ce615e48e585ef07e608447ec85230d420cdc6d98641063d16be24085650b5e0ad489645af97e22a6a2d6d2a115d513d65b28b7d0b5a2ddc2fd91cb07e612044628523189a13d22d6cbf116f916ae26485c88b0314bc0e3828b029f053c3e6457f838e27ba2b6c4e516b1121615a8a9a881700542fb863301564a6c69785ed22f6044e324869a822304440899072867f148c462430ba45e195216cd2ad1fb10b2618b85d92591047616480f702390a5e289840700ce328c284420f802a08742058030832f192446940e9802a1602055c5f70c69015e2fd9032802b03a400a401f862a065a00ac839002a007c0cd80ab0ef1005614b8c5111c2007c00a820f11ca007c18a86630ef205e4423852300ae0b3a14bc2b109be2382107cbb91129009601282d2815b0b4c329891681570c5400f405b8a4a0a7202bc05b00ae3bfa054d20301f1026e1d48565052e1e8a02cc2bb0bc901366c3813b1851009632984b0803f15b4185856d002a007c18c88f8803f005444a88350156026c33f8663009a007c4fc82d9067e007c4fc80ab01360b6400a804d112a198c340880510161f1438d805911ce02a413f801510c2026c0e080251f6e35344748b8b11d902a600a88950cc620d400f89f90d02203c3af88050e8602ac04d82d90afd01660ea859f0ca247aa00fc01510c2013444a8835041e1cac145801f0cc620d402c80570d023c7c723880f05b61f8a00fc01510c220d439586630cfe02b4054801f0d02203c3af8c1d066e0ce445a890d090a176c9538cc70d3e46e427d8540841f005402688950cc620d433f8603041e0cfe3408805101e1f143a1875f067e15fe43591e511690cfe00a88350382075447385db1a9a23b425f8b8b1c1622d2107c6030c69013600a88f5112a198c33f88350156) (ReplayFast.packedGroup 6 0x2a442bd8b70846b23144178a9483bb1bf411286510c92463c19980eb0d3105ee276813f82e202460488b0b002e40ec5a98b4d16aa005c4568a8b23ca177c4f58663038223247e8813f169e159c0ee82fd16a1051615d835b06621ada048c091025340ec00b409184de02449508b1a812304a40bd81450122005c13785bb17122dd44c98cbd0eb21a440bf86750e1639f4291823502fe0aec1c98a4f0c12219c112821118ce2e1a11ac621061a1a82094cb7d0122005c13787fb100e1a145498357025105ee0a282f7002d05162718091812213b2079c17f0a921b543dd40918a3213b400b826f01e605140488b9116c1024623f854305763fcc3fd87e10d221d6439786d517122c6c4c98a4f051e0e4c0bd88bf012224f416941e18a6225120a2c0f3002e008e7f99191004503ce1378b7d10622d6200bc0f30226005a07dd1cb0af2019e7fc85ca802f078407980fb0a26005c5a682351fe609d451f8067028a2d4427a8c6480cf144c7f98a3f23222d4410b866b062e153434d8a8b066e0ad418f874505aa1f1c0334235802e2d4c07d80f304de2c2c62082f5147d051628984070bf6472c5a7855d0742408412080b10a7644ac200401781e603ec00b8275028a08d4964850d0cd6153427280150d360b3c06f83b10802041c0cc84c6848317ec20385131272408211ac0fb062e005a116c109078d051600a80fb01e6144c00b82750cd60c5c964850d10fa14ec1b184c680cf07046a6401781f60784079826f049a005c03388f711e62c645b9814513220bd452687e10ffe1a443ac90a10dfe0f0c12d8e7d0506148c22086b721ee0cdc0ae889d0645019e079826f045a2c4c34887fd0e5e1f2417a8a3513c6071c60f8c650b12084458b856300cd08b607d826f188209bc07d824d002e08d4120896102fe08b412d42419882291211ac2f501e5005e0f0826f1fba005c58c8a4d1fb622b42fd8a991a622e1200bc0fb03c209bc12c80170d221cbc7ee8a351fb617ec4f18b17038e085c60f401784de03cc0f080fb002e33fc81783371fba29047ed90390bf60acc9408b5c838b159433281c4802f093407d826f1fba0c6423f88ab002e40bc19b887d0a461a4439787e10f721d647ee8321051e2a040bc81e900f208d41204321948a151c3108fe0802f09bc3f087ed0fe2188c148801684b33f742de424d89d603ee0f080f304de16bc289825916aa03ec12685230a6214e45ba8b6108fe1f8445587b90742151c22f9021170e3fcc527854d090a171a126c8a915360ad45aa85131fe6293c1eb8b6108fe19a475c824c81f72e245aa8b1b01f62dd43f087fb0d221ee43cb872f0642148c29c8b611cfa151c533901b02f2117c4c983a103d240849068079170e293c10b885487af144c24c821f0a0a2e1c1f982170e050c8619088ad15350c863ff90a10a260ad41f28fbf021208441e3850704362d8423e84f9170d03ee58d8b550a620ffc4c98aa30ffe0f5c3ac90a10cba190434e8337064203ec17a81351502293a1ffcb55115a2c6c54d83391fba293c2058b8707fe11fc83e8b60881714c42898407032e251428480670c96484c34e43ff8ace085c29a43d796361fec3ff90a107ae2a6c33b88d287af0ad41f28fbf0212084463a821b08fa2e1c2b387e686c7020c8234259972216ba126c8c51705078657180f320660bd42fd8a3115ce276c0a7c1c718c9044e300903281e70054137814f0c020784335824d22f2153467e81a7022603cc5a58b4d13d6260c5458b4f021e07942bf847d090e314c5a483430812027409683171ced03ce089814f03c2093413780f28227044c56d40f38cd618047ed817107fe03cc00a83172592174433586010cde1a6c19b835304b22a3c4f78b67056a199c1b1847f16ae0d0c204902720610d8e2b287630f9214bc2058a4284b30c5c96485d102e218047ed825916e22a544c6848308250966240831702e218047ed856506c610d40878259152213941eb8a8d144a305c635852e886b15943008fdb12d2199c118873b181d0d8e4ab89d3021e096615a86670b69044e0a781e1049a09bc5718adf002a180445b81a715ca1594240866b13b60c5c2a6869b14f613fc3338113146214bc3e191f30d5d044e00a88b70d360d441a986010542044c6a3922320ea2202126c1e1029e09bc12c8b4b15b62d3458580150c02237c0d38b4f13d609341758a3e861b0cdc1b142998a4a10d212cc30d04b207840a7860104de15b44568298890713942928b5a853316b414c8b0f130e2d8c5b389ef151e05fc241429989020a642608b1514fe25ec2bfc5650cce4ab447d44c18afe13022d6c0151972069a260cb71152a13044c6457f890215942bf810f0b5a2a4427285bf086916b615a8667228e0f922bfc95712d20ad433390df198515b600a8601116e2b8c56f8ad515c225cc0d38ae50ada30c453d456d8aca05fc240866709ca2b742a487b90fee0acc81c44e188f20a9431b4113802a481415086010c6e1a5423c8473082229a408985ec88170c541ebc015240a0a8430080c31086066453484730c6d0c368bc814e85b309ec34d429d8c02102c208863284b305c40a741658af229820a7c26f03c2053c0b28adb169619ac2a6869b15160cdc15a8259147e1ffc94090a116a232148c8810f13050966335869b066e15345458fdd04b1)) (q (ReplayFast.packedGroup 6 0x25245678be7143e2e8c53a8b0508c207946ec8f112066056c06e821504262f1c0888e76873f19bc2338a1117aa2afc57c81e52066056c73b810f177909466608411073d078e32d87fd0f920ea42c386431155073e0f18a5f076e14743028a0b1092011c12881cf0116028405d840d091d14164be810f165d0d9619c8364841b070410641d783aa182416981d70ca243b20ebc1d505c20b4c18f865103ad140619c886917a113f60c8920c89f319340df869a89eb0edc0e881d904a1138670e8341071e15f416744cba2ae214a125c55b0495131e0ea91e4836f0edc42d405f836e0b840ea805f23d6282c1de832085470ac412082a289830ad46774365983a31ec1b2447d88fa31d21dac56f1c3a0ed419144b1876a0c8224ad04f18fe47e2116c583109d06e6289822c80bf227c0dc808d0ca2017a1c7c653071d0d3630084e0823f0d3408f40238a42008a1cac65f07290a8e15882a2858b0b14056436d8c9a0db2056ce1d01590e262898388856315d415842e78cae0b9a0dfc327037d0ec617883b0868312541a0410b80d6042a139c58b04e506ee33381ba8953013c82842078cb2081a24fc157233d06160ab8184836f0b840db41b985c206e2191c32305a90b1670e82c48253192c094436d8ca60db463a449b8ca60d041c7c83d0641092e1258b1c846b46e429e838e815b02b448b81d904690c3622a88c483270d0c0a2809d03260c3224bccb7198a305473444858a721a62241c3d71b6511ce1ad8cd087af197c1eb40df81be0b3a1ffc17f0fb50f5e3308663155d08d60e8823486db14c406f869c80bb234c02e434f8c0a40ca183c49d04810bee0cc830c84ab165412a42b1876616720a6c047029909be303889884ab12b432a41a788f211cc05a41199cfa30943ed402f805e00740ed40a989261952048c1210231020624d830680cf019c8e54043a352401a00bc01709d2010a029c525090e23ea021c053012202045be86591636010c00b82bb05a6070427380a916ea264c43687fd066e1f24486920b17050246048808116fa010c00b8b1b0cb2069c4c98aeb0ffe428412a8a4f132619645ba87e10eb22c6c0bf85e884ab180c4568e3f153612345b641a795d6147c17d88ad2406293c54d81a71a722e1a054c2fb0a3e02a20eec10f18b5020600b88ad09be321a021c017014a005c02184e91636137c1374043802e13a400b84df03ba005c27384df0086020432c92a1102e1f843fe8b7516c21efc3ac817f0e1639f41c9836d0a92148c527827f0c422db43048493128a0952021c0432546264a040c0810b5d09be1588b0c84ab09545c340258962009424b849503a6073401841a795d62c6c19c8a9a827f027c7f6411f869e32341c7405d92a61cfc29b869c8087010c029c0a5002d010e021903b002e010c02e84e701f2069c26f851f00a62c6c5868b11161e19842928681108e20140bc87570b2d014e02e8043002e139c02980f9034e137c09f8659023e2dd45b08b6d090e14943fd8fd90f8e0fcc8e58b8317ea479208fc5df023d04fe5be813f021249641eb41dd97120ac45af411f802e47940e0903509ce03e428f86871192203c3af8105029a011c1a5911923f20bf419b8a49183a27c202ec0170086147c044814b023e36fc07891e5039a01720d3c4070d65010e021808189d2005a021c0171c3a005c0d3851f0086194c1e08c27059d010e00b81a70a3e12c48b383ff0cb222b40218aeb16362e2454d833904de495c5274043802e147c45684b107421a1c02188050f8a1d0c040858d03ba070416a8c270bbe04242e18a9515ca0f9458a43ff802e147c5718b7d16261a1c4028743107a0d0419082cf115a309c549810907c90bae044818a84df483404481790296042421d425b842e32fa09fc13f16f9096616584fc83bb147c25882d3059e3fec02588530112076a0d3c0170a3e1a5434c864b0c9a12c4167842d10a504a63278653099502462738017802e0244619812882f704ac0d091e4828b0d0c1ff413f96de2d6462d8b648253005c0488a5109da005c048834d003d02460ee813f025223345898091002e09bc15d89e30c02069c58a84a9162e05141758a34828b46042898601028a0aec335847102f61a6c1a1825904b507760948b1b1626005c0ee8aa3100907768248685162a15ec53f417b8cd611c494d81dd0d3621f41ad817a87af24c4549431d82fe22e212cc4790c02306412c863682f7150405089d507ad04a6094817a802b005418e4251802a094211ec015047910d600a84c6843b005410e440b802a127a204c0150a01029600a80a481eb005407a41b7802a06da0dcc015037103b600a80ec85cb00541724307802a0c1a200c0151235069e00a81a687ff00542044007802a001a1fbc0151b1d017600a805c87af00546a343c7802a18ea1e1c01515390a7e00a829e871f00545344363802a317a198c015071d0c8e00a8a288643005446842c5802a0b120f3c01503cd0c7e00a88d6861b00541fb42a3802a1692141c015114d09d600a926a84b7005492d4259802a0a8a126c01523ad090600a8fde816b005405a4031802a00c211ac0151f8505ee00b813f05ee05ec33a826f046a2dd44c9817f0fc239f43ac8523120e1a7211ac017027e0bdc13787fb0fc2201c3dc8685209208d4291824114ce25a42bd898c8483) (ReplayFast.packedGroup 6 0x6600c8015062a0e8a00cc019003a05cc00a83150325006618a82cf23c60c3412c87a70ca200640b482a4803310ac2ef884d0bb1005600a84e30039005600e84e50a9a006403a8085003a0054141831506fa01dc900814508f202dc2184077803a006403a8077010b306460d814880ef044446240758542006600a8315003a006403a80772402025416a82cf0c9a19440fd8431008e0c841ea85dd0b3a46bc0428434812b114c13f4077803201d400a8315003a0f6416a9035059e194c32882bf057a07ec190824103a6011c2ef82ab07b20f6c21884d10992041c62e85c104e612d203ac07500e230640a49151060d006600a80a5062a103400c82d5059e1e9c84e81fb086205a49004019803201c403b8c19029210c417090cc802b029418a801d014e005404a837d04fa04461a68234812b02940538015059a007200ac15b062a00742ee91e3002a012c0ec81d3002e149c1868110802b0294053815b0bba0c5400e82cf057e0a8c04a801502230df47f8827c802b0294053815b0bba478c18a82cf057e0a8c15e81db0c12025400b801d0c9a1944293869b06a60df41a884f90332005413e4095862a0b3c32685dd0222025434c4111862a0442186c93b09ad029e00c80290132029c60c814919fa0b8461d85df077e10aa0adc315059e194c328801d0cf2056a183cc19029218246094169862a40d400e84d1099205a40f942a5927600bc1ef427d859e194c326901083f709f40fd42a1854a0074150817302890b3615281448337012c0cd42c9909e30f4183404d809a310a09bc1d10ae20202001c93510ea0fa465d8003059204dc6da40818fca020401842c99b8a0fa46e342838c021a542108636803f10bc9008526803b007c00e423988b6231200fc18f003d0076052801c81bf17ec06f41fd98fe1e520d6c1ad193d05ce60c8148822305cc00b40df8a3a10da00ec01d0222037c8f192030bee40e481d86510bda17bc20892670c6d044608891e2835b3c9c1f58f2a8223221c088801f19f6007c0d6831706f200740fe81d103aa16442cc90250bdd07f634481ad003a17642bc831706f206642a690390ca60b2418682830bfa074c68285f3080a0c820d6c01d24ce1e542ef854d20721e9c32887950bea33742ec411f83ca125a00ec01d02230c54167864d035a037e67d801f862a0fbc1bd401d862a00742308315003e0b3406f862d0d2a193400e84ed0a9e1a6200fc01d062a118400e831503fa410c81a82cf057e123c00f84ec803b0c5400e82d481873b746b282391e21007606f85d30ba20c5434480c3207246bc12c801d07c204441be83790332005c08f869908aa0942088c0df0ba6030c18a903b0d12153408881a1091e1a6a061c31501be0a8430180c3207206fc31e8257084e24620cdc7a9077d037e18a819b01bd123e6f2816882231e9c827837881bf037c088447d8b7207da230d2ab09d9066e33f84ed003e066c1f740df81be19fc67d80df062a19fc27683ef003d10ae2938016881b114c26b43ef859e0ec408343539fe60d262159150861b413c33691af003a0cd4164c8c508b6335a14fc037006a000a13ec04b05a9081610283dc84a309f41288c4b19a90856551854a82e733647cb83eb1f15037e10a84eb003e0c54955819b02e6037c4c9417389d60c54955801f0592221c2a6835302e6038c1a9830d040a0d2448a8af1053e177c82c8db114b90d2619b8348876f085c52b43498ce623144698523069211fc460839f93722bfc564841317850d26173899d173a2bb45538b930ace19a41ce88fa861b1754744830d171e2bc45d989a7021e230423e8baa861b223c5d0891117bd0b26275801f062a4aac0cd80df1389085610a84ec85570c3413f42158a9a085213fc4d710360df2128cf7b07ce333a10ac2150cd61a6418a92c9110e19ac90c82c90cde1a6c1a8835304a20df413f80a1069e1502128c31503320b3c16a80ed04a106ee2b4860b037509fe0eb82aa84a3194c32882bf1426090210ac3152592221c2e7801704a209fc10a896b132a267c4d689750cd2196c23f85670752130213fc9b7134a24444cd4251862a19ac46282cf04a2194c328819904fe056a19fc45b07ba0e242a0427f88b60f74014843484a30d2406f837c842b0c5496485cf002e119c10a87bd0d6a18a413f88c506fa3fc40054215a592173c00b8467067e151a0adccd70d35044605283150222056c5d2865b042a2e1c5f684e317b6119c51082d503aa308453b42158222270c18a84ed03364aac00f80df85aa037c84e8cb282b704445c38ba503c62f8a088c4e9062a4b2408880170a9a04442ec84eb0d12139418a903b059e0b543298651057e07040ad800b042a2f644e08bb7143e2f845d18b0507521e8c3cc87930f921e944418c1714ea0bd45e3421588ce2eb45ca8bcf04270ea463187a282b702c407e8107103602cc22989510b95044627283150b9e1534088898f16ba2d4447588ef152e2dfc4f9865b08fe19a40f282cf05aa0acc2cd84bb1e4a37647ea80dd01b60bba088c5cf09d6139418a811112de26c44e089a3133225744dd866908ce0f241f783a1227625943029033051a26a431485250fde1e8425e41118b9e13ac272831520760b3c16a866f0ca6194415f859b03b216640ea84bb04821a544aa837f04a2002c1cf8bd9129a)))) (q (q (q (ReplayFast.packedGroup 6 0x96c0cb4075860a28f2009c013144500ae03a811300550c165448b43165a2b6415a86670aca0eb4297425b8516043412d41ff83fe29aa170ca2108b2286a12dcafb03ff12ac5ed4197945e28cc4b38a3d0bc629aa0c4c98102e7259c145825a82372b045eb845d15f5026e95189e901362742015c075032e0c54170802b254609cc0c483050236216c1d081728057144c2eb83150552101c24183050056046c59f8b2515122d0c5968ad908fe104a08dc2e704b20d4c08d83c5038e0a444b3810d14d500ae2498c83005606840ff4305942a286c4f4895f03520c120ffc1ff19310b8618a8075032e0ea4951826702d20b8432d87e10fa20f2c155837a87974a8c5448b43168e31e45a242aba5460d4c1e2817f05562a7a1d4c0750ae617e447f437b88460ba2170c48f13d1065e0cb8475049704142b0419789ce0c540718197002e4a8c0b492a306fa0ea40b94075862a01d41bd83cb0333180423092a3002e176c6728199049627a414aca8916860a54596424b838a0e8c145825b04961274255810d02fe196417044ab97ae16045e9449d960629f4578829587920a521d1ca0d142a286c4af8a050cb20e8a230c6010bb602ac31989d513ca03049228c46879705c403a437b81c60dea12dc97912e2096c4e143a38a4a0f2a125cb0704962b421bdc26709d90b06583824b979210d45f441c5892e274204dca21140227644f082170cb60dea03ac31500ea120c04d842b02de071400b416f96662cfc4f48a3d15122d0c5968ad9090e19640b741c5838a288c5f58a79078a0b045f241c588ce071432c835323fe05fc21141c5873e1d74537409b890601d418a84e705ce09640e282e70d221d2c04d41c593d228f45448b43165a2b64125816f838e071203ac31505a607040718267090605bc5e5807515562f720b7c461091e0a4424b816f05d326744bc89710cb633820b7c4370cb60e8c3fe816f02760ba224bca2f14e628cc4b3843514c9123e50a8a0112be06a432d810c8027288450e89d113c206a4009447985223dca026c105009911865998b2513022cb456c8b390496196c02d443797262a9c5d08a0115da10d6087845c885f283455d8bc515ea29945e481e5042e3c4a215cbaf177e121c5608bd715f62f4c209c66706b70ad475c411f942a2b045eb811f136504961ad8124846b078c00b418997ca29bc0c48b3f15fe08d456441af93722f94537818917a62cfc57f8ac902fe0a3c0d74411902e1e6c57887a3002d0966537839f04b11036339890d03ea1712202c30905f909f613e8af687df1fec03b87c7014e0fba1ffc3e905a50fbe57f8bdf14de2f8c147801287d70ad486f416995da2a9c5928a57174e05a411a439d961229e40f8928117d90df659f837d0e8e0e72103c6b9040d0fa62fd85210ca20afc00e85ed010e101c0c540e5857a039424d420385ce2bb45538b2502d20dea072c20301c90e7e1cf8b3e87471fec1d1881687b72f0c5d983df0a4a2f4a1eac7fd0d221f243a583da843726fc5da8bc5182e2f5a08dc2e70ffa1f2408d82e70ffa1f241ea86910e96086c1f4920b17d50fa690589bf159a29cc5eb8339051e0ffa10dcac904360e4a1eacb0324162bfa1d1c7970f5a0e8c1ea899d2412269a1eac3d508a248245d543d5971e2e4c60b8b9887472bb49048af086a32fac5dd8b09174e2f94569826108fe0d4204dc3a3002e026c1ea855d07522bb4553848d17250f6e1ed811b82362cfa130c9c5161207c4569826117950f6e1d183db241626e21efcb3f073e02121edc3a324160f5657f8ac9091a2f0a1dec6050ca20c841dd85a285b30b6414143b795ae2bdc0bf897687472c0c4df8bc5091a2b320e2c2b503890e7e57f833915910e765f18be517be06245fd4393967e2f8c57f8ac91a6229ba0c4c18917c50df65648be315fe3c24537409b937e269c4ce809b13710dee64787fe845b12741164353a14e05bc0f840e581ca0d4a1bcc65b10d90d4e6468859118e18e4458434d954e2e4c5c78ba1173a2bb41a6839d06a30ad43a58206869b2a9c5d28a571e122bb218bcad314f22c247848bec854b14c43ef86530c9a0a92101c2030d350c462aa8698861b259c4e189bf095e26e20b9c55d02e509ce5a38b3f04e62d0a183d0590d350b865e189b915fe12ac56442cd842e06ba155cafb06722b02152c05d18e90a86812869a852f1a44397874b10aa28cc7df8a2e82df1a44853875f072628cc19c8a2e80eb07c403a412d825a05bc41142838d36461434c403980720c4213fc7cf0ffd083e1078db284370f9410d8fbe84fb0ce455e41e195ee25dc5338ad6832f14c40cb81e1052e4482107c65f0cc62e44561415b8a62143c0ad820e84370844084821a845748041a2894324be485a057c0af045632ba139cb45095e28f212ccbe524ae2cfa11ac28f197d07ee4b389c50eba26020ccccc10c65064e1de84b083132bfc10b8a6e82e711645f44169974a0edc576415b8a1e21920a4c5650221007615d832103120072088c65910a1029e6a6920b17d1025648782ac810b0e7c5ce401d8ca20074190407797da31945f24075974e2b4c4e28bcb08262c2200ec4052329006632c865b17350056456801d20fa006400a818f241900664438015031e0c541be8173062a0064191802d0546005418a801905aa1664083800f0281) (ReplayFast.packedGroup 6 0xdec146819d15b22d0c544898111aa236459982b50cce064c592865b090211443fd91ff1faa037406d879708ce0bbc070419d82ca4a8c0cb802b043e0dec146819305d2046c0cc817f0cb60d4a0cbc2a9142a27644f0895f035227a419c817f0fb62ff40ce8c048327137c015416589c600aa097c603053609ec12b84270c6d04b650a8ac116722e6432d85cc814b27844bc8afb16122bfc56c817f05e500ae052802b09d9022e4ec808b12bd02a651085cd15a100ae17f802a814b3f24015408b93d212345064067815207f4415405f8af217f42f78c7f00cd00ae00a805f005619cc045890d05b232345c583c32546080c17392a3046a0e4a045c05f014a4a8c045809b025a05cc5a3412d81360eb40b48173051a196c4c08a8915b22cb45a28691056a085c23f872f0e960c9411f81390559022e045802a815312842ef40a580be00ac33988d30552022c9518673060e04b40b280a902d2196c4868337014a2a7c51e40a5851a495c05240a994f22c244e28bed168e2f2c10b810f051639ea052c98115b22d140978b32811719cc2bc8309022612842e5405f802a017c95180a50056243464683c3118a05dc82c867303ea0d7404f80b304ba09dc2738541033a13bc249827910b60d04300838f107a0cfc1d0863705a2022c170840f02060a4c0d18c55060a19640cb81f9166e071c0a981c9140e111436b40a5814a00ac33981af0926210442d80a904f20e2441e831e815321042b88193015106be273805f254606dc13381af0cb21ffc8508261002e19643fe871b0f92065c14681c7110624948ff41b793d2099c1d141658552274451089e112be06a4506812f842e043c73d405f802a00ac339805f05b22e2a02fc02b0ce6101402f85de822723142bc85df0819017e2fc858f1ff20592029c5670ad2285a015c02b00a63f24276405b8fc21ffc3ac87d1214221ac1e5405380561024015812f0c7a144430185172546044c02d805f023606ec16081cf0cb206dc2b382b303c2014c55a8857157507865818a7d15e22bd424388fc839f08bc57f41bb93c2073c50d412f80b64a8c01584e70812017c08981bb012a07845668ad115a62a24305812e83c3025432c81e1014f19643f087fb0e761d643e887c70796140405341e196062c1c584827f18f1025604a8afe8377017c50a887b05c2278450d81cf07421444012412f85220852079c1e505b62a7c5a1409597c62f945ef8ac9073e06ea042ca1b025e2f7a02dc02b05ea03cc015886f03c20714951808505ce0254485811300b626fc1ad897080b7081c39d87d104362ad455d805b1581086e08982b5043608c41238eb91769091e08982b500b6086a118c2b5142a2f5c5d781e50aca16cc17184b711f5086e75c8bc4840f044c3ab821b0aca08c455a8abb182e2b02042c3db010a0c5419b8503059d02564bc8af515e22bfc57d8aed0a4a0254598813500410786015863d053a176c0ea858f082e091a0e2c1d5097106661d48b2481e700ac204802b0bfa38fc0cc82b30056017c2fe851701e6044c08d81e1045e19640298ab515762b344b88487182e15948154053839e044c0e282070226014a0e7c11313b2073c506422f9786286c4dc8bdf159210d459f41e182262c0c57a8af115fe121c75c411b82362bea0ccc02b0bfa38fc015805f0bfa145c0798199081206de32c81b70236078455a8abb12e2016e243805a83c3046c08982b5038a073c0f082079302269c4df8487040e330a0f0c11302360714029c659021e07745a18053165907760bf843a839f196450e8a0512be014e2b28052838b0ad45e289ab166628340f2833902fe094a08dcb39177e28544d9810f023506de581856505a6070408841999786286c57f89b917be2b240879037025f117459f40f381e60f5c34140f38056017c2fe851708120f5c097819901e606dc15a8ad7076e1dea079ca8501e62af20dbc1b70d02200c39c82df03ca2cec3ce89b4836f2cd45e6839515ed06661eb8199036e2a14079c96d156e03cc55641b78d02200c39c81b7038a2ca419c8aee838b20343df88050eae149486381e1067214120dbcbc115e6330c597419984fa2cd2097ca0912b2277450181dd141d00ae00a802a8227044c55a86651599044e3338669176902165e98bb31786149404240e5945e29cc333825a805706dc0158653039e4a8c072812f0a260e24285838f022504be01586530c9a314c0db81cf01ca066495182bd045e194c139812f0a260e24285838f02e6026a097d2a3035e196413985d7085e07141ea842b102e071c3d689e1140a305c4af40e582e200ac15f836d025e073c0db92a3057a08bc329864d18a60aa42eb837d02de10bc32c81c501ca0d341a8830d051e10440878e7e81cb00ac951864d062203920e7c02b057a194432682a10969044e04d82e7022601d20dbc02b01460764071832109da06dc0e743218aee0072051c605057e0af4328864d0ca6167c2d183bb07660cc419090010bba01cc051889123aa2282203d2170d3101d61738b3f13d201d459243ada546295c32d8196855707b45a2417382d205cc32d82aa85834a8c5688b450582270a1d4c43713390dee24b8a3c860b2f4c4dc817f167d096e5178a73146608c43e88c7883db0a3430586230fda1fbc3ec87d303da31e453e402b80560b3a089d2a302e6)) (q (ReplayFast.packedGroup 6 0xfcc0bd8003090600b408f405d8576017449540678026125433982bb0ae2074432a807500ce0bf203ac92b015e3f1202ec0af02f5016e60e836712ce05fc535402d934e24dc4d5402b85760ccc657817a8043008453c8ad317d60a2c0f28f1e80430a447238f1f180e3f340798a2e803714940104013803633fc015801309fa138427640138056006c0098673005a016c02e827909d9016e015801b1a0e145407184f509d900b6015801b1a0e0b4c152849b09d9004e00d82f5003600ac009818f062a478c1a7808a802700ac00d8d07010e45e4951805b038212ec0098089021a01d424d82cf005a214a03ad2a306fa19641f78074805b4a8c01685d7055213b411580170926245c14a842501d207fc2338478811300ac00d8d070a2a022415182b1057e048404880ff0645022601591790bb9016e951802b0036341c8bc82d30936028c03a805b01d1021e02b801b8056006c81b818f23c60af4649920d222e076a016c9e114662c2458181ed160d007e16482d2803700ac8bc802b003e19cc04d85211b7e021c04484e105d6052c00d802d057e035c18f86550af2240c26a40878056007c339809b2546021c17380a507261f843ff8759214202a405680a7147a053c5a240ad96122b4c15a839c814f0a4405680dd029e28bc19c80a681bb0d9456840ad9466053c58340a993b227844f489d11e122882043c5211b7e126c2ef82d30342062c043911905ca1712052c09b0226007a02ec51b0322471c0a3805d057e0b4c8ab81a08137007c33992a30056021407181d701362d1c4f48b39164a2c6c51e865b08ce308204dc02b2546007c339808501c6075c290809b014a15c40b4865b0ffe0d4c8508179028e13b40548317005619cc04282911b86029a054c53f07820c2a052c02b0a4236fc0eb801f0ae202941ff830901520bf204dc0e11445021616283b5015a0b2c12a401fa54600ac04d801f16862ccc56c8a89167e0ad4333810b164a120475c401f803e02141738b0915a6288c5e58beb174e2f946618667090215941f54085803e0b9c2908dbf00b6022490682eb029605e400d802d02120c7c0e080dd052202140a48b0319c22b32042caff010a2b2206ec9d90876278202dc2e70bae0aa412c80e101ba0d4c3fe82910aca15740bc87c90d6a37cc02d8fe123fe04440f4852f0c460c042538155038601e444480e5088609b414b410d8bae00ac23b819120fa07a400b842d085222ec90b8526803f175c2908dbf0936138400f82d306fa070432c83ee813700ac2908dbf2546075c133809b168e2d0c54489e9147a2c940f2828d03da196c5a287fd07fe1c6c106409b84ce075c15480e901c20374148809b0cb62a9c0b481fd1801026e14883530ffe1ff40bc87390d6a07a431180790c160a5c10887950135042e59f865915122b6415a8b430cce159459988db09be147c596816f090e00941d08cee8137026c58340dd96062b345d080dd14e503a65848ad3144607c45f58a79183a40f417640e193b2278450089d101bb0ce406dc65b24ad02ae32d8291115647fc1f68cc881530b2403340a58a4236fc15f82eb07d1007e2908dbf0bf6126c270801705a606840c58087069603a48ca84150836007a04dcad119862fa2045cc93235d016e5768ce1154d00ae015867500b6026c242808a81370d0c67e8145062a027417d408b80b600ac04592a30136231448683990a4614fc1ae84df07be005c05281e3040502960978ff28137022c951802b09be066427186750136075c11a81ce81374a8c0cc865b0236026c160837b014a02ac0548a8902fe0a2c08c40a98cb602a2055c65b063a2b62054c2b51a79029695181888117016c0158675050646e4045827b171502362fb86368117016c0158675050646e413b827b0f2a176c055405b802a016c04592a3168d022e02d802b254607c45698b09138a05945ee886d03ba196c084810f174e31bc5e5405b80564a8c046805b167e137c11a8b2480b74a8c046802b00b6036c0b280a509be0b9c05487e10d221d643f686ff0e96022c14882e90b9a04b44578ac9154e05fc0a7836908b231948ff862306760cf41d583a703861194189810b0279022e4ec808b03720f9206dc57906121eaa046d2a3005602344f4849116362c9432d84e31672119c8ff81d7012b0a3451e408da546023401580950522036c24881d702e5036e015853309b60cdc7e480a79fc2196c0b44095a54605940eb8196811b016c2b8802b0cea0c243ca858f0b96025413d835d013a0abc04684c5194102360ea808d083609ba04ac3d90e4e15e433a81f309a6213c20081d90779016e01592a300b607c45f58ad31612288c5a381e50cce0ad483e83c504a5016e95180db0056075c02d8b3f15b22d0c54489e90cb2159433382b51faa029c10f84df16661204592405b80564a8c06d907d03ae182406e80a501c2025432c80a90ffa16dc632860b0382016c56640e1943a288450d860b0cb216dc3fe40dd8056036c83e92a3043e071408d81cf0cb21a44052874b01160a4426f810d05d1036e01580db20fa4a8c06e8a7915a62c245118b47078a2fb414582cc81bb00ac06d907d2546065c06e8b43055628f206ec02b01b641f4951819709be05ca06dc1652546036c0f88beb15a62c245118b47078a118a06dd2a302ca00ac0cb821f0236) (ReplayFast.packedGroup 6 0x2a4425809b00c102a60548f2d00563c940608f1504ca327c05d8d6501420274264921907ba0b1c7fc85a706fe13bc794844907f21e143c3809b0f661b4c8af861b051a46b2054c0c11e2a099464f804f0176359401a8069017e3a84227815721aa1f0436587010952376409d862705160602053cc89193d02961958f10813702ec6b280bf1d42029c35f402b80563c9c22680c11e2a099464f804f0176359403480bf1d42026c05290d5014f1b2c04a40a5817e3a8405d809d02ae05540a881531e5a3c8c73b8e35058e486c27d8357208e46fa04dc0bf1d42026c0ab81531e5a028e2668e34813700ac793844d01823c541328c9f009e02ec6b2806921aa1b2c05d8d65017e3a8404ac3f11bb100ae0608f1504ca327c05d8d65006a01a405f8ea1014202641c682dd201a12cc8b384d1098a3cb471a844f02ae12a41d28881018a3fec015405f8cd621f48c2869a80bb19ac34c869b063213fc96485d90af2017c2b5805d0db607dc81a81bd204902460369186810b0214001402d8cda00b2042c08520762ba2042c09b002a2c640428c3115320ce44fa8991002e05fc0488367149a1d6c0ea86070e7a320404a4091802a2c644fa828b091202445c0409b80462dca042c015163219ac00b808516a6196c4fa86910d7230c418c8a99005a02566618b808037000c18c80170006005458689ed012a2d6c96485d316be0a448218a8d00a6079478a82a903aa400c56e80670672006a04ac003012310cc00b408b853e0182023c04722ae076a044c09f013a0d72043c43d220d0206194922e80ff1d840f540778dd21dac25b844b1a6e093a03ac07505220a3451b407594aa0a2c5914067a48e09dc04e82ae80bb37047fc856a80b740bc0fa887c80b302cc8804057813a46da029c201205d0136793844b1e5900b62e7868e8057012c0184027838e084a012c4e90005008e27580028043098c1b083f4803f2e7c5c683c916a5006e5158ef4800722b40014013813a2fba001c0130036000c27182f68007006c0098003003e03c48f281cd0a72126433a82bb183240d408e80312352040c26c401f80260aec00d86750006007c65783331f8a19542b191e50382016419791eb066e008495184df05ce044403b401f8026000c1108225003619d415d8c1923ca47ac0e98249003e11cc1a1881900460e4426f83be8047069c218401f8006004c8f281d3057647ac1118c7f0036306400f836b010200c432780f701b2177c19585ab23bd007e00982bb000647ac11292a323ca090c12481d3038240d41118c7f00363064116803100a630f42b185d7022201344dc400380260aec00d8675003e126432a80030666049c443802725460cbc19b802123ca137c0e0805b183205ac1e3401f8026221c15d8003065e0d6419b8caf0666008400d8675183200ac4128fc5206a47940b5801f12a204dc2c885930816137c9518025055204146c383c50046301c7238f1f1fc203cc54440278026000c00d8cff0576306402b802a8007004c00d867508e2000c8f891e48007004c00d8003183219d463f82bb0bee102c34c80570bb615e401684d3104d000e009802700ba31fc00d80130576306402b80030af21eaa02bc573003d000e00991e5044e015c013832b066e221c00d8675206a0aec60c84c3099a041426485dd0caa03642b983f7002e0d2c001838b041e07ea02ed01523c9015e89b801a804f46e400d402189c6006e009888700260aec60c801b00420b4c0918515203207bc10e84f705ed008600d82f500ae4a8c013801b002601fc02e81c100ce008419b805b85ce01dc02d80748043004c00d85132302015c013807f00ba4a8c09281a101fa12540e082e723f20844043890d05524a8c2eb802104e5021e4e881a91f99019e0928c190a621a7c1ac81e700cd01fe013801300360aec8f2807f092609e41c3832f0d2e38fc1a28419034901de5e989b910da2cfa02dcc6515462d143ac805a80cf092c81a405780ae006a013c01b00260aec60c805d03aa07640339017024e0904289860508060ecc01340759402257c4f483791429019e009805d03b2074400d8c1902b617e471f84ec80bb479400940238606025200dc01b00260aec169805d004613b481a851f0995017600980230036464407c402d8af20bf480288268047004c15d801b05a600b40118115005e068428d819109ce471c0a684a308ea0d2c0ed8ffb036a1a5c19740238026006c016802325462ecc5e184870026008c9518b3f14362f9423b8c5909ce2e7400b85df015500b688b801a804b27445008a2301b627a200dc077005a004c8f2849503820aec02e8609098e4a8c7e380250666042417f801b0666042404382e7065e0cdc25f80751fc100963048fc723ca131c0e08c190492009425f8067168a319459f4067897e0e8c03a82e70ce61a6c19b8fe0804b182428e8025061e177c2e4405d8ce6004c8f2849500ce00ac0d8805d0bf603ea029ca2100a6044450d402d805a01de494817109d901d61488076805b00b43048fc700ea13b2043c08713d101d617f802d802647940168075005606c402e886f09d9021e500895f141a281414c8a1480372cb45998b2500362ce203ac0e309da00b600991e5092a40d4133851d068200ac2eb801707c206c41a5838700ba0ee443785fb0872037c1c581050162))) (q (q (ReplayFast.packedGroup 6 0x93c7508f231e5a03b413b8f3122263c52031c45f035900ae6698f2d00563fe42598457081e106c7958d650882015c01a8e3480af01a46ec8001018e05843b7894f04ba1bac11e86cb07e23a82015cc9f1ff212cc6ec80371cee103c20d80351aca38d409c802b00f9010e6ec841500830fc46b2401380260e34102862480273c942a18f2b193e004c01fcab121de021a01ac4d1035900ce01a91968057474415b400f9a6a10b400740218ba64b22009cff91e5100368ac8f2e800f107434a40018066359464f804f01723c540038f2d00263a840ab802b1e5615140068441000202ac04e80411e2200fc11982491102019401086bd0d861b1c79187070f2202040c388211cee0a240774041809e055c2a2844100da097c1ba84f11bae1c1c36081870522019201fc0331aca327c02780b91e2a001c79680131d42055c0158f2b0a8a110400086510c9a194c04f81bd04520cb41938e771e4601ac1b08c9a806737640158f2b000e3cb40098ea10a8a1104055803d0276294c03e4013800e3cb400080a1013a027c12680bd1aca3c546ec80130df200cc119823700863c4473b815d037a08a409c80c9227900ce00986cd013a027c050824d1aca1fac64f4013813a027c050824d1aca02fc64f400d89de00340098e77006603646b2403389de004c73b800d016e03047504013800200340998056801b00ac79580071e5a1104055800d1aca004c75080bd193e3c5401f8033020238d40318ca7008239da031c035009e01a437c86fb0d821b3c04b8063050201ea020c0bd1e2a327c05580430b4100ce00380331e4e3cb4000815d02c2058c73b8e351e460bc490e403f801a359400380b28077040471a4013800e3cb40ab802b1e5615140c180071e5a055c0158f2b0a8a110438087b10a5900360158f2b000e3cb42208001015602e405b8c9f1e2a3a840278545001a004c7918361030a035c380401382ae0ec4259852b0f6a1c240c1400d80563cac0038f2d016e3a842a280b91e2a02ac71a820b01761c22003c0010156003401f8ea1015e001c7928c9f155200ec35e86bf0d861bd43658707010639dc06280411812060c6b285430172004c78a84ef06c2045c79180cf0131031601f8ea1010639dc060c1351bb1020e0038f25015600ac64f8aa90d7a1d8404180011e56027406a812b03560302041c133000e3c940158f2b193e46640418d64800f001c64f40af82aa054c7918099876238d204ac39b1ced001e01f8ea1013238d40a9804f000200ac79591671e4e10fc04a80b91e2a031436084f11e2206f4057806f00d63ca473b80d5000d02be01f8ea122ce3c9c04a80b91e2a013c04c8e3502a600ac795843f018a1b0405740c58156031204cc001001a027406982b901f900fe04c80a1013e09d478a809d049a359464f80ab19121afc3658001013e22cc01f8233046e3b7478881b3057608a206cc1391bb1030627780c080870004328864d0ca6027c1198237008503060f58f28801b00ac795800d08863cc2021c32d1e210036259800100563cac04e800d099213347938e35193e2ea480482b7246639da006cf230132028404f80431d4209d478a8263096602ac26484cd1e4e38d40af800c8087327c0158f2b0992036c793403981360eba000c0c11aca00ac79580431e4e000405580a1013e026464f80951d4209d4797803901ba036479240dd80563cac21f852301560e0464480350d7e1b1c3b38791075e2cc423440399e2a3b7401c90cb007d03662cd8016812b359464f80bf0d9a0252060c0ab193e0304062c061006e3762060c02b1e5600040218f2701823c9421f80ab0d7a1b1436387370f22031423780d91e5d036e25984cd043238d206cc0b71d4202e478a802b1e5602ac79880d908363ca206cc26500aa47640be8b97002e166c44040c581723c5401580c51e55035e19b83611b2e0ddc46540c181723c5464f802b1e563c9c055803b00c21af436386c10f220304062c6211e6103060158f2b0ed60dbc25980b71d4202e478a843f00aa02ac636846f1e52150c0758e7700d60544057cbf91e61010e00080a11e5e132423e92168003028400080331e4e3cbc02183e302524012021c4cf098a010a019cf2d013a027c050802b1e561514750824d1aca327c05e8f15088200cc119823b046e3b7478891f11e62178413286210d1645143c74033813a027c050802b1e561514750824d1aca327c01a804f017a3c5422080ab0fd61b3436990950d821e440578063007211ac30f82870dda14a41b783d11e4a169c01940bf815602b63608c888073327c44080391db9000600080ad01673cb464f802b1e56110405580b30d8e1e4423440b381563222057c8cf00c502b66b280b900a33c541328f30800300ac7958f2d015601446b280b9016e3c540598c9f1d4200ac79580ab009e1e343c486c1093e0004030405180563cac7968441015601a40578e3500a2058405640af8142027c04c80af1d42375464f8f15015600ac7958c890d8e02ee3c880b382ea3cc2057c06900563cac7968441015e127c058c04f193d02be055802b22623caa056c7c1226102ae79780ab014202bc0568f251fca16e434c40ad805602b479540af80563cac05591671e4a02b61f68c9e815706b4015c02b1e6102a61c38f108137161400b402b993e02ec6b280350056) (ReplayFast.packedGroup 6 0x3483e80128053003401480311c6900a600684251aca114c0038f291e5e3cc4224802900563cb2014cc9f1bb200dc0b08057129e39dc375813919d100360028ea102023c9c0038f291bb2327c01b8029006600a40068dd91c6a031c0038f291e4e0e14222806f035a3cbc798802b1e5a058412786eb0de61dfc3ba83fb07a6184c3b7402b800a3a846458ff08053003464f8e35000e3ca47938445000a3a8425984b71e5a00a40d683c91fe23fdc797861f09de00441b88f311bd21e12014cdd9006e001c7948f27070a11140158f2b00c21af4363876b0ec21e4464883fb005211aa015cf27000a3a840038f291fee13bc21283711aca02b43c0400d9bb2327c01b8e35018e001c7948f27070a11140028ea11e4a212c01e800d1e5a12cc0158f2b1fee13bc1b887810ed200e2015c0071e52111455886bd0d8e47143b087911ba631b4014c60b1e61003602291c322ed0016002802b1aca00346228f24801b00140068f2b0a8a001c0258f28800b001400680071e5237648cd8d6507e21b2405880e6801f17442764005993e00ec259800f000e00a44258f2f08a60f8c2dc8f31000a07dc138826b1e4606fc7884029801e00ec259825d1e4a00340bc800100823c9c2298fe3005202d401a81068083001c7948447238a3cc43088f2f0022021201ac0071e5205b46308034807737640078f25008a001c794803b1c6a327c0208f27109600ca020c25d0002114c2688fe30052467479182711e6100ee6ec8ab9193e402436190870e0a09746ec800f1e4a0114006815700020184047884b1e5e114c008847b0a86061c1af828521d63c52008c63100a1003e0bc81070022001c794800d088e055c0378c9f009e003c73b803b09de209409880412292150c17b40419e6209c413580a51e4500ee64f8f2f001e39dc02780071e520034223815702f201bc0188f270dae0344798826504e209ac78a8f231e2218c4195926f06aa0502018c4d105b9003e64f8dd9006e013c00880071e520034223815700de13cc0a183470df61bd436780970e0209740c0835f050a3c548758879001e08cc03d8d648023376409d84251ac900367968011006206b40188f2d0022212c79684550aa6000423d8421001900c67968dd90086327c01b80610d7e1b2c0188425008100c66ec8f2d193e00dc03086c70f221af40088f271e5600c471a8153009900c679680430056359402480711e5600ec00d80111e4e001c7948445070a376464f803700c21af43b583cf0cca1b1c3c8805500de300c0268151015e055473b8f2301a2486c17c8f31072216a4018819f0d46032c06690ff091501360038f29088a0e143b583cf00aa01bc3e08f310c2211aa015cdd9027600aa021c0071e52004479383851e4a010c35f8aa9193d012e01f8c9e80871d9c6ec8045007100ee0088f27000e3ca46ec84b3099a30dc0258e34802305e400080110992004c90c800100223cac8b38f25007600b4021403b8992459c276885b0075010e64f83ed002d00ee80781068023132422d855308f60f7490c806d0a260c6c45184ec800f001c0218cd31e59001e0038d6500763a846ec813b00223c940228077193d010e01d8ea1000e35946ec813b00563fe403186eb0d96010a003c41f000d012e8058ab88077012c6b284151e56013402c803b087e013403480111e4a327c55886bd0dd21b040278001049e3cb42aa80eb01da39dc12e806b02b2425a034cdd9018e00ea026c0111e4a013435e8ab1193d013625980111e4a1dac374836f1e4e13240318f2c8097012c259807900d237640008073027239dc02684570992134411e8f2d1c6a097406381610ede113c798404d993e12cc0088f251bb23c9c425808b0d7a1dac3749177012601344a780a280e7327c6ec80111e4a011403980779096465a039c04b1bb20044792804509923cb403e91d100c5012e008804b1ff2212a025c0111bb2012c73b8139193e3c940229196809701a46ec81011c6a031c0ef8f2d02c2012c1b1825d1ff23c9c02684b70edd012e0808e3503be3cb46ec80c700223c94795804b00b33fe4793404b87ce10fc01ec24f096e1bcc3ba91768023376420d8d6500223fe4793840f005604ec09c8ea11cee327c0d6808b0d7a040471a807703be3cb201acdd902ce05b404a8ea0806733c4030402b9e5e00ac78a8c9f010200cc0258dd90106032473b80c71c6a166c01a85a1046608dc0544035809601cc0d68035071a0ff41f0921b095a03d2015cdd90106031c71a808100560164119803d035a00d41c6893b07b900f664f8dd9007a465a019c02b0066021c02ccc9f1bb2020c0638e35019239dc040802b00f216840d68035071a0f841ee921b020219ec02c855902821542043c23300f2000401987cb0185020e6ec803d193e438c92740819e563c948cc8c9e80db486422d81950a8100ae6ec803d193e465c7958c9f23323c9430f81ad0056459c7978ac51e5a493c36686d3210e1e44236854300c618942e88065871a0b0c27640639bb212cc2688cf91c6900ce64f8edd1e2a22040e5401189663764008802b19a613447968e3502c2253c80486c3014d0046008840f1e55004664f80630066004475040339bb204ec019401189663c9c0318dd9007a01843638791087e1af43b583cd002200ec5d49009087e3764000821919ce)) (q (ReplayFast.packedGroup 5 0xff4004400ba22e0002003c87d000500060018319002a22b40058007057600040018319002a0014817887d0112019c7f7820905ad001e81c8002800322b4002800f00060c6400a800d000e004c0168019145a00045384019800a000c18c866b09d2139400a800f000e0aa4009802d080e006432d800d010a007c543801b0039007e18c800f00020c6400a903b001e00b45a0828b19c22c0200ec28b1eb9006e56583c91565006600f80751eb9004e003800306320014042800f002a139427480190026005c00e801b14aa2e6c0a78ba2803b2ec45db814f14b5006e007847f00360a2c00e802717c1007623f88c1158e338481a8afc803729b44608a74802f001400184e500b9004e5918b2b1476009c59e400780060c6400a8fdd000e002e09f800a800f000c18c84e50cd60b3c08380110ca619440034011859e041c15f86a8801b000c02d84952005001600183190009002e81a805e800b000c96485d3114619ac006800b00a60012005c4e900350016001866b2592174c0068005002a004c012800b08be023400192c90ba600341d08011003a22044fd845913f90036005845f000600341288003114619ac00b40118006228c3358011002f13942034011894a000c96485d30cd6005400880050036004c00b401d8016117c001866b002a4b242e980050036004c046819b22e218f427c834880370ae48b88268802f1804005845f0c6d004e817827700bd0046001800b08be0944006400b80061394817800b076240e2005c0032592002c81784e510fa05dc163862b257200542ab8106800b0aec80183910009003e9518a23001e40ec4ef400fa546288c18c808505aa40e40e084e913fe196c00784dd1431003e00789d7056a00544f3833910ee07540ec89cf003a4a0450f400fa54630c4511400d8042005a003c69d07621952000c1e50001001649489028003327c00680051d42001c794806f1bb200040098f25001e12cc00d8f2d088e00a41f68f2f1e561344229855f1c6a11ec063816100221dba014c01b1e5a003c6ec8c9f001a018c80486c30fad006e00784c90019003e0148f2b001a006c1ee839707c6004c0028ea100023cbc2af847b034a003a014c0071e52004c7928383193e0fb404d90288037004c7928c9f001a001c794845308b63cac79683ed156200fc00d86bd0a4a01fa009c00d071a004c25983dd0c4a08e400640139bb2327c027800d000a3a840038f2900de0004798844900523cac009916709a23cb471a8063018e05843759087128e350c04886cb04ba09947918f111e2a0dcc1538233048a1fac6b24013802600341c683dd08b621f403240138052) (q (ReplayFast.packedGroup 1 0x400880068003001400183192592002c2ec8001115a005c81c82bd0ca2005400682d509ca19ac274818d0d323fbc36d8ff50a2a011c19a8827005e) (ReplayFast.packedGroup 0 0x8c45680030632001c0008179002100060018319115a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31598 : (runProg 6 (evenMask 217) (s31598,get4 s31598 0) p31598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h52 h54 h61 h64 h68 h74 h76 h84 h90 h94 h100 h102 h108 h119 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),(R Z5155 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1899 102),Z6405,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7149 u74 74),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z287,(R Z4206 u100 100),Z287,Z287⟩,⟨Z1183,Z5433,Z1183,Z1183⟩,⟨(R u57 Z2089 57),(R Z6787 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7353 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4571,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1390,Z5578,Z1390,Z1390⟩,⟨Z2334,(R (R Z6876 u52 52) u68 68),Z2334,Z2334⟩,⟨Z3469,Z7539,Z3469,Z3469⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4989,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u1 Z1663 1),(R Z5699 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z6992 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,(R (R Z7746 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R Z5188 u84 84),Z1051,Z1051⟩,⟨(R u102 Z1961 102),(R Z6724 u68 68),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2888,Z7181,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),Z4340,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,Z5467,Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R Z6809 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z7413 u28 28),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z632,Z4650,Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),Z5610,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6896 u74 74),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3521,(R Z7587 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z5024,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨(R Z2610 u122 122),(R Z7037 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3719,Z7777,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5249 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z6745 u68 68) u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4404,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5492,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2213 u44 44),(R Z6831 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R (R Z7452 u28 28) u119 119),Z3353,Z3353⟩⟩,⟨⟨Z680,Z4700,Z680,Z680⟩,⟨Z1564,Z5644,Z1564,Z1564⟩,⟨Z2449,Z6925,Z2449,Z2449⟩,⟨Z3589,(R Z7616 u52 52),Z3589,Z3589⟩⟩,⟨⟨Z864,Z5051,Z864,Z864⟩,⟨Z1767,Z5823,Z1767,Z1767⟩,⟨Z2659,(R (R Z7072 u28 28) u74 74),Z2659,Z2659⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4142 u84 84) u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u7 Z1135 7),Z5286,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2035,(R Z6764 u68 68),Z2035,Z2035⟩,⟨(R u57 Z3021 57),(R Z7276 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4478 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5525 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2274 108),(R Z6851 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3412,Z7496,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R Z4925 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z5678 u100 100),Z1614,Z1614⟩,⟨(R Z2504 u128 128),Z6953,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3620,(R Z7694 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z922,(R Z5113 u84 84),Z922,Z922⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2719,(R Z7104 u74 74),Z2719,Z2719⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R Z5166 u84 84),Z976,Z976⟩,⟨Z1908,(R Z6537 u28 28),Z1908,Z1908⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7153 u74 74),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u102 Z293 102),Z4245,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1191,Z5441,Z1191,Z1191⟩,⟨(R u57 Z2097 57),(R (R Z6792 u68 68) u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3105 108),(R (R Z7360 u28 28) u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z599,Z4592,Z599,Z599⟩,⟨(R u90 Z1421 90),Z5584,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2345 u125 125),(R Z6884 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3475,Z7549,Z3475,Z3475⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z4995 u100 100),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u1 Z1675 1),(R Z5705 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z6999 u28 28) u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3689,(R Z7751 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3915,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z5215,Z1070,Z1070⟩,⟨(R u102 Z1966 102),(R (R Z6729 u52 52) u68 68),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7197,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4356,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1230 u84 84),Z5473,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6813 u68 68),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3321,(R Z7421 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z646,Z4662,Z646,Z646⟩,⟨Z1485,Z5619,Z1485,Z1485⟩,⟨Z2408,Z6901,Z2408,Z2408⟩,⟨Z3528,(R Z7591 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),Z5032,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5789,Z1726,Z1726⟩,⟨Z2625,(R Z7050 u74 74),Z2625,Z2625⟩,⟨Z3737,(R Z7810 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4086,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5253 u100 100),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R Z6749 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7249 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4422 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5497,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2220 108),(R (R Z6837 u52 52) u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3372,Z7463,Z3372,Z3372⟩⟩,⟨⟨(R Z702 u94 94),Z4709,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1579 u63 63),(R Z5663 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6935,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3595,Z7636,Z3595,Z3595⟩⟩,⟨⟨Z887,(R Z5063 u84 84),Z887,Z887⟩,⟨Z1773,Z5833,Z1773,Z1773⟩,⟨(R Z2664 u119 119),(R Z7077 u74 74),(R Z2664 u119 119),(R Z2664 u119 119)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5294,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2052 u8 8) u38 38),(R Z6772 u68 68),(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨(R u57 Z3034 57),Z7294,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z509,(R Z4494 u100 100),Z509,Z509⟩,⟨Z1372,(R Z5529 u100 100),Z1372,Z1372⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6860 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3422,(R Z7512 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),(R Z4954 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5683 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6964,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,Z7707,Z3635,Z3635⟩⟩,⟨⟨Z930,(R Z5125 u84 84),Z930,Z930⟩,⟨Z1822,Z5864,Z1822,Z1822⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7111 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5174 u84 84),Z1023,Z1023⟩,⟨(R u102 Z1952 102),(R Z6715 u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2832,(R Z7158 u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z314 7),Z4320,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1200,(R Z5447 u100 100),Z1200,Z1200⟩,⟨(R u121 Z2112 121),(R (R Z6796 u28 28) u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7380,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z615,Z4610,Z615,Z615⟩,⟨Z1427,(R Z5591 u100 100),Z1427,Z1427⟩,⟨(R u126 Z2380 126),(R Z6888 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,(R Z7568 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z797 76),(R Z4999 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1694 65),Z5764,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2590,Z7011,Z2590,Z2590⟩,⟨Z3696,(R (R Z7757 u28 28) u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3939,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,(R Z5223 u100 100),Z1075,Z1075⟩,⟨(R u102 Z1972 102),(R (R Z6733 u68 68) u74 74),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2923,Z7208,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z331 71),Z4364,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1234 u84 84),Z5477,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z6818 u68 68),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3328,Z7436,Z3328,Z3328⟩⟩,⟨⟨Z651,Z4675,Z651,Z651⟩,⟨(R (R Z1496 u94 94) u125 125),Z5628,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2430 127),Z6909,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3545,(R (R Z7596 u28 28) u119 119),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z843 65),Z5038,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1743 102),Z5804,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2635 u52 52),(R (R Z7058 u28 28) u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3750,(R Z7826 u119 119),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4098,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,Z5270,Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z6755 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7265,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4442,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5504,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨(R u108 Z2224 108),(R (R Z6841 u28 28) u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3378,Z7469,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4716,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1588 127),(R Z5668 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2482,Z6939,Z2482,Z2482⟩,⟨Z3610,(R Z7649 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u90 Z899 90),(R Z5071 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1790,Z5840,Z1790,Z1790⟩,⟨Z2697,(R Z7088 u74 74),Z2697,Z2697⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5304,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2058 102),(R Z6779 u68 68),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3048 121),Z7299,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4500 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1379,Z5557,Z1379,Z1379⟩,⟨Z2306,(R Z6864 u68 68),Z2306,Z2306⟩,⟨Z3428,Z7517,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4964,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R Z5688 u100 100),Z1638,Z1638⟩,⟨(R u121 Z2535 121),(R Z6969 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7716 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z940,(R (R Z5133 u84 84) u100 100),Z940,Z940⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6001 u68 68),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7123 u74 74),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,(R Z5180 u84 84),Z1044,Z1044⟩,⟨(R u102 Z1956 102),(R Z6719 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2849 u63 63),(R (R Z7166 u74 74) u119 119),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4331,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R Z5451 u100 100),Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R (R Z6804 u52 52) u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7402,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,Z4631,Z625,Z625⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5595 u100 100),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6892 u74 74),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3506,Z7581,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z801 76),Z5017,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2599,(R Z7020 u52 52),Z2599,Z2599⟩,⟨Z3712,(R (R Z7762 u28 28) u119 119),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3963,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5241,Z1082,Z1082⟩,⟨(R u102 Z1976 102),(R (R Z6740 u68 68) u74 74),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u57 Z2933 57),Z7220,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4394,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5484,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2208,(R Z6823 u68 68),Z2208,Z2208⟩,⟨Z3339,(R Z7444 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z657,Z4695,Z657,Z657⟩,⟨Z1554,Z5636,Z1554,Z1554⟩,⟨(R u127 Z2439 127),Z6920,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3572,(R Z7610 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z5045,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1756 102),Z5812,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2647,(R Z7063 u74 74),Z2647,Z2647⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4116,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),Z5279,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6759 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7270 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z436 u74 74),Z4463,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1355,Z5519,Z1355,Z1355⟩,⟨Z2241,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2241,Z2241⟩,⟨Z3385,(R Z7481 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4915 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1594 127),(R Z5674 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u108 Z2491 108),(R Z6944 u52 52),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3615,(R Z7680 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R u90 Z910 90),(R Z5100 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1805,Z5847,Z1805,Z1805⟩,⟨(R (R Z2715 u84 84) u100 100),(R (R Z7097 u28 28) u74 74),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3803⟩⟩,⟨⟨⟨Z247,(R Z4182 u84 84),Z247,Z247⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2072 102),(R (R Z6783 u28 28) u68 68),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3058 121),Z7325,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4506 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1386,Z5568,Z1386,Z1386⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6869 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R Z7524 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z758,Z4977,Z758,Z758⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5694 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z6985,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3656,(R Z7738 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z958,(R Z5150 u84 84),Z958,Z958⟩,⟨(R Z1893 u38 38),Z6245,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2803 126),(R Z7138 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5159 u84 84),Z969,Z969⟩,⟨(R u102 Z1902 102),(R Z6409 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z2813 126),(R (R Z7150 u52 52) u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4220,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1184,Z5436,Z1184,Z1184⟩,⟨(R u57 Z2091 57),(R Z6788 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7355 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4578,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1391,Z5579,Z1391,Z1391⟩,⟨Z2336,(R (R Z6877 u68 68) u119 119),Z2336,Z2336⟩,⟨Z3470,Z7541,Z3470,Z3470⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4992 u100 100),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u1 Z1666 1),(R Z5700 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R Z6994 u28 28),Z2556,Z2556⟩,⟨Z3666,(R (R Z7747 u28 28) u119 119),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R Z5190 u84 84),Z1054,Z1054⟩,⟨(R u102 Z1962 102),(R Z6725 u68 68),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7183,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4342,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,Z5469,Z1224,Z1224⟩,⟨Z2131,(R Z6810 u68 68),Z2131,Z2131⟩,⟨Z3317,Z7415,Z3317,Z3317⟩⟩,⟨⟨Z635,Z4651,Z635,Z635⟩,⟨(R (R Z1471 u30 30) u61 61),Z5614,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,(R Z6898 u74 74),Z2401,Z2401⟩,⟨Z3524,(R Z7588 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),Z5025,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1714,Z5783,Z1714,Z1714⟩,⟨(R Z2611 u122 122),(R Z7045 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3722,(R Z7780 u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4074 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z5250 u100 100),Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R (R Z6746 u52 52) u68 68) u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7241,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4408,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1276 121),Z5494,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2216 108),(R Z6832 u68 68),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3355,Z7454,Z3355,Z3355⟩⟩,⟨⟨Z687,Z4702,Z687,Z687⟩,⟨Z1574,Z5645,Z1574,Z1574⟩,⟨Z2454,Z6932,Z2454,Z2454⟩,⟨Z3591,(R Z7621 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z868,Z5052,Z868,Z868⟩,⟨Z1768,Z5826,Z1768,Z1768⟩,⟨(R Z2660 u119 119),(R Z7073 u74 74),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3775⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4144 u84 84) u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,(R Z6766 u68 68),Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z7278,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4484 u100 100),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1365 u28 28),(R Z5526 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6856 u68 68),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3413,(R Z7499 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),Z4932,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5680 u100 100),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2507,Z6954,Z2507,Z2507⟩,⟨Z3627,Z7698,Z3627,Z3627⟩⟩,⟨⟨Z924,(R (R Z5115 u84 84) u100 100),Z924,Z924⟩,⟨(R Z1816 u100 100),Z5858,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2735,(R (R Z7105 u52 52) u74 74),Z2735,Z2735⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,(R Z5168 u84 84),Z982,Z982⟩,⟨Z1914,(R Z6549 u28 28),Z1914,Z1914⟩,⟨Z2826,(R Z7155 u74 74),Z2826,Z2826⟩⟩,⟨⟨Z294,Z4246,Z294,Z294⟩,⟨Z1193,(R Z5444 u100 100),Z1193,Z1193⟩,⟨(R u57 Z2099 57),(R Z6793 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u108 Z3107 108),Z7370,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z602,Z4594,Z602,Z602⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5588 u100 100),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2346 u125 125),(R Z6885 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3489,(R Z7550 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z785 76),(R Z4996 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1680,Z5757,Z1680,Z1680⟩,⟨(R Z2585 u54 54),Z7002,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3690,(R (R Z7752 u28 28) u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3923,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,Z5216,Z1072,Z1072⟩,⟨(R u102 Z1968 102),(R (R Z6730 u68 68) u119 119),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2916,(R Z7200 u52 52),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1231 u84 84),Z5474,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6815 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3323,Z7427,Z3323,Z3323⟩⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨Z1487,Z5622,Z1487,Z1487⟩,⟨Z2423,Z6903,Z2423,Z2423⟩,⟨Z3530,(R Z7592 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z825 1),Z5034,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1732,Z5794,Z1732,Z1732⟩,⟨Z2629,(R (R Z7051 u52 52) u74 74),Z2629,Z2629⟩,⟨Z3738,(R Z7815 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5254 u100 100),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z6750 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7250 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4423 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u90 Z1316 90),Z5500,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2221 108),(R (R Z6838 u68 68) u119 119),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3373,Z7465,Z3373,Z3373⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4710,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1580,(R Z5664 u100 100),Z1580,Z1580⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6936 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3596,(R Z7644 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z888 u26 26),(R Z5067 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1779,Z5835,Z1779,Z1779⟩,⟨(R Z2665 u119 119),(R Z7079 u74 74),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2053 u8 8) u38 38),(R Z6773 u68 68),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7295,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z512,(R Z4497 u100 100),Z512,Z512⟩,⟨Z1375,(R Z5530 u100 100),Z1375,Z1375⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z6861 u52 52) u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3424,Z7514,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),Z4959,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5684 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2521 57),Z6965,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,Z7709,Z3642,Z3642⟩⟩,⟨⟨Z932,(R (R Z5128 u84 84) u100 100),Z932,Z932⟩,⟨Z1825,Z5866,Z1825,Z1825⟩,⟨Z2764,(R Z7120 u74 74),Z2764,Z2764⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3868,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,(R Z5175 u84 84),Z1025,Z1025⟩,⟨(R u102 Z1953 102),(R Z6716 u68 68),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2838,(R Z7160 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z315 7),(R Z4321 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u8 8),(R Z5448 u100 100),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u121 Z2115 121),(R Z6797 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),Z7398,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z618,Z4614,Z618,Z618⟩,⟨(R u76 Z1430 76),(R Z5592 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6889 u74 74),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3501,(R Z7576 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z798,(R Z5000 u100 100),Z798,Z798⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2593,(R Z7014 u52 52),Z2593,Z2593⟩,⟨Z3707,(R (R Z7758 u28 28) u119 119),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,Z3943,Z35,Z35⟩,⟨Z1076,Z5233,Z1076,Z1076⟩,⟨(R u102 Z1973 102),(R (R Z6735 u68 68) u74 74),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2925 u119 119) u128 128),Z7210,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4372,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5478,Z1235,Z1235⟩,⟨Z2189,(R (R Z6819 u28 28) u68 68),Z2189,Z2189⟩,⟨Z3333,Z7437,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4676,Z652,Z652⟩,⟨(R (R Z1498 u94 94) u125 125),Z5630,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u127 Z2433 127),Z6910,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3547,Z7605,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1744 102),Z5805,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2637 u52 52),(R Z7059 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3756,(R Z7830 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),Z5273,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6756 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7266,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4451,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5506,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2226,(R (R Z6842 u28 28) u68 68),Z2226,Z2226⟩,⟨Z3380,Z7471,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4722,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1589 127),(R Z5669 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u108 Z2485 108),Z6940,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3611,(R (R Z7650 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5090 u84 84) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1791,Z5841,Z1791,Z1791⟩,⟨Z2703,(R Z7090 u74 74),Z2703,Z2703⟩,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5305,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2059 102),(R Z6780 u68 68),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7300,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z519,(R Z4501 u100 100),Z519,Z519⟩,⟨Z1381,Z5560,Z1381,Z1381⟩,⟨Z2310,(R Z6866 u68 68),Z2310,Z2310⟩,⟨Z3430,(R Z7520 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R Z4967 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5690 u100 100),Z1640,Z1640⟩,⟨(R u121 Z2538 121),Z6975,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3649,(R Z7725 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z942,(R (R Z5134 u84 84) u100 100),Z942,Z942⟩,⟨Z1871,(R Z6029 u74 74),Z1871,Z1871⟩,⟨(R Z2770 u125 125),(R (R Z7126 u52 52) u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨(R u102 Z1957 102),(R Z6720 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2850 u63 63),(R (R Z7170 u52 52) u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4332,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,(R Z5452 u100 100),Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R Z6806 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7404,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,Z4638,Z628,Z628⟩,⟨Z1447,(R Z5596 u100 100),Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R Z6893 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3512,Z7582,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z803 76),Z5018,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1703 65),Z5776,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R Z7029 u52 52),Z2602,Z2602⟩,⟨Z3713,(R (R (R Z7768 u28 28) u52 52) u119 119),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3967,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,Z5244,Z1088,Z1088⟩,⟨Z1977,(R (R Z6741 u68 68) u74 74),Z1977,Z1977⟩,⟨(R u57 Z2936 57),Z7222,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4396,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5486,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2209,(R Z6824 u68 68),Z2209,Z2209⟩,⟨Z3341,(R Z7445 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z663,Z4696,Z663,Z663⟩,⟨Z1555,Z5638,Z1555,Z1555⟩,⟨(R u127 Z2441 127),(R Z6922 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3574,(R Z7611 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),Z5047,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1757 102),Z5814,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2648,(R Z7065 u74 74),Z2648,Z2648⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),Z5282,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6761 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7272,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z447,Z4464,Z447,Z447⟩,⟨Z1358,(R Z5522 u100 100),Z1358,Z1358⟩,⟨(R u108 Z2269 108),(R (R (R Z6847 u28 28) u68 68) u119 119),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3386,Z7490,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4916 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1595 127),(R Z5675 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u108 Z2493 108),Z6946,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3616,(R Z7689 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5103 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1808,Z5848,Z1808,Z1808⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7099 u74 74),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3805⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4184 u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u71 Z1169 71),(R Z5419 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),(R Z6784 u68 68),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z3059 121),Z7332,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z531,(R Z4508 u100 100),Z531,Z531⟩,⟨Z1387,Z5570,Z1387,Z1387⟩,⟨Z2325,(R (R Z6872 u52 52) u68 68),Z2325,Z2325⟩,⟨Z3446,(R Z7526 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z761,(R Z4979 u100 100),Z761,Z761⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5695 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6987,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R Z7741 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R Z964 u84 84),(R Z5151 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u38 38),Z6281,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7145 u74 74),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,(R Z5163 u84 84),Z971,Z971⟩,⟨(R u102 Z1903 102),Z6497,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7151 u74 74) u119 119),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4222,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1187,Z5437,Z1187,Z1187⟩,⟨(R u57 Z2093 57),(R Z6790 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7357 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4584,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1392,Z5581,Z1392,Z1392⟩,⟨(R Z2342 u125 125),(R (R Z6881 u52 52) u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3471,Z7546,Z3471,Z3471⟩⟩,⟨⟨(R Z782 u8 8),(R Z4993 u100 100),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u1 Z1672 1),(R Z5702 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z6996 u28 28),Z2560,Z2560⟩,⟨Z3668,(R Z7748 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3899,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R Z5210 u100 100),Z1058,Z1058⟩,⟨(R u102 Z1963 102),(R Z6726 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7194,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4344,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,Z5470,Z1228,Z1228⟩,⟨Z2136,(R Z6811 u68 68),Z2136,Z2136⟩,⟨Z3318,Z7416,Z3318,Z3318⟩⟩,⟨⟨Z641,Z4654,Z641,Z641⟩,⟨(R (R Z1472 u30 30) u61 61),Z5615,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,(R (R Z6899 u52 52) u74 74),Z2402,Z2402⟩,⟨Z3525,(R Z7589 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z819 1),Z5026,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1715,Z5784,Z1715,Z1715⟩,⟨(R Z2612 u122 122),(R Z7046 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3733,Z7800,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4076 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5251 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R (R (R Z6747 u68 68) u74 74) u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),Z7243,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,Z4412,Z387,Z387⟩,⟨(R u121 Z1277 121),Z5495,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),(R Z6833 u68 68),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3357,(R Z7459 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4703,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1577 u63 63),Z5648,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2463,Z6933,Z2463,Z2463⟩,⟨Z3593,(R Z7625 u52 52),Z3593,Z3593⟩⟩,⟨⟨Z871,Z5054,Z871,Z871⟩,⟨Z1770,Z5830,Z1770,Z1770⟩,⟨(R Z2661 u119 119),(R Z7074 u74 74),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4150 u84 84),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u7 Z1139 7),Z5290,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2038,(R (R Z6769 u28 28) u68 68),Z2038,Z2038⟩,⟨(R u57 Z3032 57),(R Z7285 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,(R Z4486 u100 100),Z493,Z493⟩,⟨Z1368,(R Z5527 u100 100),Z1368,Z1368⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6857 u68 68),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3415,Z7504,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),Z4933,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5681 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7705,Z3632,Z3632⟩⟩,⟨⟨Z926,(R Z5121 u84 84),Z926,Z926⟩,⟨Z1817,Z5860,Z1817,Z1817⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7106 u74 74) u119 119),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5170 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1923,(R (R Z6713 u68 68) u74 74),Z1923,Z1923⟩,⟨Z2828,(R (R Z7156 u52 52) u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z308 7),Z4248,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1195,(R Z5445 u100 100),Z1195,Z1195⟩,⟨(R u57 Z2100 57),(R Z6794 u68 68),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u108 Z3117 108),Z7372,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z605,Z4596,Z605,Z605⟩,⟨(R u90 Z1424 90),(R Z5589 u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u125 125),(R Z6886 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,(R Z7559 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u76 Z795 76),(R Z4997 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1689 65),Z5758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7006,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3691,(R (R Z7753 u28 28) u119 119),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3927 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,Z5219,Z1073,Z1073⟩,⟨(R u102 Z1969 102),(R (R Z6731 u68 68) u74 74),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2917,Z7203,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z329 71),Z4360,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,Z5475,Z1232,Z1232⟩,⟨(R u108 Z2164 108),(R (R Z6816 u52 52) u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3326,(R Z7432 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z649,Z4668,Z649,Z649⟩,⟨Z1490,Z5623,Z1490,Z1490⟩,⟨(R Z2425 u63 63),Z6905,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3531,(R Z7594 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z827 1),Z5036,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1734 u38 38),Z5798,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,(R Z7055 u74 74),Z2632,Z2632⟩,⟨Z3739,(R (R Z7817 u52 52) u119 119),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,⟨Z1115,(R Z5255 u100 100),Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R Z6751 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7252 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4424 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5501,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2222 108),(R (R Z6839 u28 28) u68 68),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3375,(R Z7466 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4711,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u127 Z1583 127),(R Z5666 u100 100),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6937,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3606,(R Z7645 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u90 Z895 90),(R Z5069 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1787,Z5838,Z1787,Z1787⟩,⟨Z2693,(R Z7082 u74 74),Z2693,Z2693⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2054 u8 8) u38 38),(R Z6774 u68 68),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u121 Z3046 121),(R Z7297 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4498 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1376,Z5549,Z1376,Z1376⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6862 u68 68) u119 119),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3425,Z7515,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4960,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5685 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6966,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3644,Z7713,Z3644,Z3644⟩⟩,⟨⟨Z935,(R (R Z5129 u84 84) u100 100),Z935,Z935⟩,⟨Z1831,Z5869,Z1831,Z1831⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z7121 u74 74),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1028,(R Z5176 u84 84),Z1028,Z1028⟩,⟨(R u102 Z1954 102),(R Z6717 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2847 u63 63),(R Z7164 u74 74),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4322 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u8 8),(R Z5449 u100 100),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u121 Z2117 121),(R Z6799 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7399,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z620,Z4616,Z620,Z620⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5593 u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u126 Z2384 126),(R Z6890 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,(R Z7578 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z799,Z5014,Z799,Z799⟩,⟨(R u65 Z1698 65),Z5770,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z7017,Z2596,Z2596⟩,⟨Z3708,(R Z7760 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5235 u100 100),Z1077,Z1077⟩,⟨(R u102 Z1974 102),(R (R Z6737 u68 68) u74 74),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z7217 u28 28),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4374 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5479,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R Z6821 u68 68),Z2202,Z2202⟩,⟨Z3335,Z7439,Z3335,Z3335⟩⟩,⟨⟨Z653,Z4682,Z653,Z653⟩,⟨(R Z1499 u125 125),Z5632,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2435 127),Z6912,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3548,Z7607,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5809,Z1746,Z1746⟩,⟨Z2642,(R Z7060 u74 74),Z2642,Z2642⟩,⟨Z3757,(R Z7835 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4103,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),Z5274,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6757 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7267,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4461,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5509 u100 100),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2232,(R (R Z6843 u28 28) u68 68),Z2232,Z2232⟩,⟨Z3382,(R Z7472 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4724,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1591,(R Z5670 u100 100),Z1591,Z1591⟩,⟨(R u108 Z2487 108),Z6941,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3613,Z7668,Z3613,Z3613⟩⟩,⟨⟨(R u90 Z908 90),(R Z5092 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1802,Z5843,Z1802,Z1802⟩,⟨(R Z2713 u100 100),(R Z7092 u74 74),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4178 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5307,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z2070 102),(R Z6781 u68 68),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7305 u52 52),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4502 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,Z5564,Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6867 u52 52) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,(R Z7522 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z749 71),Z4972,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R Z5691 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2541 121),Z6976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,(R Z7734 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z943,(R (R Z5135 u84 84) u100 100),Z943,Z943⟩,⟨Z1883,Z6049,Z1883,Z1883⟩,⟨(R (R Z2771 u119 119) u125 125),(R (R Z7130 u28 28) u74 74),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R Z5185 u84 84),Z1047,Z1047⟩,⟨(R u102 Z1959 102),(R (R Z6721 u28 28) u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2851 u63 63),Z7173,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,Z5465,Z1217,Z1217⟩,⟨(R u121 Z2125 121),(R Z6807 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7406,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z629,Z4644,Z629,Z629⟩,⟨Z1461,Z5608,Z1461,Z1461⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6894 u74 74),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3517,Z7583,Z3517,Z3517⟩⟩,⟨⟨Z808,Z5019,Z808,Z808⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u122 122),(R Z7030 u119 119),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3716,Z7769,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4050 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5245,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R Z6742 u68 68) u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),Z7227,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4400,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5488,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2210 u44 44),(R (R Z6829 u28 28) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,(R Z7446 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4698,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1556,Z5640,Z1556,Z1556⟩,⟨(R u127 Z2444 127),Z6923,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3575,Z7613,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),Z5048,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5819,Z1758,Z1758⟩,⟨Z2649,(R Z7069 u74 74),Z2649,Z2649⟩,Z3761⟩⟩,⟨⟨⟨Z157,(R Z4131 u84 84),Z157,Z157⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨(R Z2024 u119 119),(R (R Z6762 u52 52) u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3018,Z7273,Z3018,Z3018⟩⟩,⟨⟨Z458,(R Z4474 u100 100),Z458,Z458⟩,⟨Z1361,(R Z5523 u100 100),Z1361,Z1361⟩,⟨(R u108 Z2271 108),(R Z6848 u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R Z4917 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,(R Z5676 u100 100),Z1600,Z1600⟩,⟨Z2495,Z6948,Z2495,Z2495⟩,⟨Z3617,(R Z7690 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z917,(R Z5109 u84 84),Z917,Z917⟩,⟨(R Z1813 u100 100),Z5850,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7100 u74 74),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4196,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u71 Z1172 71),Z5429,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6785 u68 68),Z2083,Z2083⟩,⟨(R u121 Z3060 121),(R Z7333 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z545,Z4556,Z545,Z545⟩,⟨Z1388,Z5574,Z1388,Z1388⟩,⟨Z2330,(R (R Z6873 u68 68) u119 119),Z2330,Z2330⟩,⟨Z3451,(R (R Z7529 u28 28) u52 52),Z3451,Z3451⟩⟩,⟨⟨Z768,Z4985,Z768,Z768⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5696 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6989,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7743 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R Z966 u84 84),(R Z5153 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1895 u38 38),Z6305,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 Z2807 126),(R Z7146 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,(R Z5165 u84 84),Z973,Z973⟩,⟨(R u102 Z1905 102),(R Z6525 u52 52),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2816 126),(R Z7152 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4235,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1189,Z5440,Z1189,Z1189⟩,⟨(R u57 Z2095 57),(R (R Z6791 u52 52) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7359 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u74 74) 76),Z4590,(R u76 (R (R Z593 u68 68) u74 74) 76),(R u76 (R (R Z593 u68 68) u74 74) 76)⟩,⟨Z1393,Z5582,Z1393,Z1393⟩,⟨(R Z2344 u125 125),(R (R (R Z6883 u52 52) u68 68) u119 119),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3472,Z7547,Z3472,Z3472⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4994 u100 100),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u1 Z1674 1),(R Z5703 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6998 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3670,(R Z7749 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3903 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z5212,Z1067,Z1067⟩,⟨(R u102 Z1965 102),(R Z6728 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7195,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4352,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),Z5471,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2145,(R Z6812 u68 68),Z2145,Z2145⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩,⟨⟨Z644,Z4655,Z644,Z644⟩,⟨Z1484,Z5617,Z1484,Z1484⟩,⟨Z2406,(R (R Z6900 u74 74) u119 119),Z2406,Z2406⟩,⟨Z3527,(R Z7590 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z821 1),Z5027,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1720,Z5786,Z1720,Z1720⟩,⟨Z2613,(R Z7048 u74 74),Z2613,Z2613⟩,⟨Z3735,(R Z7801 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,(R Z5252 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R Z6748 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7246 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z5496,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2219 108),(R Z6834 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,Z7461,Z3359,Z3359⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4704,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1578 u63 63),Z5650,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6934,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3594,(R Z7630 u52 52),Z3594,Z3594⟩⟩,⟨⟨Z877,(R (R Z5061 u84 84) u100 100),Z877,Z877⟩,⟨Z1771,Z5832,Z1771,Z1771⟩,⟨Z2663,(R Z7075 u74 74),Z2663,Z2663⟩,Z3778⟩⟩,⟨⟨⟨Z194,(R Z4154 u84 84),Z194,Z194⟩,⟨(R u7 Z1141 7),Z5292,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z6771 u68 68),Z2047,Z2047⟩,⟨(R u57 Z3033 57),Z7293,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z506,(R Z4490 u100 100),Z506,Z506⟩,⟨Z1369,(R Z5528 u100 100),Z1369,Z1369⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6858 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3417,Z7506,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5682 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6963,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,Z7706,Z3633,Z3633⟩⟩,⟨⟨Z928,(R Z5124 u84 84),Z928,Z928⟩,⟨Z1819,Z5863,Z1819,Z1819⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7110 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5172 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u102 Z1951 102),(R Z6714 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2829,(R (R Z7157 u74 74) u119 119),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z309 7),Z4316,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R Z5446 u100 100),Z1197,Z1197⟩,⟨(R u57 Z2102 57),(R Z6795 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7378,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z609,Z4603,Z609,Z609⟩,⟨(R u76 Z1426 76),(R Z5590 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2377 126),(R Z6887 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,Z7567,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z796 76),(R Z4998 u100 100),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2589,Z7009,Z2589,Z2589⟩,⟨Z3694,(R Z7754 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3935,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z5220,Z1074,Z1074⟩,⟨(R u102 Z1971 102),(R (R Z6732 u68 68) u74 74),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2920,Z7204,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z330 71),Z4361,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1233 u84 84),Z5476,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 Z2173 108),(R (R Z6817 u68 68) u119 119),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3327,(R Z7434 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z650,Z4674,Z650,Z650⟩,⟨(R (R Z1495 u94 94) u125 125),Z5626,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2426 u63 63),Z6906,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3534,(R (R Z7595 u28 28) u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z840 65),Z5037,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u38 38),Z5800,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2633,(R Z7056 u74 74),Z2633,Z2633⟩,⟨Z3741,(R Z7825 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5256 u100 100),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R (R Z6754 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4438,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5503,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u108 Z2223 108),(R (R Z6840 u28 28) u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3376,(R Z7467 u119 119),Z3376,Z3376⟩⟩,⟨⟨Z705,Z4714,Z705,Z705⟩,⟨(R u127 Z1586 127),(R Z5667 u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u108 Z2481 108),Z6938,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3609,(R Z7647 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z897,(R Z5070 u84 84),Z897,Z897⟩,⟨Z1788,Z5839,Z1788,Z1788⟩,⟨Z2694,(R Z7084 u74 74),Z2694,Z2694⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4171 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2055 u8 8),(R (R Z6777 u52 52) u68 68),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u121 Z3047 121),Z7298,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4499 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,Z5553,Z1378,Z1378⟩,⟨Z2295,(R Z6863 u68 68),Z2295,Z2295⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z4962,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,(R Z5687 u100 100),Z1637,Z1637⟩,⟨(R u57 Z2524 57),Z6968,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3645,Z7715,Z3645,Z3645⟩⟩,⟨⟨Z938,(R (R Z5130 u84 84) u100 100),Z938,Z938⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5957 u68 68) u74 74),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z7122 u74 74),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R Z5178 u84 84),Z1032,Z1032⟩,⟨(R u102 Z1955 102),(R Z6718 u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2848,(R (R Z7165 u52 52) u74 74),Z2848,Z2848⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4329,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R Z1207 u8 8),(R Z5450 u100 100),(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u121 Z2119 121),(R Z6800 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 Z3256 127),Z7400,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z621,Z4630,Z621,Z621⟩,⟨(R u90 Z1433 90),(R Z5594 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 Z2386 126),(R (R Z6891 u28 28) u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z7580,Z3505,Z3505⟩⟩,⟨⟨Z800,Z5016,Z800,Z800⟩,⟨(R u65 Z1700 65),Z5771,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2598,Z7019,Z2598,Z2598⟩,⟨Z3710,(R (R Z7761 u28 28) u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5237,Z1079,Z1079⟩,⟨(R u102 Z1975 102),(R (R (R Z6738 u28 28) u68 68) u74 74),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2928 u119 119) u128 128),Z7219,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4376 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),Z5482,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,(R Z6822 u68 68),Z2207,Z2207⟩,⟨Z3337,(R Z7442 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z654,Z4688,Z654,Z654⟩,⟨Z1553,Z5634,Z1553,Z1553⟩,⟨(R u127 Z2437 127),Z6919,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3550,Z7609,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z849 65),Z5044,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1755 102),Z5811,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2643,(R Z7061 u74 74),Z2643,Z2643⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4114,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),Z5275,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),(R Z6758 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7269,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5515,Z1341,Z1341⟩,⟨Z2233,(R (R Z6845 u28 28) u68 68),Z2233,Z2233⟩,⟨Z3384,Z7474,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4909 u84 84) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1592 127),(R Z5672 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2489,Z6943,Z2489,Z2489⟩,⟨Z3614,(R Z7672 u119 119),Z3614,Z3614⟩⟩,⟨⟨Z909,(R Z5099 u84 84),Z909,Z909⟩,⟨Z1803,Z5845,Z1803,Z1803⟩,⟨(R Z2714 u84 84),(R Z7096 u74 74),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5308,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2071 102),(R Z6782 u68 68),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7322 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4503 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1385,Z5566,Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6868 u68 68) u119 119),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,(R Z7523 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),Z4973,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),(R Z5693 u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2542 121),Z6984,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3653,(R Z7736 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z956,(R (R Z5136 u84 84) u100 100),Z956,Z956⟩,⟨Z1888,Z6073,Z1888,Z1888⟩,⟨(R u126 Z2800 126),(R (R Z7132 u28 28) u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R Z5187 u84 84),Z1049,Z1049⟩,⟨(R u102 Z1960 102),(R Z6723 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2878,Z7180,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),Z4336,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z5466,Z1222,Z1222⟩,⟨(R u121 Z2126 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7412,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z631,Z4649,Z631,Z631⟩,⟨(R (R Z1469 u30 30) u61 61),Z5609,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6895 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,(R Z7586 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z811,Z5022,Z811,Z811⟩,⟨Z1706,Z5780,Z1706,Z1706⟩,⟨(R Z2608 u122 122),(R Z7034 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3718,Z7773,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5248 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z6743 u68 68) u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7238 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4403,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5490,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2212 u44 44),(R Z6830 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R Z7448 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4699,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1559,Z5641,Z1559,Z1559⟩,⟨(R u127 Z2446 127),Z6924,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3579,Z7615,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1762 u100 100),Z5821,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,(R Z7070 u74 74),Z2655,Z2655⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z4136 u84 84),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u7 Z1132 7),Z5285,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z6763 u68 68) u119 119),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7275,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4476 u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1363 u28 28),(R Z5524 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6850 u68 68),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4919 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,(R Z5677 u100 100),Z1606,Z1606⟩,⟨(R u108 Z2498 108),Z6952,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3619,(R Z7692 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z919,(R Z5112 u84 84),Z919,Z919⟩,⟨(R Z1814 u100 100),Z5855,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7102 u74 74),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4200,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1182,(R Z5431 u100 100),Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z6786 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,(R Z7351 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z578 76),Z4570,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1389,Z5575,Z1389,Z1389⟩,⟨Z2332,(R Z6875 u68 68),Z2332,Z2332⟩,⟨Z3458,Z7532,Z3458,Z3458⟩⟩,⟨⟨Z774,Z4986,Z774,Z774⟩,⟨Z1659,(R Z5698 u100 100),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z6990 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R Z7745 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R Z967 u84 84),(R Z5154 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z6321,Z1897,Z1897⟩,⟨(R u126 Z2809 126),(R Z7147 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31598 ok31598)
