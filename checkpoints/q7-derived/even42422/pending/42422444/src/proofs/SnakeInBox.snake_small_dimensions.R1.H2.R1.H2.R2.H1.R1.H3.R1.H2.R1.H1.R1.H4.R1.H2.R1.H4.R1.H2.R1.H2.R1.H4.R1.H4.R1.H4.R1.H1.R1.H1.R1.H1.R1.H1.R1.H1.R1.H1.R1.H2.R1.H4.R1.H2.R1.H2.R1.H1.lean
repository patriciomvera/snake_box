import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s12225 : Store4 := (node (node (node (node (node (lf 1161964990027153412) (lf 14295867589) (lf 3309861) (lf 1161964990027153412)) (node (lf 116558232961156) (lf 14698569875) (lf 3506559) (lf 116558232961156)) (node (lf 6778298373) (lf 123710025179345) (lf 2031736) (lf 6778298373)) (node (lf 16644571321) (lf 2023635) (lf 139654620758136) (lf 16644571321))) (node (node (lf 13221666949) (lf 14564237449) (lf 3359035) (lf 13221666949)) (node (lf 119857237680274) (lf 8120967257) (lf 102265050841116) (lf 119857237680274)) (node (lf 11745468587) (lf 57731139018789) (lf 119858310889516) (lf 11745468587)) (node (lf 12953559213) (lf 9445854497302812229816) (lf 855785093397463048) (lf 12953559213))) (node (node (lf 1216014783430770704) (lf 112713566560397) (lf 3359067) (lf 1216014783430770704)) (node (lf 846764701413228692) (lf 122610245066907) (lf 126455380754476) (lf 846764701413228692)) (node (lf 846771849111306380) (lf 136904835916005) (lf 126456320278586) (lf 846771849111306380)) (node (lf 139650863194286) (lf 141304358887615) (lf 972878685319921696) (lf 139650863194286))) (node (node (lf 14027071633) (lf 14027448525) (lf 3424633) (lf 14027071633)) (node (lf 123708011454621) (lf 1826911) (lf 125358016593996) (lf 123708011454621)) (node (lf 1450033) (lf 13503584176538181550126) (lf 119860995244116) (lf 1450033)) (node (lf 9445602264933595545776) (lf 3318163) (lf 1044957171689521246) (lf 9445602264933595545776)))) (node (node (node (lf 1335443) (lf 125908377247941) (lf 3178801) (lf 1335443)) (node (lf 5972860937) (lf 119311307530437) (lf 105563585773596) (lf 5972860937)) (node (lf 94569074278532) (lf 1153045214564843680) (lf 8264979109117012951084) (lf 94569074278532)) (node (lf 1414197357364863018) (lf 1728691) (lf 118759604838488) (lf 1414197357364863018))) (node (node (lf 9887652997286160605188) (lf 972891882010476680) (lf 3408193) (lf 9887652997286160605188)) (node (lf 18143888236565) (lf 6510288981) (lf 116558702215196) (lf 18143888236565)) (node (lf 12550791339) (lf 1099005867797004452) (lf 125355869110316) (lf 12550791339)) (node (lf 4362592315) (lf 1007725) (lf 12349243412) (lf 4362592315))) (node (node (lf 13825851536) (lf 114362968211596) (lf 3318163) (lf 13825851536)) (node (lf 4228128799) (lf 122060489179290) (lf 116560715481146) (lf 4228128799)) (node (lf 3154468903) (lf 16040878283) (lf 139650862661696) (lf 3154468903)) (node (lf 175926223028272) (lf 1153061708850118846) (lf 1044936279626416164) (lf 175926223028272))) (node (node (lf 14161191059) (lf 14027432081) (lf 3187075) (lf 14161191059)) (node (lf 2885984291) (lf 8523604059) (lf 123159530176596) (lf 2885984291)) (node (lf 106114751766673) (lf 17114718415) (lf 125358553464916) (lf 106114751766673)) (node (lf 9445602263833815416992) (lf 3383707) (lf 9445602263833815416992) (lf 9445602263833815416992)))) (node (node (node (lf 2483101701) (lf 1630279) (lf 3391797) (lf 2483101701)) (node (lf 50031738724379) (lf 9002984002601856041108) (lf 123155772080156) (lf 50031738724379)) (node (lf 125355869642884) (lf 1876195) (lf 8043699245025388494892) (lf 125355869642884)) (node (lf 105015911211163) (lf 2007253) (lf 84671522357256) (lf 105015911211163))) (node (node (lf 112711552868493) (lf 13893214411) (lf 3391829) (lf 112711552868493)) (node (lf 10478164982626875817996) (lf 136904298930389) (lf 126454307012636) (lf 10478164982626875817996)) (node (lf 26941055131685) (lf 131407277777063) (lf 8043699252721969889338) (lf 26941055131685)) (node (lf 8523358271) (lf 2105533) (lf 12349341728) (lf 8523358271))) (node (node (lf 3288604689) (lf 14966989007) (lf 3391845) (lf 3288604689)) (node (lf 4362346525) (lf 6241869901) (lf 116561118134336) (lf 4362346525)) (node (lf 12819243183) (lf 15973761194) (lf 9150539935839179931724) (lf 12819243183)) (node (lf 106115691421857) (lf 17249067233) (lf 1044936279760633894) (lf 106115691421857))) (node (node (lf 1946329107) (lf 1728595) (lf 3416479) (lf 1946329107)) (node (lf 11476967587) (lf 140202699612367) (lf 123159932829786) (lf 11476967587)) (node (lf 12550824083) (lf 1007699) (lf 9150593986731289870426) (lf 12550824083)) (node (lf 14161633475) (lf 3260685) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 13221568645) (lf 14564335815) (lf 3359031) (lf 13221568645)) (node (lf 120407060603027) (lf 188022797303890) (lf 7527046286976412385308) (lf 120407060603027)) (node (lf 15436464295) (lf 1876069) (lf 116559775957036) (lf 15436464295)) (node (lf 846779546229620890) (lf 206716307046488) (lf 96766150443016) (lf 846779546229620890))) (node (node (lf 774704907479523460) (lf 14698504387) (lf 3408215) (lf 774704907479523460)) (node (lf 86322065875085) (lf 104576584825608357357961290) (lf 112161729380396) (lf 86322065875085)) (node (lf 95119232770189) (lf 9076843046387410583718) (lf 119859250413626) (lf 95119232770189)) (node (lf 140200686117039) (lf 1720444884832075870) (lf 12752191550) (lf 140200686117039))) (node (node (lf 14026940557) (lf 16040714443) (lf 3359091) (lf 14026940557)) (node (lf 6510092321) (lf 6510321693) (lf 139650862661696) (lf 6510092321)) (node (lf 16040452267) (lf 7315693613) (lf 123158993305676) (lf 16040452267)) (node (lf 141300197744817) (lf 17248821441) (lf 972881985465417790) (lf 141300197744817))) (node (node (lf 5704491029) (lf 14698586323) (lf 3359103) (lf 5704491029)) (node (lf 8338730055520019054755) (lf 139652943790286) (lf 1835104) (lf 8338730055520019054755)) (node (lf 20669825044) (lf 2007267) (lf 125359358771296) (lf 20669825044)) (node (lf 55531042086981) (lf 3277083) (lf 55531042086981) (lf 55531042086981))))) (node (node (node (node (lf 1204357) (lf 13758931077) (lf 3309863) (lf 1204357)) (node (lf 116558702747780) (lf 12544200349672429731908) (lf 3539327) (lf 116558702747780)) (node (lf 10773348923200854310916) (lf 123710025179297) (lf 2080894) (lf 10773348923200854310916)) (node (lf 16644571321) (lf 2023603) (lf 16443179131) (lf 16644571321))) (node (node (lf 13221798021) (lf 15637979273) (lf 3391803) (lf 13221798021)) (node (lf 119859250954395) (lf 794713) (lf 9371783744745506291740) (lf 119859250954395)) (node (lf 11611234467) (lf 59930162274341) (lf 9371927868729675431980) (lf 11611234467)) (node (lf 12953559197) (lf 1040507) (lf 972878683709308936) (lf 12953559197))) (node (node (lf 1433745) (lf 114362968260804) (lf 3391835) (lf 1433745)) (node (lf 846764701413228684) (lf 122610245001371) (lf 1409068) (lf 846764701413228684)) (node (lf 846773498580074636) (lf 15638257893) (lf 139650460008506) (lf 846773498580074636)) (node (lf 139650796044462) (lf 140204310257855) (lf 1044936279357980704) (lf 139650796044462))) (node (node (lf 14027202705) (lf 123709085573325) (lf 3449251) (lf 14027202705)) (node (lf 123708011454609) (lf 6510338139) (lf 1671244) (lf 123708011454609)) (node (lf 11215908654132681342992) (lf 17114718439) (lf 9150566961834990714964) (lf 11215908654132681342992)) (node (lf 9445602264933595545760) (lf 3449251) (lf 1071984267011932264) (lf 9445602264933595545760)))) (node (node (node (lf 1597587) (lf 117111747289221) (lf 3211569) (lf 1597587)) (node (lf 5972959241) (lf 119311307415701) (lf 112160655638556) (lf 5972959241)) (node (lf 125355869642914) (lf 1153045214162190496) (lf 102266124582956) (lf 125355869642914)) (node (lf 1414197357364863002) (lf 1108019663920054450) (lf 127555697860712) (lf 1414197357364863002))) (node (node (lf 112709673787525) (lf 1044953874766004360) (lf 3440961) (lf 112709673787525)) (node (lf 18143888236557) (lf 8120901717) (lf 119857237147676) (lf 18143888236557)) (node (lf 12550758563) (lf 1099004218327990436) (lf 126455380754476) (lf 12550758563)) (node (lf 69823350956091) (lf 1007709) (lf 118757188632596) (lf 69823350956091))) (node (node (lf 2214731789) (lf 1695823) (lf 3440993) (lf 2214731789)) (node (lf 6375612447) (lf 120410617757850) (lf 125356808634426) (lf 6375612447)) (node (lf 7449468967) (lf 16040681643) (lf 8043735291414593568844) (lf 7449468967)) (node (lf 175926223028256) (lf 1153061708849987774) (lf 8191237164420267802660) (lf 175926223028256))) (node (node (lf 12013756563) (lf 123709085556881) (lf 3219847) (lf 12013756563)) (node (lf 6644080675) (lf 123710025195727) (lf 125358553464916) (lf 6644080675)) (node (lf 97318457409680) (lf 17114718383) (lf 126458065109076) (lf 97318457409680)) (node (lf 6644392003) (lf 3260681) (lf 6644392003) (lf 6644392003)))) (node (node (node (lf 2483134469) (lf 13893165251) (lf 3424565) (lf 2483134469)) (node (lf 10404224882845128286226) (lf 1098995421161226388) (lf 125354795368476) (lf 10404224882845128286226)) (node (lf 1368103) (lf 1892579) (lf 112161729380396) (lf 1368103)) (node (lf 855787295844221098) (lf 17114800375) (lf 87970057289736) (lf 855787295844221098))) (node (node (lf 112710479093893) (lf 13758980291) (lf 3490133) (lf 112710479093893)) (node (lf 10478164980977407000588) (lf 16711885013) (lf 139648446742556) (lf 10478164980977407000588)) (node (lf 24741897609229) (lf 9076870068535266394310) (lf 8043735281518988918842) (lf 24741897609229)) (node (lf 8523341883) (lf 17181868220) (lf 118757993938976) (lf 8523341883))) (node (node (lf 5436088337) (lf 16040730831) (lf 3211631) (lf 5436088337)) (node (lf 6509830173) (lf 6241869853) (lf 125357211287616) (lf 6509830173)) (node (lf 16040468655) (lf 15973564586) (lf 8265123241897275113548) (lf 16040468655)) (node (lf 106115691389105) (lf 17249067201) (lf 972878685991010346) (lf 106115691389105))) (node (node (lf 237589) (lf 696403) (lf 3441021) (lf 237589)) (node (lf 12013838499) (lf 123160269373646) (lf 1785946) (lf 12013838499)) (node (lf 2523172) (lf 811091) (lf 126458467762266) (lf 2523172)) (node (lf 8338874188302428700867) (lf 3162383) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 10000375941) (lf 15638077637) (lf 3408183) (lf 10000375941)) (node (lf 120409073885339) (lf 1777753) (lf 8043555121041219354652) (lf 120409073885339)) (node (lf 1400875) (lf 59930162520101) (lf 9150539918246993887276) (lf 1400875)) (node (lf 12953559227) (lf 25233924200) (lf 12349145096) (lf 12953559227))) (node (node (lf 918820095555379332) (lf 981897982156300482) (lf 3424599) (lf 918820095555379332)) (node (lf 103914386186389) (lf 104576584825608357357961242) (lf 116559775957036) (lf 103914386186389)) (node (lf 97318390243469) (lf 9076870068535266164902) (lf 9371927876426256826426) (lf 97318390243469)) (node (lf 140200551866543) (lf 1720444884832075838) (lf 14497022040) (lf 140200551866543))) (node (node (lf 10805715081) (lf 14966972615) (lf 3391859) (lf 10805715081)) (node (lf 87046201075363972919820304) (lf 6241820749) (lf 116561923440716) (lf 87046201075363972919820304)) (node (lf 12819226791) (lf 7315497005) (lf 9150593979034708475980) (lf 12819226791)) (node (lf 141300197744801) (lf 1157564758855778496) (lf 1044943977549987910) (lf 141300197744801))) (node (node (lf 117108525670533) (lf 14295916739) (lf 3383707) (lf 117108525670533)) (node (lf 1351717) (lf 1843297) (lf 1867876) (lf 1351717)) (node (lf 20804255782) (lf 2007251) (lf 126458870415456) (lf 20804255782)) (node (lf 15369543875) (lf 3391773) (lf 15369543875) (lf 15369543875))))) (node (node (node (node (lf 1335429) (lf 15369674949) (lf 3195179) (lf 1335429)) (node (lf 2214764553) (lf 12544200349672429731860) (lf 94568469331996) (lf 2214764553)) (node (lf 125905692565667) (lf 1153045214564909264) (lf 7822257251347178405932) (lf 125905692565667)) (node (lf 2031801) (lf 1859795) (lf 134705744666728) (lf 2031801))) (node (node (lf 145136608681988) (lf 15638143185) (lf 3440955) (lf 145136608681988)) (node (lf 119859250946194) (lf 991321) (lf 105563585773596) (lf 119859250946194)) (node (lf 12550774955) (lf 13134568226422340206660) (lf 123156845821996) (lf 12550774955)) (node (lf 12684992669) (lf 1007707) (lf 1044936278015803404) (lf 12684992669))) (node (node (lf 1695889) (lf 114362968260748) (lf 3440987) (lf 1695889)) (node (lf 846763051944411276) (lf 122060489244874) (lf 139649520484396) (lf 846763051944411276)) (node (lf 3288719403) (lf 16712016101) (lf 119859653066816) (lf 3288719403)) (node (lf 1581121) (lf 140203773386943) (lf 855785095276511268) (lf 1581121))) (node (node (lf 1812111379) (lf 15101206735) (lf 3506553) (lf 1812111379)) (node (lf 105563922071696) (lf 69825498701915) (lf 139651667968076) (lf 105563922071696)) (node (lf 1369121227842879504) (lf 16040911055) (lf 123159530176596) (lf 1369121227842879504)) (node (lf 9445602264933595480224) (lf 3514795) (lf 8191327254005001420868) (lf 9445602264933595480224)))) (node (node (node (lf 1597603) (lf 125907840311429) (lf 3309873) (lf 1597603)) (node (lf 153937533730836) (lf 1098997070630109380) (lf 116558702215196) (lf 153937533730836)) (node (lf 125355399856260) (lf 1859683) (lf 9371783753541599313964) (lf 125355399856260)) (node (lf 1414197357163397146) (lf 2040053) (lf 81372987424776) (lf 1414197357163397146))) (node (node (lf 95118293082253) (lf 1663051) (lf 3522881) (lf 95118293082253)) (node (lf 18143888187405) (lf 8120967257) (lf 123155772080156) (lf 18143888187405)) (node (lf 837765199746654370) (lf 61029942616103) (lf 139649520484396) (lf 837765199746654370)) (node (lf 4362592303) (lf 893021) (lf 7969687075554907602964) (lf 4362592303))) (node (node (lf 3288473613) (lf 7449862223) (lf 3490145) (lf 3288473613)) (node (lf 1318945) (lf 6510321755) (lf 1523770) (lf 1318945)) (node (lf 11879702699) (lf 15235375275) (lf 8265096220299510841420) (lf 11879702699)) (node (lf 175926222913568) (lf 1153061708313116862) (lf 855785095410728998) (lf 175926222913568))) (node (node (lf 14161240211) (lf 15101206673) (lf 3375485) (lf 14161240211)) (node (lf 2886000675) (lf 140202833862875) (lf 1736788) (lf 2886000675)) (node (lf 105564995960976) (lf 1144045712428351662) (lf 139652204838996) (lf 105564995960976)) (node (lf 13624713411) (lf 3293449) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 2483200005) (lf 15503777987) (lf 3506485) (lf 2483200005)) (node (lf 10404369013426501148690) (lf 1098997070629994644) (lf 1277980) (lf 10404369013426501148690)) (node (lf 1324114368627269666) (lf 1859779) (lf 8043735273822407524396) (lf 1324114368627269666)) (node (lf 855787295844221082) (lf 17114783975) (lf 90169080578056) (lf 855787295844221082))) (node (node (lf 112711552835717) (lf 14698520779) (lf 3539285) (lf 112711552835717)) (node (lf 88521223397525) (lf 16711950553) (lf 102266124582956) (lf 88521223397525)) (node (lf 26941055082509) (lf 9076870068535266394278) (lf 116560715481146) (lf 26941055082509)) (node (lf 106115691405487) (lf 2089087) (lf 118758262374436) (lf 106115691405487))) (node (node (lf 10805715085) (lf 13893198023) (lf 3285391) (lf 10805715085)) (node (lf 35736342732817) (lf 6510321749) (lf 126456722931776) (lf 35736342732817)) (node (lf 11745452199) (lf 15168258218) (lf 119860458373196) (lf 11745452199)) (node (lf 141300197744825) (lf 17249018081) (lf 972878686393663536) (lf 141300197744825))) (node (node (lf 5704491029) (lf 6107603027) (lf 3506557) (lf 5704491029)) (node (lf 15235063971) (lf 139653010940122) (lf 139652607492186) (lf 15235063971)) (node (lf 2523156) (lf 203417839222866) (lf 136354072559706) (lf 2523156)) (node (lf 1613893) (lf 3293455) (lf 1613893) (lf 1613893)))) (node (node (node (lf 13221601413) (lf 14027366537) (lf 3424567) (lf 13221601413)) (node (lf 120409073868947) (lf 8120901717) (lf 94568469331996) (lf 120409073868947)) (node (lf 1342097980676988962) (lf 59930430971973) (lf 9371900847131911159852) (lf 1342097980676988962)) (node (lf 12685107373) (lf 25233924184) (lf 104462731952136) (lf 12685107373))) (node (node (lf 918828891648401540) (lf 114912724082885) (lf 3490135) (lf 918828891648401540)) (node (lf 88521223348365) (lf 104576584816600607743361050) (lf 119858310889516) (lf 88521223348365)) (node (lf 846773498580123812) (lf 1908841) (lf 123157785346106) (lf 846773498580123812)) (node (lf 105565935583406) (lf 1720444884831944766) (lf 15570763880) (lf 105565935583406))) (node (node (lf 11879456905) (lf 16040845519) (lf 3375481) (lf 11879456905)) (node (lf 106113677893777) (lf 6241820701) (lf 119860458373196) (lf 106113677893777)) (node (lf 16040452263) (lf 1957999) (lf 125358016593996) (lf 16040452263)) (node (lf 106115557171361) (lf 3260675) (lf 972891881070067792) (lf 106115557171361))) (node (node (lf 85771907383428) (lf 14295916691) (lf 3408255) (lf 85771907383428)) (node (lf 6778298403) (lf 12986944728738600517712) (lf 139653278580836) (lf 6778298403)) (node (lf 2539582) (lf 2007219) (lf 139653010145376) (lf 2539582)) (node (lf 117111747289283) (lf 3490077) (lf 117111747289283) (lf 117111747289283))))) (node (node (node (node (lf 1597573) (lf 14295801989) (lf 3260715) (lf 1597573)) (node (lf 5972959253) (lf 12544200348022960848916) (lf 102265050841116) (lf 5972959253)) (node (lf 125905692565637) (lf 1153045214564909216) (lf 8043618180232095678508) (lf 125905692565637)) (node (lf 1531963) (lf 1859763) (lf 134702523645972) (lf 1531963))) (node (node (lf 9664798852) (lf 14564335753) (lf 3375425) (lf 9664798852)) (node (lf 1286173) (lf 66526963769429) (lf 9371810766343270563868) (lf 1286173)) (node (lf 11745452195) (lf 1099005867797004484) (lf 9150593961442522431532) (lf 11745452195)) (node (lf 1564735) (lf 1007675) (lf 87970862596116) (lf 1564735))) (node (node (lf 1695919) (lf 112713499443340) (lf 3490139) (lf 1695919)) (node (lf 846764701413179532) (lf 122060489244826) (lf 105565599039546) (lf 846764701413179532)) (node (lf 7449485359) (lf 136355080093924) (lf 123158187999296) (lf 7449485359)) (node (lf 35738356162593) (lf 1153061708850118878) (lf 972878685588357156) (lf 35738356162593))) (node (node (lf 10403094675) (lf 15101206733) (lf 3539321) (lf 10403094675)) (node (lf 2617548835) (lf 8523620447) (lf 119860995244116) (lf 2617548835)) (node (lf 106114751783085) (lf 16040911023) (lf 9371954912317672259668) (lf 106114751783085)) (node (lf 9445602264933327044768) (lf 3547567) (lf 8781623064364780814404) (lf 9445602264933327044768)))) (node (node (node (lf 106663500726404) (lf 125908377182341) (lf 3375413) (lf 106663500726404)) (node (lf 1269787) (lf 1098997070630109332) (lf 119857237147676) (lf 1269787)) (node (lf 1026915284114751620) (lf 6913040483) (lf 105564659515436) (lf 1026915284114751620)) (node (lf 105015911276699) (lf 2007269) (lf 5682263782215928414216) (lf 105015911276699))) (node (node (lf 112710479126669) (lf 120410416455883) (lf 3547567) (lf 112710479126669)) (node (lf 10478164982626875818004) (lf 15101272277) (lf 125354795368476) (lf 10478164982626875818004)) (node (lf 1417261) (lf 61029808136231) (lf 105565599039546) (lf 1417261)) (node (lf 4362592287) (lf 208915397443676) (lf 118757591285786) (lf 4362592287))) (node (node (lf 5435957257) (lf 14027448523) (lf 3514795) (lf 5435957257)) (node (lf 35736342749213) (lf 6241869909) (lf 139650460008506) (lf 35736342749213)) (node (lf 11879702695) (lf 15973761226) (lf 116561923440716) (lf 11879702695)) (node (lf 106115691421881) (lf 17249067257) (lf 972878685722574886) (lf 106115691421881))) (node (node (lf 1220629) (lf 1008921229322190992) (lf 3391869) (lf 1220629)) (node (lf 11208532131) (lf 140202833862863) (lf 139652204838996) (lf 11208532131)) (node (lf 12550824099) (lf 1007715) (lf 123159932829786) (lf 12550824099)) (node (lf 13624729795) (lf 3195149) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 10000343173) (lf 15503843527) (lf 3522869) (lf 10000343173)) (node (lf 102814874558611) (lf 1540282755513466950) (lf 139648446742556) (lf 102814874558611)) (node (lf 11678310562) (lf 1859747) (lf 8265096202707324796972) (lf 11678310562)) (node (lf 855787295844155546) (lf 2039929) (lf 93467615510536) (lf 855787295844155546))) (node (node (lf 112711552966797) (lf 14698537163) (lf 3359063) (lf 112711552966797)) (node (lf 88521223397517) (lf 1794139) (lf 105564659515436) (lf 88521223397517)) (node (lf 97318390292621) (lf 8781695141208057757862) (lf 8412697184591615311930) (lf 97318390292621)) (node (lf 140200686117051) (lf 69826438225983) (lf 118759067680816) (lf 140200686117051))) (node (node (lf 11879456909) (lf 14966972619) (lf 3309935) (lf 11879456909)) (node (lf 53330676293661) (lf 6510321741) (lf 1572928) (lf 53330676293661)) (node (lf 12819226795) (lf 7315693645) (lf 9150566957436944203852) (lf 12819226795)) (node (lf 106115691323553) (lf 17249018049) (lf 936853188446388286) (lf 106115691323553))) (node (node (lf 696341) (lf 745555) (lf 3539325) (lf 696341)) (node (lf 11476983971) (lf 139653010940110) (lf 125359358771296) (lf 11476983971)) (node (lf 20669825044) (lf 2023669) (lf 139652607492186) (lf 20669825044)) (node (lf 55530505150531) (lf 3408153) (lf 55530505150531) (lf 55530505150531)))) (node (node (node (lf 11074183301) (lf 15638143173) (lf 3522871) (lf 11074183301)) (node (lf 102265051635858) (lf 729173) (lf 7084387479601361141788) (lf 102265051635858)) (node (lf 1342104577880981547) (lf 59930430971941) (lf 8265123224305089069100) (lf 1342104577880981547)) (node (lf 12685107357) (lf 206716307046488) (lf 118756383326216) (lf 12685107357))) (node (node (lf 385055) (lf 114912724082829) (lf 3539287) (lf 385055)) (node (lf 103914654638221) (lf 104576584825607806998102042) (lf 123156845821996) (lf 103914654638221)) (node (lf 846773498580123788) (lf 66527500755045) (lf 125356808634426) (lf 846773498580123788)) (node (lf 139650863194298) (lf 141304358887647) (lf 118760007204926) (lf 139650863194298))) (node (node (lf 11879587985) (lf 1712209) (lf 3408249) (lf 11879587985)) (node (lf 123705863938193) (lf 6241755165) (lf 123158993305676) (lf 123705863938193)) (node (lf 16040583343) (lf 1648378493358686254) (lf 8265123246295321624660) (lf 16040583343)) (node (lf 7121298999747529801888) (lf 3293443) (lf 1044949475108126800) (lf 7121298999747529801888))) (node (node (lf 116558702747794) (lf 14698569923) (lf 3441023) (lf 116558702747794)) (node (lf 6778363941) (lf 12986944728738600517664) (lf 1884262) (lf 6778363941)) (node (lf 1573049) (lf 2023651) (lf 139653412798566) (lf 1573049)) (node (lf 125908377182403) (lf 3277089) (lf 125908377182403) (lf 125908377182403))))))
set_option maxRecDepth 524288 in
private def p12225 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc92141c2cf04ea0a0a336c3b90bee0e7221ec2c3014102fe05f83b2852f0a5c21e866c87df0fbc0144111870a0a4a076c0ed02211016347839a867710140ba433786760dfc19b46dd846a0d3a36dc0370491104e20981748db309cc14145b18b6202142d44483885a120a346c1a50d191b5e1c2838901f10a46003800d0bda0a4236ac36506260cca120c2410da707b411d46d1833e0eca367c055016e00e21afc04106bd1b36071826b06111b2e0cd83b28d930e541e346c7846a091a362c23104891b0e0d28037027d1b060d881ca80eb0b7403a86ac8d3f1a7c17f46bf86b20ebc20b86ba8d7b0b6c32e46bb81fe05ca35cc175082e119c1ce444980e605d2020c4490081115e0d9845681eb03d40b946b788be1ad620881728d67068c358c3d70d610a1613a82848d630e341d946af856619fa356c273053e0a1221ac175082e10d2352c17d0d4a0e6a355c3a7085d1aa6211841a8c4b189423f46a782fa0e74352c3e708cd09be031826e8d47017c02446a1829a05aa078c0f10259075e0a881d70379118623082ba8d3f1134237469d87a20f1a34dc169034200c409f469983221a5e0ab81bc8d2b188c215469383661a461ce868f8bee18ca346c037018d1a2e0f484630615020e033809e80ff020c001807e8d13080414a441f84f2107a343c15703810a3613c828c8d0b0ac433f468380b209ba340c059007919fe13c828e86e710c4228832506e60a0a15fc2e9057d19f613c82928cf706c40be467984120caa33bc1250c2919d6188834e8ce703840f14671846a0b12337c09b058d1836102860c8cdb11941ce466b80f60a4a334c2790589199e0ce83b28caf0b3c32b46658c8a072a331c0df0091198609283508c8319041cc465f824a064a32ec641073902c606b80b0888b192c22283f50739195e13a82bc8c5f055c0c881c28bf30c4c1a745f185de0122160c2c10be1028e03380b5013d01b604f80a300da0b1223dc06302d511de18b865688eb094417b447387aa0eca238c311064d118e0a88652821f0974087405b82be016a1e2c31106a9043e1e284628013007c03e808300120814087446b808606f20eac1d50765118e0af836c823b014408e4459837a057c1e343c1878a057c0e043a182be012208ec145023905961d7842d0395058e0af83c1038104d61e783a08263106420740e9828a04c4074811d82ca0472026c04d002604d40b143e987460fa222bc3a30bf111561d3846a889f0e9c31742bf874a0afa15cc3a505710ee61d183b883130e9c0c442bd874a0af215dc3a5057506361d3818c83170e9c0c543bb87460eea21dc46308751076231841c885f11c422c43fb88e20fea216c42f0859105e2178416889b113c2264447889e111a21ec44f087910ce227843287fb113c1fe437588f60dd2224c44908ad1006224840087ff11541ff43af88ee0eba237c475075d116623783ae87bf11cc1d7437588b20dd2000c3df00010f761ee80008c970e9432543bd87460ef2194c38f06510a3e1c8828e864f0e3c193432b871e0caa14ac39105290a461c88290851b0e44146429387220a4a32dc3d1076519660af86008caf0c5400741e787b218420efc1e70762077a32ac04d026a004c014465380c60944024449f8362127a328c1510385193e022804702d50456022816c8223044408a445b88e2116c1ba410981e20422326c18503c5192e166827705c60aea324c1ab0391191e23e842388e2108a322c3f50855053e0a781168c870e6c320c3af08be11c423743e584ea0aac16783e48c2f185c17f446188fa110e238844287eb118c230404187ea010231cc43d089e1202218c47108610ef617383bc8c5f06cc0c540bd80aa02f2300c253009111ae0b9862f0315108623d8420881305cc202c63907350596202840902c90fbe23583ee87e70fcc0b2446986ea0ebc300845887d30fa4319440d81c207a2205c04d026a05920b1c02902c60fbc204c46b0815100e127804887c30f8420640bd817a19021fcc45507f10446201804107c20fd2085c10b000a04421f9c041081211a41f94641803600e2077c0ef022d18fe2fb839888f30eec1f4c47907d211b623683ae883f0e44100828c87cf0f9c20f462f8c5e1082310c1a30c410f961428433073a0f94232463d87220eca31dc02f049118a631484208c73117c208c47108210f8e23083e308560722079c0f3001d18de06c81ca884f109c20cc47b083118d606b81ca8c670e8c1de44138826072c1f1842a8c6311e4317c47b081d18b60ba80f5875e03d4209462b87260f22220c47b088118a623d845c8c4f0384185462587c610740be443788f610da311c4630825188606e802f0185187e15182988c3b0de4302461b8412090a30cc39905fa185e2308463089518361c7828c83df07bc3064615833a0662309c3d30c2306841d940f588c611ca079c0f301ea0e2a02dc25d0091009e02d802687430e341c983a08c1f054c1b6460d84aa08ea11ec1ed047a093c11d460b875e0724237847108511826156839c8c0f0dec302c1a30765180e15c83af0882180623d846c8bff03dc096445188e211422fec37b076517ee132826d009117e61cd83bb0bef11742fac47b08f117ce152839c8be301b405045ef85420a742b245ed84f609f400745eb874e06a40c445e9859a0e9417182770571) (ReplayFast.packedGroup 6 0x9be1e8826e86870abc183432980f205d2193c0610c010c26071829085ff19941cd42bf80e61ae215ec1530d450a460dc804884df0bb4184424181ae0b6417f422985ca18ca016c02d0e1907c60d180e1018d07b613c827d0149076600780970e6d071e1d283a70a7506ae1d880c682f306a40c541098bca0edc2f340b9813202e2011c311065204240118326810b16ac2cf80850b6505b60d581ca826305cc098867a82130c441aa8109065104ee0d881b3098d047e1708144820f00dc122408180420202082c6310e2902e614082c680bb0a7435e405b834a0c44092835100b6017404d86f90782065a02ec0b9071e0c44092835106aa0964082823b03da0cac02e822d034a041c306802d027e017c07d83b30186031c1e7808f00de156c2ba8177081e110438841078172016c1c78311024a0d441aa8259020a08ec0f68327034a0ecc1a283da81730e3c188812506a20d5412c8105047607b419580fb00ba08b40d2847307660f442ba80b90276054c33180c7018601bc0478177081e110415f85808173041402e8311024a0d541a88259047607b4195838f03e2069423983b307a203ec1ae813f005a041c149806f017205dc0cb840f034e17d41dd8580820f15d42a8858100920d740af8197011e1182082c05b062204941aa8351034a00dc08386c3046605040a9810502da017c007809701850176188812506a20d5412c81a5071e08ec0f6832700ba0ecc1e8811f0686183a0a2c6f10771047e092831106a2016c1c7835504b208ec0f68327034a01741d9832b072e060407d812f027e047c19e829b0d6d047e17d82a5030e17542e98145023e101c1ff8163014e065c2ec80b70b82071c02880c901b50176188812506aa0d4412c823b03da0cac02d8327067a03ec0f881ef045a06940ec8043005a04fc137805d00be08a414d839f08be104422184f3048205e414942418a96030c047871083b30e5c02d8311024a0d441aa8259071e18341ed866680b70c44092835100b60a441c781e7024a0c441aa835104b209040d2822d06ba076430681b5032e023c38e855b0aea09dc15e844709021cbc2c04291824a0c441aa835104b20904148810704661cd20ecc1d9024a0c441aa835104b209041488389034a08b41c7823b03da0c9c0da81970092059c09f80b9052604940d282410c1a06d40cb833d0732117c221808f03ce0d742a587110732117c221856f0d2a0b9c31f405b8482069404d86f900b6065a0ecc1d9071e079c2f7460d86d60122148c1a5032606d60da8048848306940168169027d076614d8311024a0d441aa8259034a0e3c1d981d9071218320ecc1a50c2a064c04d81d90d8604fc11d80b904820a423a4c0ff08111d1604d82ca8ac30c1418582ef0cc5153e2b082d10a9d158e0d881c88aaf067c04d874488c30ba413b8461077115462ab82cf05a215422abc56305b6155a399c1bb0e66064a31cc26b04c6012214cc6fd0c720a62325c7490c95111615084448abf023c2af47418e82103a3a6c27705d21184319439389be0b442784269879e0e4c13482f28e9700cc0634749811e030234ac64b0aed18de16a85148c6318c40b9462b8c6e1a540ba43f788220fda134c3cf0c5609741c9426184c209a23a3c0ff0a411d1606080c3003602023a1c39507911d0622082ba8a9b1534391c01d0189187e13b82e30c3d1c8639a868783321a1c0ca443580ee10d22afc06f0181156616d85588aa7023c390409385561c8a032c0650125152e2a9854a8127024c1fc83dc8a9b030406280550079152e2a682d7059a152a2a6c54d05a2157a2b3c2ad0acd1cfe128822f04851cf604b80808e771cd40c9473984ae0bda39bc1950e6b05bc0b8800e8e6705641e4473187a606dc1e5472d84e21cb2397c2e907711cb638b82928e430334060433783360cdc1e987208e5706c41de457181fe12fa2adc57105a20b342ad45718ae20b5c2ab41cd81ae0732394c38703251c9e0fa806f0525124616f84908a2b1454166851687c70f8c1cd472586b210ba2f4c5e90731154e16782db05aa154a391c0770d711c860db86f48d5b03fc1124435886a1ab2383c33f0c850dc612c804882cb0a9c38341618362059209ec16102790a1e20a841708660ebc1b882868deb1bd41e5471f814218522f4c45f088617a2335c20b0cd51c760d086b08e37019c03e420d8352083238cc3cf07251c5e037817484d309a40244473871a11ca1f2c07707c91c560d883ba8e270f4c1e3471184ee0af2323c64703111bc6378847e8d6f1adc1cf4337836e0cda322c3a30c8507360e6864507351c3e1bb83b28e1b05a40a1433787a60cda385c26904060922384c29d0e0f01e435c420d8cca0e72083c20d020e0caa0a6c14d02d91c1622f8398844b1adc1ce4219844a086219bc34b0799086610c833687270e4c1e546478c8e0eea381c3a30cb91c06150865c8dff054435142bf84ee0afa370c0570dc11bf60d886328c570f3c31545ff82aa17fa37dc09b05911be6163838903311bde12e815900911bd61c1819282f301bc0bc46f3855e0c12378c3f507351bbe07083088ddb026c37346eb88820af2356c0770d591ba618883288b630f441e5459b8b62166a02ec05d02d91b9e13c82c68c7f18fc1dc46e5890a03fc24946e3824a04f2370c1370dbf007401c468f86ae)) (q (ReplayFast.packedGroup 6 0x106c2d98423041b0b84106818a86030ba42d9420d811e1b9a0bdc1b3012205ec18f845482f70244169830082070f64070810281db06cc2fb839d041a117c22e84670d26032c2118419085a093406d817b0c920144076430188da1084227428581c20a14180436586ca0d9c024425586ca1b5412a85f885470b6432140d38542157a046c0d3054602320a4c1850291031605280c48ccb06140f44661814a0a222b0c1850819045e1668116828306940a0433785da0cda2afc2e30abd104e176867087e30f442b043ab81a201cc209406d80da0b220a0c0370281058e0ce816285fb0eac1d4833f05f9082e0928729080106461f8820b0d8d043e08781910a75043e11a83ed06a60c4c087465f8ce20a2c1c2821c84bb097417b421d846a0fb410e82c886930bb41c2837f058a0d2432c406185da018432c457586c615d232cc2ed0d39164608d8590866f0cdc398465586c61b22140c281013d0c1e17683d1060d180e1d28602829b017c0a64473834611ca31fc0fb044910361ec81a3081918de0c281de84eb0b5417282748c630e3c0f34345874a0d12315c2a10abd18a60d28037028518961e88742854f0d5c153460f859e09d20ccc3890c1e04ac0cc419780421c8a0b1c1250cee065c1be83870766058c33042bd85220af230cc1bd0e26070a30bc54505c6151a30ac2af052917b62f682928c1f0a0413f800e80c30f442d8830700c20c12253c40104b21982248c2d70921128e0b2856c831f0674092813e80d7063c035449f893e129c251460d836e064e0cd81928bef0e742fb87148c031c840df4287850e05d22f3c2450dbe090a289c35906ae144a2f2c1a90c55176e1b385f88bb302443a08174893f127c253c1a90366129a2eac04b01ca0c1a1f9c24d028e032c06a83f28ba70b6435543738a6a01e4250406180c21962064c19d019100b60d1802c81630b64058430187b20dca099c313026508fe127823e82c30e8c0b041d9833e076217dc2fb0c6d056e1ec86cc805700ac38540f383361cda00fc01f01e501f603e807f00420a3208cc15b02310bf61cf845f08a20fd435c872708c50a9e16b81f9054e0c0215cc2fd0572097c11682428b8306a40be42bd87a60af22afc61707390a3e158828e850b0f640d1868b029109d613a82850abe0aea2ddc2a50b7516fe2bb809109650bc602482f106d21c4a2dbc3630bf116d61aa834f02b20db207cc12b01f10af615e83ca8b5f0fb41c2853a866309e411a808305250cbe198832e857b0f4c0f181e1057a0f2222cc459079516b6061801b0181118e1ef836f06490fde092846300b61c7a046c073011a0fdc0ba45ab86ee079a2d3c125033a05022cec1f90d1d002e005800700f9166603b8073095105760ae83708b2f095c024459584ce0922173c56f05ce15da0a4c3d9034619ca076c14901d916461ae859e8b1f0a94353457188221aea293c66f0e721d12200c12506a90fc636381fd001e0c5c09583ed846a0d52195c19f0c79040e0d181e4804b067c01240e780ae04dc350402580660762008c0e700220094081840107d90aae188832a8117095c1f8404f878e0dfc1a74025809e0092044c0890116169a154c2ab055101ae035809e864f01e4193451b873a18a42f5404d809a1bf227bc19b032d0b061ca831305810ace159868882230824088867882a305440244483801e027439b422f82ce0e6431c822f0489118e188800b024a05c433083c50c2a096404e823a807704940ce83b10282015c01d407180e205d221ec15f06a10ffe118834e87e30b0c17943eb8ae213da1b9c0e1060d0d0e1898350866b0c4c1b18350827b06a42f581c9023604f2193c2dd0c59020e04182ca86030dcc38242c186c60cca15ec25d05790a2e11a86fa8313097412b85f882670e541b18334822f0b8c30c40db83660622064c125032e064c1c3806b087a0d52034c06700d20b1a056c159064d02ae1e982910795013624186c080970c140308306807f1404014c4fb067e13fa004c3d9072218141c881e7022e02b4145802900120132014c2fb038a012c08b80ab015a0a2c06683d906160c1c01f8013005204cc03180c90d42165a064c1c5011616ec0e980250b7e0fac06482c08053012c014846307e20ffc06d80c90b3a022c2df403f815a0a2c0558117038a0bec1808009007e0132004c00901590c062cc808b0b6d01362ca808b0b6900fe0258655009a0fc401f82c187fe036a144c1a3018502b608b80cd015a021c1578084843b064403640ad819a0f64056821c8443095c36940ad87b2045c066858d06860c0404585aa815702b41458021014e045c38d80ab0b5e022c2c840ad815a0abc14740ad819a045c05680ab014e0f6414483070582163c04585ac843b0abc1854117819a0f6408b4155843a0c2a08bc21d04420c2a07bc0f702aa045a28bc2ed058d0cbe0ae81188553146c154852685570ab41558516847f08fc341432d865e0cb42ed45b38c4a18ca0edc061080507460ed81d10765167e18883508b030e443024575862619821dec6250779156e04d819f0329154608d83508a97108c0c5453b846a0b2a240c3d307650cde1c08337058911860d1870e880f06a40bd43db833a197a1e0c661024a1ca21dcc037048d0ede1ec86ee8763067437141c78746071a1ccc16902ce01221a2c2d107bd) (q (ReplayFast.packedGroup 6 0x3c19b832f0e920b4401dc7490c860e9425e4011801e13ea006c00f001a140c1d1849b09f204ec380400d8022017400783970332003428183a309da125424d8326801b0cf40f3802d0ac20dec1bb8379007e059c0a4825503f60d540f7823b067200340a740118a06003c24d803b0022138a01dc4f90076157400781e1093600ec02e80a10126136a050c1e706f600b41cd83f508be0e8c05081a502ce05bc0fdc2eb009106961cb856082df0d1427340a185b607ea01dc00f034a126c1074007807605bc2888003000e19f41098387014219da109c401094e08ea107c4550c89069602e8199034907fe16f8494834b003c0d241fb86ae10ba0f0c00f012615a20d2c49b050e19120a4c0e1034204dc061862f029106661c881e680bb003c28183a3098601740cc813b0d7d06661cb84e30d7e0b6c16f84ed09be125202ec05d065e12440cc870305ae138202ec3a3072e0cbc0d284df09d6017427041a58746124c152865c83330fac11241978e9214b20acc4c50e9213f20aac1a3030a078209ec0f9036a00f6052803d014503e607081a30819028e070854b0cc1016e1e9858080230b5c322400f814603e4007805b072e17bc008405b8a9e03e40aa839b00b60e3c309813c827713e416b84e281f30aac102815501f2003c1cd83f505561ba41cb818106b608ac1ef821f0bde162207cc54f01f2068c1c7848081f304ec0aa839b07ea0d6c07c413b82aa153c007813b073604f622f842303f504ee0d182ab0136065c0cc8526801f003c1c7854f034a196c0aa839700b6079c1cd81ff08ba17d40df831105561ba409783190302056409e813b07760d741a7823d0446133a07cc4f3068a138a007c1ff0a9e1ba415580f90a9e0e3c2ac81ff02aa003c1cd845d08320fd41ad84e5027605f2007c1550a9e0e3c2ac81ff001e0e6c1fa835b09ca0b3c32241ff8dd20aac28c81550a9e0e3c1cd845f08460aac10981fb8a06159c26640f9871e196c0cf83d10ab2086c10f81fb0a4a0fc2007c2ab041e07fc0cf800f062203e228cc3d105da14622b3c4570b22036a28cc21b043e0c12109c559033e026c109865b032e1c82132c2ed04c90a0e28c82830a4115761cb84de8a9f0554051853f8b320cea24ec5190652127227ac4ed065212520b7c03b003a169a008c12f0dd20aac18c821f0436088c0c081590b8e173c2ee80110b4503e60b780f889cb13941a284f4808708d436e85b50086094c2f344d988921272267c5a10b9a175c00885c4827b119c216845f0846133c09e84d881f31ba40ac80f882ab0cf4374402784c2092200cc019004e0552128c25304a20f32014c33d026600a2299c23100911376279844509f10e4e1b58369009109961e983b704da09941488103079a0dac0b5436f8caa1374179433386de0e4a10bc3950d92085c199449b893613ea1a1c36301ee0d0a298c11b045a0f120a6c2790692053226ec2570b6d0efe11a853b05920e141df86dc81af035c069449b86ae138a1adc4c306b6138a051c2050555018618380a300c10dbe16682d709b908861cd864308be0e941b783a709361144299859d0a6107ee0fd85ad0d2e0882238c33d08e114de1b183430c4a04840de42cb859604ca294c639048905e629e81790a8d0f1e12c83c681e30d541a7836b01e1144601d801b0b4d088611d82210a2114961b586748a270d6429540a38702028c28b42cb8bfe0cd210ac2a1042909fe29f83590a1508e60bc82390bd508761768349082608742b342398236023c2d7421586b21492109c09b04fe08e416541c1808e0702021c043008a0db20f9c1f3042608542da412d86aa04b41a7451186d20f3224dc3a5074e14da24cc3a5074e14e2231c23306a90cbe289852906b615720acc0f7065e167a096c15902590e2e23b835085cf0e2c2be82e905cd0e2e17182e683c707a432881e2859f0b3c2a742d187160b7c168849a8717126416985108617080433e40bd8716118a01cc0bd007209ac18545d98736118e22f83f508a2118a0a0c3a70c85025e03780fb0281003e0ec8097001d16fe0d7817c8af306a40bc80a905fd0e2e0fa867c829b0e54035c06b071505063468629029a050204bc0970c01159e1c085b0840f068c10341178542045a035c38300d515961ec86268417067410542b9859a0ae2035c38900d6145a2aac1bb0091152e07081f100ce0a222a1c39709aa137e1578285830a0a12167c2cf0aa9135604984ec89a712c419f84ae8927124c16f84e080fb019c03e44a9854213e2248c2ad0af10b5616a84a905b2159216ac2d505ba12b214ec29d0acd122e269833f09a9115624884df05b2122a10bc21705e50a1e2a582dd08a901e603c81f9050d147e2b5857b02ca12c2041c0830cfd01ae176806a8a2b16fc2a1406b80d616c21ddc13b07750bee17d8515059e147a2d6c59f078a0da411d455f806209122acc3d90c09155616d85548a97136c16f848c88ab0b6c24541d589f20b5427641cf839e0752115c22b09d90bde39f82f6807b000c01e440d8b5a00f4144408384f2020a115c2d50ab1081e06e80c0802f081c11580170529034e16680d287830b4c2ec42eb85d608dc1624229833a0f02074c057081902ce0d982290122152c23e40af81d217aa004c0af001202ca1b3c1b306ce05f2106c1b30bea1084106863286cf) (ReplayFast.packedGroup 6 0x10b422f84230812127c25281cb0392014405784a0803704ac39d401780360cf40008397002e068402b801d07a618f404a836306261b74067401d872e000400d801700ae00741c8820100f20b9c06a8125005a02a418980b107120e0c0b88735052600d400f85a68153027419f857b0ae612c43158445054202a435c40d5872e000400d801700ae007403c809d05ea0b9c0e380bf01aa15dc28a84450af9035610082a5062619743368691063a0c7c1ae81090b960d4409c8121049203bc10c40bf867e15fc2b98541002612c200ec3970002006c00b8057012a0c4c05f801d024a129c34d81b509ee023c26e401d85aa035414e8495003a13ca06ac1c70cba0c7c11240bf846a176c2fc836504c2157a04ac33f0a3d015e0d083d9033202541d940178002006c00b83d300ae03541c882010d960cc404e80be81ab0c64000833d07a60e5c02e803f019f0d8c1898216817f0cf424c82cb01b5017611a85ef0b6e02f202bc3d3067e0cf410e80bf04ce0b2c2b98541096209dc38480730ad6015c1e04017802e033c2be82a100b9033e00b801b0002033c03c809d054a0e74381845f063e1ad2067c0cf01aa125a067c3a305aa033c10a83df0c4613d206dc33f0d7e14aa06ac4a30af9033e1ce870308be0d6401cc4110939005e000801b067a0f64067826704020abc30a8595002e00e2067c59901930a9435c401b8036032429f83910c26140a065c1e706fa0de405840c98e92130a061c073067502fe1ec819b07660ddc1be81b70c1a1ccc39883c90be20d2c31c80e30a52090c37081e4816708d4200820b070a0042058c12507b6129c34d81b480f308d410082f70cd1006e058801b00f2027604e82cd05a612b204ec56f05b212aa03cc01b0736117c1d1864508120c6c22d827709e5007627c80b30999006e000839b08ba17d422f8423046a006c00e82790cd214ec170808f0c6605140d3835d04520d4c08d818d0999007600d80b1000208d41cd845f082200741c2840100e20dcc0ba401d873611742fa845f084614ec338808f05c2113c3198145034e0d74114853d0942059429a401b8162000400d831300f209e405f401b800208d4058839b08ba17d422f8451076a010c1c2830d062a0c5c29d867105c218cc0d380bf003a0eb419281f50662091c149819b0036120a00ec39b08ba083422f841107460c64322827f06ea066c04e84830322007439640bf85aa0e6c22f841107461c9424e40b1809e079c0cc8397012b061403f85990b0d01e636e867106ba047a038c39b08be108c22b80db06ba1542029c31900a5013e1cd804f08bd014e372840880030c6427180530076125416f8357000201ae07d8503074603d2029c001005303ec204400180a6000400784ae800f0e4413c834900d500062718003001e0d5c000833f03fe135c24a84ff005202fc2814001801e01c42048001050e0b7c3728007090e06a4352400186ae01c420480fd02021d240018397030219142ec833b03ea07e40fb806f00f2190c1d283a70b06000404a867d0c2a13c204ac4c909d213bc25d83d10ccd01e6246867d0c860e9424740718006122416f83570e92190c03c84b7074e134400384c680030e6c233842d08be10441fd8071039a18d400083dd035e06b41f083f9012a102c05840bf874605840d8860b019e035423c83e9028e09341af407985be0d5c03c40bd867e1ab4295405d8d5a14b202bc2e10de5014e15282be809f10442b884d8805b0c542314013874a05ea008c10f0cbd003602b81508007003c006803b0022000c009802d072501060d183d30cc9004e0068003017e0f4c00986c903120e62009c00d07a6003c01d8011000601740db80bd017e075c0e981b9014e0e5c1a381190b9217442e183990496178c0a5812f076a010412b865304b60d4c2ef832d026e014c1b085a508a6004c1f740418496178c0a583b50bc2013c06581ef049e0cb42ef836100a6010205fc00f001a00ec008800300ba068c1cb83d3005a050c14880c304ae0d3c1bc80be8187068c1cb83d30e260ddc05fc0bf0cc902f6006805d0372000c007803b002200b4309837705e101760018397001a003c01d801107a605540b4839307a611841e44003801e003401d801100060da402e81a7036e0a441cd833b08be01bc21182070986023c2b8818b099501761cb836b03460f4c0aa816b01ba1932001c05d001e003401d801107a60e5c0458003030a0dbc007832f072e0d1c2c583330c85000e0db80a300060edc177818501d204f2001c0590d0203e400180a48117068c1e9815507920f3432783770cb60bca02ec00d07a6003c01d801103460e5c132805d0372061405e83c305e203740f480570186022c2db80a0817b00341e98397030a003c01d865501430d1c2de405d872e0034007803b07a60f241ca8347030a16f201dc397007e00a61a1802880230044006800f00ba115424d803b0c860e9c266405d80220034007849b007606841e98199050e0e5c110805d05da19541a3405d8c8616141d9403b83420f4c0db812501921bd2008c011001e017419784550e9212fc25c833b054e0e6c01d806f017a12ea02ec011001a003c02e832f014205241c8814d0e920b440a04149850e1d240a0c14109690286007832f00ba00443a484b5098212e424283a705be1c1a02ec011001a)))) (q (q (ReplayFast.packedGroup 6 0xde1c683cf0da100d6194840f0882108432b8531031900561d28469075e11b4316860303d6105c2208173057603ac00a806480670e3c2ac403185c60b34237869f088e0334325402f83660ef2016c2a10bd100ae04280890056021c2c9402b81121632014c303013e0b1a013c0470229008e11a8022804b0c44021401d86221b72006c005000200341528024801b0a940064017802e0072012c225012e1ae200fc3590985007602b838500a1005e0cf80170bfa015a00bc09b077d001600e8005002e0c64001803b0276126c0354017802e00762a18000802f001400084f90c120a9422e8437002e016c016801b8c3e13ca00bc4f90c12117c218841109da075403b86d9064205da006c6ad0985001600d80050402000400680dd0036005c1dc86db049e100c1cc81210d85005e000800d000a0e4400d81a30632007c0e8801d070a0c543358016803f001400d82010036000400680e1003e037400281a30632009c149830b070a09f406280330bda00d412182310092049c1c5815d02161b5a006c0010346006c002802b003e00a40068025002e09ec0fe823303e500ae03d874a8053069c2c7400d800a000400d81a3001a009e037833a801b080400680c0803f001402d80008023165c1e3400d83da0a4a002c00100360c64008800507a6000400d81a3072e007c06e81850c3a1c3c00682bc803f0004002801f072e010200fc005003e000400d81a3004e00bc31080630c76031c0338080804f06e40b5401f8002068c1cb800507a61932002c0010036001418c80118022059c1cc82610462041a008c0370d8618a40918121021a080c01340058002006c18c8005002200741bc8315062e07440ec820300b900761cb818501ba00740504011800a0c64085801b002200041cb801f070a0de4189802500ae073c1a381a70b9205641f5840505ca1d1a00fc005072e006c00081a3063206142de8347003a00bc310802b0e7a031a00ec36500a50016008801b00020074002804f00520e7c01c845e803b000401e8011003600040d18397030a007c00e81e303be0fb40738030804b068c18b8315004a076402e8021018d017618b8315070e064c012834d048d015e11a8744809f0e5c027405386a20d3c094853280a31b7412e828a80731d2417d850b086200e2014c385046a19c429d80b708ea0912002c00101ba0e5c008801b000a013c0e3874905f600a43204005846a1b741f6812d06ca1bdc05680050b6a0b2436786c4803f000400f803d807a187200ec397003900f6008839b08be000400d81a3007a0e1429d8099006200cc23b401d803a013e3a482a8803b00041cf845f0862110c3a482fb00521aac00e403d8bde000422184310e920bec00e80398d6e1aac1918282806b08fc1aa812d069e049c129836506d900c60d5828900ce020436380a4803b141c284850d04ea1412008c0010036004401a80370b56007401880cb014500d6000839707b2068c1d9860706ee104c00e82ef006a00bc135863b03e2152c040403585220e4c045401d876e056c13180aa8023000400d801d002100c60708037051208bc16186c30206055c294401d806e0f6430e80e10512152c065801f014a08bc081401180360004008829b04ce1592008c39f08be15c42218431000203841ec801b03460e5c1d9860700620074170801106fa040c2ad864f05f100c61ec81a301c206140f14011834e0044202851d0c1e148a014c31904fe01c4296401f8386055c21e401d84ce0eda00dc0290005005e00d81d8802700f407c400d87260ffa000c01d0632004c1cb800d000215d401f400180020074009800d002e0cf400f833501ee04ca00fc33f0632134c29580390ae5005e10e8235016616dc02e80bd0536107a006c0170026000400f8031006a003407d81310a0500d601a84b30a5a15dc01cc3a505a61afa01ac4c301fe04c2018c01f003a004c0008235016600b401884b30e1215b2018c3a3006217e41ae8715020a11f407f803880630cfc18c84d30a260c9c2b5402d883e0abc03c401f802e135a009c01d067a000400b8013003e0cd42db82cb02660b0408d82350a6e044c108802d006200d42f586a9080d00d629c80d70a7900c625084ad0542146a016c5450c2e151c13b82a1052d007e19f83190916134c01685408027007400b8001092a007c1898013099a00b60d483aa802714bc2a480130366151436e83ed06ba046c323401f802e125400e833f00020c64245857f0a8202fc0768239046a0a6c21280830c460ca42b5401d80020074016840901f6007c027402d8736117c211802d067610243a4801d002e00c424c803508b60c6c187864305a6027429085370ae500d601a857904ee14e201ac2770a8900c61cd8465089a117c2118409067600b400e8001002e087411a85b7006200d42bc83730a7a150413c82a305420bf201ac52f0ba6151a018c001043a108c1d4831b08b609c4338853b05c2023c0bc84d7055a0902016c01707361d24204845f01fa108c25284a10bd606a417f811d07c5007e0ce81250b4e00d4018802d0e7615541c9823106a5007600b8001003a007c20480fb001a065a00fc01d002e0e6c22e874908ce10b42fa8001081203ec00680530a1e1bf42b1871507e61b02006c19d024a0ec42d3802d006a1cec0e0800c803b030c00b839b08ce) (ReplayFast.packedGroup 5 0xf6436584cd075a004c2798091006a09dc276867901f603c40b9822d0dd6103a00ec01d007613ea00ec01d09e60eb41c78559092a0244013401d876a00ec27d838f0c6215641ad8023003a009419e835d0682115c280403b800a007c38e850080730e8c1d28503002613ca015c49505ba10d200cc4f9011a1252000c4950a0201cc00c800109d9006604985008003000419d804309f5002624a83d9089201cc207841508320ff4219817d00ea069c27682b1051e1a1414a838909e616a400c82d3005600240ee808f012206542664029805213b401c86fd08fe107433d4029805209cc14f8298805300e4170802901a2125406681b1038a0ed417484f3017205fc2dc8557037d00e6170802901a2125417484f30dda0d9c2664029836200a41de84f8805306c4014830109e500a60d88039099a00a417085b2807305b421385c0805300a40e283b5033e19bc04d83890d0d00a60e284950d820134214842b05c210c41fa80750be613b428082b107aa1752013c1b30e99004634282b100f9001e00382ed07a21952003c011000e0ad418340118026060c003826f00220c1c113859a8023001c183803907a200441c0851701761c3a008c00704de00ec2fd400785da0f44013800701be02d428b82c9070200ec008803c800f0bb4013806900260f44003845900c20e04014400785da0f440038381058a00fc182804b03b606ec1c983cc807f00e40134007804e001c03f4027804e0bb438c80450026060c01f4027808a009c00982ed07a2011c025805508d60ad40c78040808f004c17680470742057c12c81bd0df60392023c0130cb20e041bf85170d320d42013c013008e009c37f404780be0bb41e885b1079a0e040a983710589011600982ed07a2011416482c507020f2c34c83c4808b0bb4022801307a20f3432c83810a2e1a642cf404585da0f4412c836b0cc6012402582b507a20bb40258013030616a4157859880270bb41e88013008a0c24071804906d60f3201fc347007e16f2022c01305da0f441378047008a0f32023c26f04da0bb400982910e3218dc137804f02a611ea022c26d0521004e02782ed066e0f44023804500a209bc127826304a2094c009806c80a30bb419b80e1046e01b2027c2ed066e01440278281058a08dc17683d1066e01440278281058a06841d98377079600ec32c82f106120d2c0b4826f00b204fa027c2ed076e013c0dc85fa80a30f4428b837b0c21013e1e8810304a20e6201ac0910069004e30c8013070207ea021c20508e100b61048471022e00b412f822d0c35010628084c309f60a94356403d8cc600ee176865902be16c201cc2af00fd)) (q (ReplayFast.packedGroup 4 0x13e4006800f09ae001c00884f3059a0e94053818704ee0b8c0058015085e106c2df4011833e026c00b81630a99002e004800f001a0cac1d684d7000213e40cf82e3001614041e78503036201342a9874c8017135c00084f901b2034a003c00109f20034007819f00120a5433e8293053613cc1388389074a00c4171800b000e004200cc001001a003c00b84f3001200b427c400f80020062006c00d0a02002400786af09e5003e266800109f2003c0178502801f000427c800d0a020adc30f843f07ce05f40d38268801b00342668013000204ec1d3865d044a126c07d800e80270004254400d8012003415985008023002400084f90cfa006a006c009001a13ec088820901f611c4204400b89360fdc1ad40098002075421a84ec800f10e421d844308960ae2000c0070a06000401484d6800f001c2798009001614041f284ed055e16ea005c2b5026900260bf80018002007415784ec800300241428000801311cc000c495001613cc1698001001201bc01c80130c59002e000800900de01fc0ba840f083205f40d382b10016001c14680110a0600840d980f3099900760098039003a140400284fb00660c9c24a401d8d6600aa009c01309f6007c38e819909aa1402009c3d9071e1b2c2668013003a140a009c631071e15641ad8311092a) (q (ReplayFast.packedGroup 2 0x119c30485010bca1acc26b4005800601bc00084f9000a135c0038501006e140c0ba840f0bea1caa003c00300de0322002c001033e1ac428084f90c12117c2088717000700241c8800d001e001c00186d107ae1404002801909f5000e0038009001e000c280800d07ae0caa001c007002618fc00140078002) (ReplayFast.packedGroup 0 0x1e000c037800109f200142668175082e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12225 : (runProg 5 (evenMask 217) (s12225,get4 s12225 0) p12225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h27 h28 h30 h56 h64 h76 h79 h84 h90 h91 h100 h107 h110 h117 h118 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u43 := (R (R (R (R (R Z5162 u20 20) u56 56) u84 84) u107 107) u120 120)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s12225 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u100 Z1749 100),Z3495,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z490 u76 76) u90 90),(R u121 Z2128 121),Z3885,(R (R Z490 u76 76) u90 90)⟩,⟨(R u26 Z884 26),Z2485,(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120),(R u26 Z884 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2956 121),(R (R Z5872 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1859 100),Z3589,(R u65 Z70 65)⟩,⟨(R (R Z647 u69 69) u79 79),(R u43 Z2248 43),(R (R Z4976 u56 56) u120 120),(R (R Z647 u69 69) u79 79)⟩,⟨(R u117 Z1053 117),Z2576,(R (R Z5289 u56 56) u120 120),(R u117 Z1053 117)⟩,⟨(R u126 Z1541 126),Z3120,(R Z6839 u28 28),(R u126 Z1541 126)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1957,Z3733,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z701 u110 110),Z2334,(R (R Z5068 u20 20) u84 84),(R Z701 u110 110)⟩,⟨(R Z1127 u118 118),Z2694,(R (R Z5578 u56 56) u120 120),(R Z1127 u118 118)⟩,⟨(R (R Z1604 u79 79) u91 91),Z3246,(R Z7449 u28 28),(R (R Z1604 u79 79) u91 91)⟩⟩,⟨⟨(R u71 Z369 71),(R u100 Z2057 100),Z3860,(R u71 Z369 71)⟩,⟨Z800,Z2401,(R (R Z5142 u20 20) u84 84),Z800⟩,⟨Z1182,(R Z2851 u53 53),(R (R Z5765 u56 56) u120 120),Z1182⟩,⟨Z1654,Z3326,(R Z7766 u28 28),Z1654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1755,Z3545,(R u65 Z31 65)⟩,⟨(R u12 Z561 12),Z2164,(R (R Z4908 u20 20) u84 84),(R u12 Z561 12)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2504 u110 110),Z5228,(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1469 u25 25) u30 30),(R u121 Z2963 121),(R Z6555 u28 28),(R (R Z1469 u25 25) u30 30)⟩⟩,⟨⟨(R Z268 u5 5),(R u100 Z1866 100),Z3615,(R Z268 u5 5)⟩,⟨Z653,(R u12 Z2255 12),(R (R Z5018 u56 56) u120 120),Z653⟩,⟨(R u117 Z1064 117),(R Z2608 u118 118),(R (R Z5300 u56 56) u120 120),(R u117 Z1064 117)⟩,⟨(R u27 Z1554 27),(R u62 Z3181 62),(R (R (R Z7043 u11 11) u28 28) u75 75),(R u27 Z1554 27)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z1976 u110 110) u118 118),Z3756,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u7 Z713 7),(R (R Z2345 u110 110) u125 125),(R (R Z5105 u20 20) u84 84),(R u7 Z713 7)⟩,⟨(R u7 Z1141 7),(R u117 Z2757 117),(R (R Z5651 u56 56) u120 120),(R u7 Z1141 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3259 u125 125),(R Z7529 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R u100 Z2069 100),Z3866,(R u65 Z422 65)⟩,⟨(R u1 Z817 1),(R u43 Z2413 43),(R (R Z5150 u20 20) u84 84),(R u1 Z817 1)⟩,⟨Z1222,(R u117 Z2865 117),(R (R Z5776 u56 56) u120 120),Z1222⟩,⟨Z1658,Z3341,Z1658,Z1658⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1765,Z3564,(R u1 Z38 1)⟩,⟨Z609,Z2186,(R (R Z4914 u20 20) u84 84),Z609⟩,⟨(R (R Z916 u84 84) u90 90),(R u121 (R u117 Z2538 117) 121),Z5260,(R (R Z916 u84 84) u90 90)⟩,⟨Z1487,(R u126 (R u121 Z2997 121) 126),(R (R Z6748 u11 11) u75 75),Z1487⟩⟩,⟨⟨Z289,(R u117 Z1900 117),Z3708,Z289⟩,⟨(R Z676 u30 30),Z2280,(R (R Z5048 u56 56) u120 120),(R Z676 u30 30)⟩,⟨Z1077,Z2646,Z5534,Z1077⟩,⟨(R u27 Z1560 27),(R u126 Z3203 126),(R (R (R Z7192 u11 11) u28 28) u75 75),(R u27 Z1560 27)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z2012 71),Z3776,(R u7 Z342 7)⟩,⟨(R u12 Z770 12),(R u62 Z2356 62),(R (R Z5117 u20 20) u84 84),(R u12 Z770 12)⟩,⟨(R u71 Z1163 71),(R (R (R u117 Z2767 117) u118 118) u125 125),Z5715,(R u71 Z1163 71)⟩,⟨Z1635,(R u126 Z3293 126),(R Z7595 u28 28),Z1635⟩⟩,⟨⟨(R u26 Z446 26),Z2083,Z3875,(R u26 Z446 26)⟩,⟨(R u65 Z843 65),Z2441,(R (R Z5165 u20 20) u84 84),(R u65 Z843 65)⟩,⟨(R u121 Z1280 121),(R u57 Z2943 57),Z5821,(R u121 Z1280 121)⟩,⟨(R u65 Z1703 65),Z3376,(R u65 Z1703 65),(R u65 Z1703 65)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z1849 100),Z3572,(R u65 Z65 65)⟩,⟨Z632,(R (R u43 (R Z2212 u11 11) 43) u59 59),Z4926,Z632⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2560,(R (R Z5274 u56 56) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1498 u125 125),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z6753 u11 11) u75 75),(R Z1498 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),(R u117 Z1914 117),Z3718,(R Z294 u69 69)⟩,⟨Z683,Z2316,(R (R Z5062 u20 20) u84 84),Z683⟩,⟨Z1108,Z2663,(R (R Z5563 u56 56) u120 120),Z1108⟩,⟨Z1588,(R (R Z3232 u59 59) u64 64),(R (R (R Z7248 u11 11) u28 28) u75 75),Z1588⟩⟩,⟨⟨(R u71 Z364 71),(R u71 Z2019 71),Z3833,(R u71 Z364 71)⟩,⟨(R u12 Z777 12),(R u62 Z2364 62),(R (R Z5126 u20 20) u84 84),(R u12 Z777 12)⟩,⟨(R u71 Z1171 71),(R u62 Z2790 62),(R (R Z5735 u56 56) u120 120),(R u71 Z1171 71)⟩,⟨Z1641,(R u126 Z3306 126),(R Z7737 u28 28),Z1641⟩⟩,⟨⟨(R u26 Z459 26),(R u121 Z2115 121),Z3880,(R u26 Z459 26)⟩,⟨Z859,(R (R Z2453 u79 79) u107 107),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120),Z859⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2951 121),(R (R Z5840 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z1729,Z3446,Z1729,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u100 Z1751 100),Z3505,(R u65 Z21 65)⟩,⟨(R (R Z492 u76 76) u90 90),(R Z2157 u58 58),Z3886,(R (R Z492 u76 76) u90 90)⟩,⟨(R Z887 u20 20),Z2487,(R (R (R (R Z5191 u20 20) u56 56) u84 84) u120 120),(R Z887 u20 20)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R u121 Z2957 121),(R Z5915 u28 28),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u100 Z1860 100),Z3591,(R u65 Z71 65)⟩,⟨(R (R Z649 u69 69) u79 79),(R u43 (R u12 Z2249 12) 43),Z4978,(R (R Z649 u69 69) u79 79)⟩,⟨(R u117 Z1056 117),Z2579,Z5291,(R u117 Z1056 117)⟩,⟨(R u126 Z1542 126),(R u62 (R u57 Z3125 57) 62),(R Z6844 u28 28),(R u126 Z1542 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1971 u110 110) u118 118),Z3735,(R u71 Z321 71)⟩,⟨(R Z702 u110 110),Z2336,(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120),(R Z702 u110 110)⟩,⟨(R Z1128 u118 118),(R u100 Z2695 100),(R (R Z5585 u56 56) u120 120),(R Z1128 u118 118)⟩,⟨(R (R Z1605 u79 79) u91 91),Z3256,(R Z7451 u28 28),(R (R Z1605 u79 79) u91 91)⟩⟩,⟨⟨(R u71 Z370 71),Z2058,Z3861,(R u71 Z370 71)⟩,⟨Z804,(R u43 Z2402 43),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120),Z804⟩,⟨(R Z1203 u20 20),(R u117 Z2862 117),Z5766,(R Z1203 u20 20)⟩,⟨Z1655,Z3333,(R Z7768 u28 28),Z1655⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1756,Z3546,(R u65 Z32 65)⟩,⟨(R u12 Z564 12),Z2177,(R (R Z4910 u20 20) u84 84),(R u12 Z564 12)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2506 u110 110),(R (R Z5232 u56 56) u120 120),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1470 u25 25) u30 30),(R (R u121 Z2964 121) u125 125),(R Z6563 u28 28),(R (R Z1470 u25 25) u30 30)⟩⟩,⟨⟨Z286,(R u100 Z1870 100),Z3616,Z286⟩,⟨Z654,(R u12 Z2258 12),(R (R Z5033 u56 56) u120 120),Z654⟩,⟨(R u117 Z1067 117),(R Z2611 u118 118),(R (R Z5304 u56 56) u120 120),(R u117 Z1067 117)⟩,⟨Z1557,(R u62 Z3182 62),(R (R Z7049 u11 11) u75 75),Z1557⟩⟩,⟨⟨(R u7 Z336 7),Z1977,Z3760,(R u7 Z336 7)⟩,⟨(R u7 Z714 7),(R (R Z2346 u110 110) u125 125),(R (R Z5109 u20 20) u84 84),(R u7 Z714 7)⟩,⟨(R u7 Z1148 7),(R u117 Z2761 117),Z5709,(R u7 Z1148 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3260 u125 125),Z7543,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z2071,Z3868,(R u65 Z430 65)⟩,⟨(R u1 Z821 1),Z2429,(R (R Z5151 u20 20) u84 84),(R u1 Z821 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R u117 Z2866 117),(R (R Z5780 u56 56) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u1 Z1678 1),Z3355,(R u1 Z1678 1),(R u1 Z1678 1)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u100 Z1792 100),Z3566,(R u1 Z41 1)⟩,⟨(R Z620 u5 5),(R Z2187 u110 110),(R (R Z4915 u20 20) u84 84),(R Z620 u5 5)⟩,⟨Z917,(R u121 (R u117 Z2544 117) 121),(R (R Z5265 u56 56) u120 120),Z917⟩,⟨(R Z1495 u125 125),(R u121 Z3045 121),(R (R Z6749 u11 11) u75 75),(R Z1495 u125 125)⟩⟩,⟨⟨Z291,(R u117 Z1903 117),Z3713,Z291⟩,⟨(R Z677 u30 30),(R u100 Z2282 100),(R (R Z5055 u56 56) u120 120),(R Z677 u30 30)⟩,⟨Z1082,Z2660,Z5543,Z1082⟩,⟨(R u27 Z1566 27),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R (R Z7198 u11 11) u75 75),(R u27 Z1566 27)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z2013 71),Z3820,(R u7 Z343 7)⟩,⟨(R u12 Z771 12),(R u62 Z2358 62),(R (R Z5121 u20 20) u84 84),(R u12 Z771 12)⟩,⟨(R u71 Z1165 71),(R (R (R u117 Z2769 117) u118 118) u125 125),Z5725,(R u71 Z1165 71)⟩,⟨Z1637,(R u126 Z3294 126),(R Z7648 u28 28),Z1637⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R u57 (R u43 Z2086 43) 57),Z3876,(R u26 (R u12 Z452 12) 26)⟩,⟨(R u65 Z845 65),(R (R Z2449 u79 79) u107 107),(R (R (R (R Z5169 u20 20) u56 56) u84 84) u120 120),(R u65 Z845 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R u57 Z2945 57),(R (R Z5829 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1706,Z3382,Z1706,Z1706⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u100 Z1856 100),Z3574,(R u65 Z66 65)⟩,⟨Z635,Z2242,Z4929,Z635⟩,⟨Z1023,Z2567,Z5275,Z1023⟩,⟨(R u126 Z1530 126),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z6754 u11 11) u28 28) u75 75),(R u126 Z1530 126)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1919 u69 69),Z3719,(R Z295 u69 69)⟩,⟨Z684,Z2318,(R (R Z5063 u20 20) u84 84),Z684⟩,⟨Z1114,Z2664,Z5565,Z1114⟩,⟨Z1594,(R (R Z3233 u59 59) u64 64),(R (R (R Z7253 u11 11) u28 28) u75 75),Z1594⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z2021 71),Z3835,(R u71 Z365 71)⟩,⟨Z782,(R u62 Z2365 62),(R (R Z5138 u20 20) u84 84),Z782⟩,⟨(R u71 Z1172 71),(R u62 Z2792 62),Z5736,(R u71 Z1172 71)⟩,⟨Z1642,(R Z3315 u120 120),(R Z7752 u28 28),Z1642⟩⟩,⟨⟨Z484,(R u121 Z2117 121),Z3881,Z484⟩,⟨Z864,Z2454,(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120),Z864⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R u121 Z2952 121),(R (R Z5844 u56 56) u120 120),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u100 Z1741 100),Z3452,(R u100 Z1741 100),(R u100 Z1741 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z1752 100),Z3519,(R u65 Z22 65)⟩,⟨(R u12 Z557 12),(R Z2159 u58 58),(R (R Z4904 u20 20) u84 84),(R u12 Z557 12)⟩,⟨Z897,(R Z2501 u110 110),Z5225,Z897⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u121 Z2961 121),Z5947,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u100 Z1861 100),Z3593,(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R Z651 u69 69) u79 79),(R u43 (R u12 Z2252 12) 43),(R (R Z4988 u56 56) u120 120),(R (R Z651 u69 69) u79 79)⟩,⟨(R u117 Z1058 117),(R Z2581 u58 58),(R (R Z5295 u56 56) u120 120),(R u117 Z1058 117)⟩,⟨(R u126 Z1546 126),(R u62 (R u57 Z3130 57) 62),(R Z6999 u28 28),(R u126 Z1546 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1974 u110 110) u118 118),Z3737,(R u71 Z322 71)⟩,⟨(R Z703 u110 110),(R (R Z2342 u110 110) u125 125),(R (R Z5072 u20 20) u84 84),(R Z703 u110 110)⟩,⟨(R u7 Z1132 7),(R u100 Z2706 100),(R (R Z5629 u56 56) u120 120),(R u7 Z1132 7)⟩,⟨Z1606,Z3257,(R Z7522 u28 28),Z1606⟩⟩,⟨⟨(R u1 Z392 1),(R u100 Z2061 100),Z3863,(R u1 Z392 1)⟩,⟨(R (R Z805 u76 76) u79 79),Z2404,(R (R Z5147 u20 20) u84 84),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u117 Z2863 117),(R (R Z5771 u56 56) u120 120),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1656,Z3337,Z7812,Z1656⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1757,Z3550,(R u65 Z33 65)⟩,⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R Z2183 u110 110),(R (R Z4911 u20 20) u84 84),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨(R (R Z914 u84 84) u90 90),Z2507,Z5234,(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1472 u25 25) u30 30),(R u126 (R u121 Z2992 121) 126),(R (R Z6731 u11 11) u75 75),(R (R Z1472 u25 25) u30 30)⟩⟩,⟨⟨Z287,Z1871,Z3619,Z287⟩,⟨Z663,(R u12 Z2261 12),(R (R Z5039 u56 56) u120 120),Z663⟩,⟨(R Z1070 u69 69),Z2620,(R (R Z5311 u56 56) u120 120),(R Z1070 u69 69)⟩,⟨(R u27 Z1558 27),(R u62 Z3191 62),Z7064,(R u27 Z1558 27)⟩⟩,⟨⟨(R u7 Z337 7),(R u7 Z1997 7),Z3762,(R u7 Z337 7)⟩,⟨Z758,(R u62 Z2351 62),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120),Z758⟩,⟨(R u71 Z1158 71),(R u117 Z2764 117),Z5710,(R u71 Z1158 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3261 u125 125),(R Z7588 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R u100 Z2074 100),Z3873,(R u65 Z431 65)⟩,⟨(R u1 Z823 1),Z2430,(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120),(R u1 Z823 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z2876 u120 120),(R (R Z5787 u56 56) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u65 Z1692 65),Z3357,(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z1794 100),Z3569,(R u1 Z43 1)⟩,⟨(R Z625 u5 5),(R Z2188 u110 110),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120),(R Z625 u5 5)⟩,⟨(R (R Z940 u3 3) u20 20),(R u121 (R u117 Z2550 117) 121),Z5269,(R (R Z940 u3 3) u20 20)⟩,⟨(R Z1496 u125 125),(R u121 Z3055 121),(R (R Z6750 u11 11) u75 75),(R Z1496 u125 125)⟩⟩,⟨⟨Z292,(R u117 Z1905 117),Z3715,Z292⟩,⟨Z679,(R u100 Z2285 100),(R (R Z5059 u20 20) u84 84),Z679⟩,⟨Z1088,Z2661,(R (R Z5548 u56 56) u120 120),Z1088⟩,⟨Z1581,Z3211,(R (R Z7211 u11 11) u75 75),Z1581⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z2016 71),Z3823,(R u71 Z362 71)⟩,⟨Z772,(R u62 Z2360 62),(R (R Z5122 u20 20) u84 84),Z772⟩,⟨(R u71 Z1167 71),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z5729 u56 56) u120 120),(R u71 Z1167 71)⟩,⟨Z1639,(R u126 Z3302 126),(R Z7693 u28 28),Z1639⟩⟩,⟨⟨(R u12 Z453 12),(R u57 Z2089 57),Z3878,(R u12 Z453 12)⟩,⟨(R u65 Z847 65),(R (R Z2450 u79 79) u107 107),(R (R Z5171 u20 20) u84 84),(R u65 Z847 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59),(R (R Z5835 u56 56) u120 120),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z1712,Z3388,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u100 Z1857 100),Z3575,(R u65 Z68 65)⟩,⟨Z644,(R u43 Z2245 43),(R (R Z4934 u56 56) u120 120),Z644⟩,⟨(R (R Z1046 u5 5) u53 53),Z2572,Z5276,(R (R Z1046 u5 5) u53 53)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R Z6755 u11 11) u75 75),(R u126 Z1535 126)⟩⟩,⟨⟨(R Z296 u69 69),Z1951,Z3722,(R Z296 u69 69)⟩,⟨Z689,Z2320,(R (R Z5065 u20 20) u84 84),Z689⟩,⟨(R Z1124 u118 118),Z2666,(R (R Z5569 u56 56) u120 120),(R Z1124 u118 118)⟩,⟨(R (R Z1600 u79 79) u91 91),(R (R Z3234 u59 59) u64 64),(R (R (R Z7255 u11 11) u28 28) u75 75),(R (R Z1600 u79 79) u91 91)⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z2023 71),Z3858,(R u71 Z366 71)⟩,⟨Z798,(R u62 Z2367 62),(R (R Z5140 u20 20) u84 84),Z798⟩,⟨(R u71 Z1174 71),Z2825,(R (R Z5740 u56 56) u120 120),(R u71 Z1174 71)⟩,⟨Z1644,Z3323,(R Z7759 u28 28),Z1644⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R u121 Z2119 121),Z3882,(R (R Z487 u76 76) u90 90)⟩,⟨(R u26 Z873 26),(R Z2475 u64 64),(R (R Z5182 u20 20) u84 84),(R u26 Z873 26)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R u121 Z2953 121),(R (R Z5851 u56 56) u120 120),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩,⟨Z1743,Z3456,Z1743,Z1743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u100 Z1753 100),Z3522,(R u65 Z23 65)⟩,⟨(R u12 Z559 12),(R Z2161 u58 58),(R (R Z4907 u20 20) u84 84),(R u12 Z559 12)⟩,⟨Z909,(R Z2503 u110 110),Z5227,Z909⟩,⟨Z1447,(R u121 Z2962 121),(R Z6130 u28 28),Z1447⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R u100 Z1862 100),Z3614,(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z652,Z2254,Z4990,Z652⟩,⟨(R u117 Z1062 117),(R Z2607 u118 118),Z5296,(R u117 Z1062 117)⟩,⟨Z1553,(R u62 (R u57 Z3131 57) 62),(R (R Z7038 u11 11) u75 75),Z1553⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1975 u110 110) u118 118),Z3739,(R u71 Z332 71)⟩,⟨(R Z704 u110 110),(R (R Z2344 u110 110) u125 125),(R (R Z5102 u20 20) u84 84),(R Z704 u110 110)⟩,⟨(R u7 Z1139 7),(R (R Z2714 u84 84) u120 120),(R (R Z5635 u56 56) u120 120),(R u7 Z1139 7)⟩,⟨Z1614,(R Z3258 u125 125),(R Z7527 u28 28),Z1614⟩⟩,⟨⟨(R u65 Z418 65),(R u100 Z2067 100),Z3864,(R u65 Z418 65)⟩,⟨(R u1 Z814 1),(R u43 Z2407 43),(R (R Z5149 u20 20) u84 84),(R u1 Z814 1)⟩,⟨Z1210,(R u117 Z2864 117),Z5773,Z1210⟩,⟨Z1657,Z3339,Z7814,Z1657⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1758,Z3563,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z599,(R Z2185 u110 110),(R (R Z4913 u20 20) u84 84),Z599⟩,⟨(R Z915 u90 90),(R u57 Z2509 57),(R (R Z5244 u56 56) u120 120),(R Z915 u90 90)⟩,⟨Z1485,(R u126 (R u121 Z2996 121) 126),Z6732,Z1485⟩⟩,⟨⟨Z288,Z1899,Z3620,Z288⟩,⟨(R Z675 u30 30),(R u100 Z2279 100),(R (R Z5044 u56 56) u120 120),(R Z675 u30 30)⟩,⟨Z1076,Z2632,(R (R Z5518 u56 56) u120 120),Z1076⟩,⟨(R u27 Z1559 27),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z7184 u11 11) u75 75),(R u27 Z1559 27)⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z2007 71),Z3763,(R u7 Z341 7)⟩,⟨Z761,(R u62 Z2354 62),(R (R Z5114 u20 20) u84 84),Z761⟩,⟨(R u71 Z1161 71),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z5714 u56 56) u120 120),(R u71 Z1161 71)⟩,⟨Z1633,(R u126 Z3291 126),(R Z7593 u28 28),Z1633⟩⟩,⟨⟨Z440,(R Z2080 u120 120),Z3874,Z440⟩,⟨(R u65 Z840 65),Z2435,(R (R Z5156 u20 20) u84 84),(R u65 Z840 65)⟩,⟨(R u121 Z1279 121),(R u57 Z2942 57),(R (R Z5820 u56 56) u120 120),(R u121 Z1279 121)⟩,⟨(R u65 Z1698 65),Z3373,(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z1797 100),Z3570,(R u65 Z63 65)⟩,⟨Z631,(R (R u43 Z2210 43) u59 59),(R (R Z4920 u20 20) u84 84),Z631⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u121 (R u117 Z2551 117) 121),Z5270,(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1497 u125 125),Z3071,(R (R Z6752 u11 11) u75 75),(R Z1497 u125 125)⟩⟩,⟨⟨Z293,(R u117 Z1911 117),Z3716,Z293⟩,⟨Z680,Z2295,(R (R Z5060 u20 20) u84 84),Z680⟩,⟨Z1105,Z2662,Z5560,Z1105⟩,⟨Z1583,Z3231,(R (R Z7244 u11 11) u75 75),Z1583⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z2018 71),Z3824,(R u71 Z363 71)⟩,⟨Z774,(R u62 Z2362 62),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120),Z774⟩,⟨(R u71 Z1169 71),(R u62 Z2789 62),Z5730,(R u71 Z1169 71)⟩,⟨Z1640,(R u126 Z3303 126),(R Z7736 u28 28),Z1640⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R u57 (R u43 Z2095 43) 57),Z3879,(R u26 (R u12 Z456 12) 26)⟩,⟨(R u65 Z849 65),(R (R Z2452 u79 79) u107 107),(R (R Z5172 u20 20) u84 84),(R u65 Z849 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R u121 Z2949 121),(R (R Z5836 u56 56) u120 120),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z1718,Z3433,Z1718,Z1718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z1858 100),Z3579,(R u65 Z69 65)⟩,⟨(R (R Z646 u69 69) u79 79),(R u43 (R u12 Z2246 12) 43),Z4966,(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1047 u5 5) u53 53),Z2573,Z5285,(R (R Z1047 u5 5) u53 53)⟩,⟨(R u126 Z1536 126),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z6760 u11 11) u75 75),(R u126 Z1536 126)⟩⟩,⟨⟨(R u7 Z314 7),Z1954,Z3724,(R u7 Z314 7)⟩,⟨Z692,Z2321,(R (R Z5066 u20 20) u84 84),Z692⟩,⟨(R Z1126 u118 118),Z2668,(R (R Z5574 u56 56) u120 120),(R Z1126 u118 118)⟩,⟨(R (R Z1602 u79 79) u91 91),Z3245,(R (R Z7261 u11 11) u75 75),(R (R Z1602 u79 79) u91 91)⟩⟩,⟨⟨(R u71 Z368 71),Z2030,Z3859,(R u71 Z368 71)⟩,⟨Z799,(R u62 Z2368 62),(R (R Z5141 u20 20) u84 84),Z799⟩,⟨(R u71 Z1175 71),(R (R Z2848 u53 53) u56 56),Z5761,(R u71 Z1175 71)⟩,⟨Z1653,Z3325,(R Z7761 u28 28),Z1653⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R u121 Z2126 121),Z3883,(R (R Z489 u76 76) u90 90)⟩,⟨(R u26 Z882 26),(R Z2477 u64 64),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120),(R u26 Z882 26)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u121 Z2955 121),(R (R Z5867 u56 56) u120 120),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z1746,Z3472,Z1746,Z1746⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12225 ok12225)
