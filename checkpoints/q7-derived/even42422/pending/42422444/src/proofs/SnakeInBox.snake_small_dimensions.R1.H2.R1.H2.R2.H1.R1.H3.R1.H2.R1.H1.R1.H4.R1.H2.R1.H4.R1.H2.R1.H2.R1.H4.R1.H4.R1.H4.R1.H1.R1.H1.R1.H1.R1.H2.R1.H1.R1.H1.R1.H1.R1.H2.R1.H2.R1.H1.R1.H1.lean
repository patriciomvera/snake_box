import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s28108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879282806915083) (lf 57349) (lf 57349)) (node (lf 11611234467) (lf 954875281658249292) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 116556688949302) (lf 7449862223) (lf 7449862223)) (node (lf 136905775456441) (lf 114360215797796) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112711552966797) (lf 1008911876090232843) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995960976) (lf 1008908577555300392) (lf 105564995960976) (lf 105564995960976)) (node (lf 135254830104774) (lf 116561118134336) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162407) (lf 6272640659568023879692) (lf 3162407) (lf 3162407))) (node (node (lf 954846693886673028) (lf 85772107956248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 864796144299262110) (lf 864785693166534700) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490641) (lf 981901273710936148) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490133) (lf 1044939579503476798) (lf 3490133) (lf 3490133))) (node (node (lf 999903581552459926) (lf 1035911485635477528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15503794375) (lf 1008916274136809524) (lf 15503794375) (lf 15503794375)) (node (lf 130857723248842) (lf 747687706351681572) (lf 130857723248842) (lf 130857723248842)) (lf 94567060045835))) (node (node (node (lf 1335431) (lf 116553870114827) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 119857237442650) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 126452293746742) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007277) (lf 107763951239216) (lf 2007277) (lf 2007277))) (node (node (lf 1433739) (lf 13690830855) (lf 1433739) (lf 1433739)) (node (lf 11363716796102272647188) (lf 112156897542184) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12691900407449987481624) (lf 8043699260418551283784) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3522861) (lf 693635712381304852) (lf 3522861) (lf 3522861))) (node (node (lf 5972893719) (lf 8264916047727113371672) (lf 5972893719) (lf 5972893719)) (node (lf 869299194305118384) (lf 8043735273822407524396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 1117009264277127252) (lf 57731139018789) (lf 57731139018789)) (lf 3440993)) (node (node (lf 11476967587) (lf 1116987276057837612) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098593321030) (lf 1117009263874179124) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16040911055) (lf 1103509465343000646) (lf 16040911055) (lf 16040911055)) (lf 1116976279532273688))) (node (node (node (lf 13221601413) (lf 109960223064118) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 94561624227880) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 8043735281518988918842) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 127556100358206) (lf 3260675) (lf 3260675))) (node (node (lf 14026940557) (lf 119853479051275) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 136347495727144) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489179290) (lf 1035937872303915080) (lf 122060489179290) (lf 122060489179290)) (node (lf 3473719) (lf 8560036937906308562980) (lf 3473719) (lf 3473719))) (node (node (lf 120409073885339) (lf 83571339870232) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 11543543852) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 136354475212896) (lf 131407277777095) (lf 131407277777095)) (lf 3309935)) (node (node (lf 55528894275589) (lf 105563585773622) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 1032244) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 84672327663636) (lf 2007251) (lf 2007251)) (lf 123155772432480))) (node (node (node (lf 614411) (lf 9060728886) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 123151745187880) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 12483280954) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 127557308317776) (lf 3260687) (lf 3260687))) (node (node (lf 12013756563) (lf 136348502524004) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 837764092583657516) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195727) (lf 981896875664425036) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 855785095410728998) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 918836583665713204) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500754985) (lf 16443031590) (lf 66527500754985) (lf 66527500754985)) (lf 3219847)) (node (node (lf 1035923583015338118) (lf 1035930179346415674) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 1116998268757737526) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523817079) (lf 114359276273686) (lf 8523817079) (lf 8523817079)) (lf 9060515880)))) (node (node (node (node (lf 155659) (lf 11543085067) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 13691486284) (lf 12550758563) (lf 12550758563)) (node (lf 16040730831) (lf 1117012562409111606) (lf 16040730831) (lf 16040730831)) (node (lf 1121531563521933496) (lf 96768163708966) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7527046286980976582794) (lf 12886040640) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 102263037575208) (lf 3959857203) (lf 3959857203)) (node (lf 135254830006422) (lf 119859653066816) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326247) (lf 7010528436916257636364) (lf 3326247) (lf 3326247))) (node (node (lf 30238650343447) (lf 1035913686403563544) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565935485086) (lf 7822320301741961707564) (lf 105565935485086) (lf 105565935485086)) (node (lf 17181712592) (lf 1008922871475208276) (lf 17181712592) (lf 17181712592)) (node (lf 3359067) (lf 7674728344649111994430) (lf 3359067) (lf 3359067))) (node (node (lf 6509764625) (lf 102265050841128) (lf 6509764625) (lf 6509764625)) (node (lf 1646665) (lf 109959619084340) (lf 1646665) (lf 1646665)) (node (lf 130857051963562) (lf 909817292937314340) (lf 130857051963562) (lf 130857051963562)) (lf 83571943833624))) (node (node (node (lf 1597579) (lf 6711312395) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 1117015863360159840) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573321) (lf 7379562422871689527354) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438225983) (lf 127555160834096) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695879) (lf 1008922873824018516) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 1008922871206674472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 8043735289215570313288) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260721) (lf 101165002588180) (lf 3260721) (lf 3260721))) (node (node (lf 101165338640532) (lf 9150359763266782461976) (lf 101165338640532) (lf 101165338640532)) (node (lf 1153027620096901296) (lf 116559775957036) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678058756990325784612) (lf 1008926171754922074) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391845)) (node (node (lf 12013854883) (lf 105563585773620) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 123152013983796) (lf 128107132035269) (lf 128107132035269)) (node (lf 974947) (lf 1103512766159634536) (lf 974947) (lf 974947)) (lf 94568470110252))) (node (node (node (lf 882795696851353733) (lf 116557292929078) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 4228243499) (lf 981879282806915112) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 9150539925943575281722) (lf 1794259) (lf 1794259)) (node (lf 3514795) (lf 13154058308) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 123152013983755) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 16643981352) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 126457259802696) (lf 6241869901) (lf 6241869901)) (node (lf 3440955) (lf 8191120070829955956772) (lf 3440955) (lf 3440955))) (node (node (lf 8043492070650799079562) (lf 102264782405656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042054213) (lf 136350985551916) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 126452293746788) (lf 131407143297191) (lf 131407143297191)) (lf 3391859)) (node (node (lf 11074289796) (lf 123155772080182) (lf 11074289796) (lf 11074289796)) (node (lf 14698504387) (lf 954865381221548086) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 96766955749396) (lf 2023603) (lf 2023603)) (lf 1277963))) (node (node (node (lf 1663115) (lf 954865384644313146) (lf 1663115) (lf 1663115)) (node (lf 35737416622125) (lf 102258474139688) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726246480931749908) (lf 109964048269376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211543) (lf 6051207673089068548108) (lf 3211543) (lf 3211543))) (node (node (lf 46732801122323) (lf 1117019160485757030) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559197) (lf 94564711317548) (lf 12953559197) (lf 12953559197)) (node (lf 14967070927) (lf 981896877409255500) (lf 14967070927) (lf 14967070927)) (node (lf 3162443) (lf 7674737338654227218470) (lf 3162443) (lf 3162443))) (node (node (lf 778271) (lf 8265123213309972791320) (lf 778271) (lf 778271)) (node (lf 1630279) (lf 102261292744756) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 16443277380) (lf 66527500509225) (lf 66527500509225)) (lf 3441021)) (node (node (lf 57727649128485) (lf 900825489059938368) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724033677) (lf 954875276826345526) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 107762474844186) (lf 8523800631) (lf 8523800631)) (lf 1105960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060139060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 116558702346324) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1117015860944044086) (lf 14966972615) (lf 14966972615)) (node (lf 1007725) (lf 114360350015526) (lf 1007725) (lf 1007725))) (node (node (lf 385035) (lf 954873077803057163) (lf 385035) (lf 385035)) (node (lf 3691405347) (lf 105559827677224) (lf 3691405347) (lf 3691405347)) (node (lf 53332287332377) (lf 1035933474257403968) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 792710506137124876) (lf 3195179) (lf 3195179))) (node (node (lf 10256632915856673923078) (lf 83566373699608) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 175926223028272) (lf 9150485875051465343020) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1008922873220038740) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 1044939574134636606) (lf 3490139) (lf 3490139))) (node (node (lf 1297089473536049168) (lf 123155772080168) (lf 1297089473536049168) (lf 1297089473536049168)) (node (lf 48933703852103) (lf 112156897542196) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 1044925281758674980) (lf 7315497005) (lf 7315497005)) (lf 918817895927611416))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 136349911810148) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 864793389747929146) (lf 123709085524113) (lf 123709085524113)) (node (lf 14093884496544365527102) (lf 13960151120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7600842271574581133446) (lf 116554944118795) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184537) (lf 1117009263874179112) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357895706) (lf 9150539933640156676168) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391797) (lf 8191291198819703324692) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 83569595023384) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 981879283478380588) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 136354072559706) (lf 61029942616103) (lf 61029942616103)) (lf 3539301)) (node (node (lf 8338730055520019054755) (lf 119857237147700) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127557309112518) (lf 123153758814260) (lf 127557309112518) (lf 127557309112518)) (node (lf 1007699) (lf 93467883945996) (lf 1007699) (lf 1007699)) (lf 10469425163))) (node (node (node (lf 581639) (lf 9060515894) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 11543085096) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 981886981804605498) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 114362497499206) (lf 3195149) (lf 3195149))) (node (node (lf 5570224147) (lf 123154363039840) (lf 5570224147) (lf 5570224147)) (node (lf 105015911276699) (lf 918828887084269612) (lf 105015911276699) (lf 105015911276699)) (node (lf 12839366271999406669900) (lf 8043735291414593568844) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3375425) (lf 855785095276511268) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186389) (lf 7822320290746845429784) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853827) (lf 109955995058228) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076843046387410583718) (lf 15436071014) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375481)) (node (node (lf 56628540153895) (lf 10470015030) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162635) (lf 1116994970222805046) (lf 59928820162635) (lf 59928820162635)) (node (lf 1108019663920054450) (lf 9932832788) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 10470088830))) (node (node (node (lf 81000834017446539126980612) (lf 102261292744715) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 119852807667752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134154714497172) (lf 8043699256020504772672) (lf 134154714497172) (lf 134154714497172)) (node (lf 3326231) (lf 7010456379322219577356) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235091) (lf 16644137080) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 7084387488397454164012) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338141) (lf 1008918475173527628) (lf 6510338141) (lf 6510338141)) (node (lf 3490125) (lf 828759099868315690) (lf 3490125) (lf 3490125))) (node (node (lf 6375596055) (lf 1008889886126374936) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 918839882200645684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249672) (lf 2007128) (lf 15638249672) (lf 15638249672)) (lf 3359103)) (node (node (lf 1333122667527872548) (lf 1008911880117026880) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 1062963875027697804) (lf 13690830902) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023655) (lf 127553684439066) (lf 2023655) (lf 2023655)) (lf 9060728872)))) (node (node (node (node (lf 1335429) (lf 109960223064116) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 116558702559316) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412361) (lf 136347495727158) (lf 53331750412361) (lf 53331750412361)) (node (lf 1711434936395595868) (lf 107763548586026) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302673) (lf 981896874993221639) (lf 1302673) (lf 1302673)) (node (lf 102266595197074) (lf 13422362664) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769417) (lf 136352327729216) (lf 66526963769417) (lf 66526963769417)) (node (lf 3375405) (lf 855760900920426508) (lf 3375405) (lf 3375405))) (node (node (lf 711652314142883974) (lf 7379472332187444281368) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 141300197744825) (lf 8265060173910305767468) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930430972003) (lf 126458065109076) (lf 59930430972003) (lf 59930430972003)) (node (lf 3277151) (lf 1044943972181147718) (lf 3277151) (lf 3277151))) (node (node (lf 2885984291) (lf 136349911810088) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 1008922871206674484) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 12349038680) (lf 1957999) (lf 1957999)) (lf 83571944226840))) (node (node (node (lf 4630618117) (lf 102263641554998) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 16644276344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 900822188511789114) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 107764890763326) (lf 17248821441) (lf 17248821441))) (node (node (lf 401425) (lf 116557293273172) (lf 401425) (lf 401425)) (node (lf 16644513944) (lf 123152013983784) (lf 16644513944) (lf 16644513944)) (node (lf 122610245001371) (lf 1008916274405441608) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 6272631660065350516762) (lf 3522869) (lf 3522869))) (node (node (lf 102815008792731) (lf 954846689523843096) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235342531) (lf 123156845821996) (lf 15235342531) (lf 15235342531)) (node (lf 108203214755541699262988326) (lf 1117015860944076896) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)) (node (node (lf 55528357437477) (lf 1278004) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 8456536116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 108861046964236) (lf 679987) (lf 679987)) (lf 105563586388032))) (node (node (node (lf 1138699) (lf 442379) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 105557411659816) (lf 16040468655) (lf 16040468655)) (node (lf 51132995624981) (lf 1008908579568877626) (lf 51132995624981) (lf 51132995624981)) (node (lf 3326221) (lf 13556711498) (lf 3326221) (lf 3326221))) (node (node (lf 14161191059) (lf 819207) (lf 14161191059) (lf 14161191059)) (node (lf 855787295844221082) (lf 1035922479140732972) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 116561923440716) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522881) (lf 855774095059959844) (lf 3522881) (lf 3522881))) (node (node (lf 103364630364308) (lf 9150485864056349065240) (lf 103364630364308) (lf 103364630364308)) (node (lf 117111478853765) (lf 442420) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 16442884116) (lf 66527500755045) (lf 66527500755045)) (lf 3473785)) (node (node (lf 95668720124038) (lf 954865386053599290) (lf 95668720124038) (lf 95668720124038)) (node (lf 100344827939109294114947084) (lf 954868679756480566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 958517) (lf 96767089967126) (lf 958517) (lf 958517)) (lf 109960223064104))) (node (node (node (lf 112711552868493) (lf 1116994971229945914) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 136347495350312) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005335) (lf 112163071557696) (lf 14967005335) (lf 14967005335)) (node (lf 3178785) (lf 8559982881516640485388) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235077) (lf 136348502573176) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705591) (lf 102266124582956) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321753) (lf 1035940072937799756) (lf 6510321753) (lf 6510321753)) (node (lf 3375445) (lf 8191291210914331230250) (lf 3375445) (lf 3375445))) (node (node (lf 14966579355) (lf 10201366552) (lf 14966579355) (lf 14966579355)) (node (lf 13490512067) (lf 12885426228) (lf 13490512067) (lf 13490512067)) (node (lf 16040878283) (lf 909804098797781004) (lf 16040878283) (lf 16040878283)) (lf 3473791)) (node (node (lf 10994466657705893576714) (lf 1008916278163537992) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 116554944118838) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 12349374500) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 94561624227851))))) (node (node (node (node (node (lf 155653) (lf 1008900880973791243) (lf 155653) (lf 155653)) (node (lf 12550774955) (lf 1008918477186793548) (lf 12550774955) (lf 12550774955)) (node (lf 14027448523) (lf 1008926169741606966) (lf 14027448523) (lf 14027448523)) (node (lf 141303956185273) (lf 11006574628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6346382602072256233604) (lf 105559827677191) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 102261292744744) (lf 105564995944592) (lf 105564995944592)) (node (lf 122059885166742) (lf 9150539929242110165056) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211559) (lf 7453232280287582666764) (lf 3211559) (lf 3211559))) (node (node (lf 954848892909928580) (lf 837755302798901272) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105565935583406) (lf 8486367059599694495788) (lf 105565935583406) (lf 105565935583406)) (node (lf 140752589668560) (lf 119860995244116) (lf 140752589668560) (lf 140752589668560)) (node (lf 3539285) (lf 107764488273988) (lf 3539285) (lf 3539285))) (node (node (lf 4362330137) (lf 136349643374616) (lf 4362330137) (lf 4362330137)) (node (lf 13893165251) (lf 109957874253876) (lf 13893165251) (lf 13893165251)) (node (lf 130857723248810) (lf 792723702625468452) (lf 130857723248810) (lf 130857723248810)) (lf 105562176487435))) (node (node (node (lf 1597575) (lf 119852807651339) (lf 1597575) (lf 1597575)) (node (lf 130303739125925) (lf 123155772112992) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396644407632502259728) (lf 16643981366) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 108863462883376) (lf 2007229) (lf 2007229))) (node (node (lf 1695883) (lf 13691314252) (lf 1695883) (lf 1695883)) (node (lf 1387172460461588500) (lf 13690830888) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 8265060189303468556360) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 828753600833699860) (lf 3178801) (lf 3178801))) (node (node (lf 5972893717) (lf 774702705502683160) (lf 5972893717) (lf 5972893717)) (node (lf 1153027620231151800) (lf 8265096202707324796972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162274341) (lf 1008926170010091610) (lf 59930162274341) (lf 59930162274341)) (lf 3490145)) (node (node (lf 12013838499) (lf 94568470003756) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 116556688949300) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911023) (lf 1103503968455868496) (lf 16040911023) (lf 16040911023)) (lf 83571944439832))) (node (node (node (lf 11074183301) (lf 112155286749191) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 864785690750451752) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 8265096210403906191418) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 14630469643) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 8456536104) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410617757850) (lf 13422592072) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522871) (lf 828755800930730020) (lf 3522871) (lf 3522871))) (node (node (lf 120409073901723) (lf 7084387477402337886232) (lf 120409073901723) (lf 120409073901723)) (node (lf 46734143692867) (lf 1116987273641754668) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777063) (lf 15033417824) (lf 131407277777063) (lf 131407277777063)) (lf 3342703)) (node (node (lf 94569074278532) (lf 112160655638582) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980291) (lf 136347898544180) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 90169885884436) (lf 2007219) (lf 2007219)) (lf 10469801995))) (node (node (node (lf 1155211) (lf 9329164342) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 426024) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 1116994970625966138) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293455) (lf 130855843250256) (lf 3293455) (lf 3293455))) (node (node (lf 14161240211) (lf 9060728932) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 864785690750533676) (lf 12685107373) (lf 12685107373)) (node (lf 123710025195679) (lf 8486484170782192386124) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342663) (lf 1044936279760633894) (lf 3342663) (lf 3342663))) (node (node (lf 253979) (lf 954846690597830680) (lf 253979) (lf 253979)) (node (lf 954873085387358340) (lf 954865381221548084) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 16443113520) (lf 66527500738633) (lf 66527500738633)) (lf 3375485)) (node (node (lf 26940786663461) (lf 12483526714) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 109957874253878) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 10067050518) (lf 8121147495) (lf 8121147495)) (lf 6711214091)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 6862972516324592599178) (lf 1117004868243882060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 123152013983798) (lf 13893198023) (lf 13893198023)) (node (lf 1040507) (lf 12349390886) (lf 1040507) (lf 1040507))) (node (node (lf 7527046286980775231620) (lf 1116998269764829248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3557187619) (lf 918839882200645672) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568218308758) (lf 123158187999296) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3424553) (lf 7453250294686092181516) (lf 3424553) (lf 3424553))) (node (node (lf 84022336846697872777953286) (lf 10470227992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015844126878) (lf 8043681230626878980140) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 8486511196778003169364) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 936853182003937342) (lf 3391835) (lf 3391835))) (node (node (lf 6510092313) (lf 105563585773608) (lf 6510092313) (lf 6510092313)) (node (lf 44535120453701) (lf 954875276826345524) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1103496268921569316) (lf 1941613) (lf 1941613)) (lf 83571943850008))) (node (node (node (lf 1335443) (lf 9328951348) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 123155772325984) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556937) (lf 7527136375461634375738) (lf 123709085556937) (lf 123709085556937)) (node (lf 14093884496544902529118) (lf 12752191550) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433759) (lf 1008922871206674443) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 116554944118824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 8265096218100487585864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 855765298966937620) (lf 3309873) (lf 3309873))) (node (node (lf 101165338640532) (lf 900803493190074392) (lf 101165338640532) (lf 101165338640532)) (node (lf 4765294659) (lf 9150539918246993887276) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 14630551642) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424613)) (node (node (lf 15235080355) (lf 109961632350260) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747652) (lf 1035951066443415604) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 974931) (lf 82472767504396) (lf 974931) (lf 974931)) (lf 10469408779))) (node (node (node (lf 1105927) (lf 116553870131211) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1008900880973791272) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 954865384040333370) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 15033491552) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648923) (lf 1032232) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321749) (lf 136352864600136) (lf 6510321749) (lf 6510321749)) (node (lf 3506491) (lf 828759099465662500) (lf 3506491) (lf 3506491))) (node (node (lf 8043618172539944263818) (lf 837753102030815256) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530236715013) (lf 11543756844) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870068535266394310) (lf 16643981412) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424627)) (node (node (lf 94569074278532) (lf 10469802038) (lf 94569074278532) (lf 94569074278532)) (node (lf 8043708269824413548682) (lf 1008908577555300406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 104463537258516) (lf 1859795) (lf 1859795)) (lf 1278091))) (node (node (node (lf 1155085) (lf 954865381221548043) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 105557411676200) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400518164) (lf 9150485886046581620800) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227927) (lf 675616915825278988) (lf 3227927) (lf 3227927))) (node (node (lf 46732801155093) (lf 126452897923174) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992669) (lf 11543167020) (lf 12684992669) (lf 12684992669)) (node (lf 14967070879) (lf 1008918473428697164) (lf 14967070879) (lf 14967070879)) (node (lf 3195211) (lf 891803991590617126) (lf 3195211) (lf 3195211))) (node (node (lf 2080595991) (lf 981868288362102808) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 1035930175722176564) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835915977) (lf 16443293766) (lf 136904835915977) (lf 136904835915977)) (lf 3473789)) (node (node (lf 10920940892388331929636) (lf 918839887569453120) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130306155323533) (lf 981896874993221686) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798647) (lf 111061009776666) (lf 7986798647) (lf 7986798647)) (lf 327691)))) (node (node (node (node (lf 1106053) (lf 3624304651) (lf 1106053) (lf 1106053)) (node (lf 59926672416811) (lf 1035944472997576788) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 123153758814262) (lf 16040714439) (lf 16040714439)) (node (lf 1007709) (lf 11140792358) (lf 1007709) (lf 1007709))) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405331) (lf 12885426216) (lf 3691405331) (lf 3691405331)) (node (lf 66526426865737) (lf 12885721152) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 855785093665898508) (lf 3244331) (lf 3244331))) (node (node (lf 10256632915856606773254) (lf 83569594925080) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691421881) (lf 900814491930394668) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 14227898452) (lf 15504007331) (lf 15504007331)) (node (lf 3539291) (lf 8560289153779092930622) (lf 3539291) (lf 3539291))) (node (node (lf 10625756967207314849808) (lf 10469802024) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729796874311) (lf 1035940071326974004) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941709) (lf 1103509463195516966) (lf 1941709) (lf 1941709)) (lf 954846692946640920))) (node (node (node (lf 1089541) (lf 136348502523956) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 10470015076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 105565599039546) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 115457101795695841518534718) (lf 1507416) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 139277) (lf 1035944471588290644) (lf 139277) (lf 139277)) (node (lf 12886417560) (lf 116556688949288) (lf 12886417560) (lf 12886417560)) (node (lf 104576584816600607743361050) (lf 954873080621727816) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3424565) (lf 101165136805910) (lf 3424565) (lf 3424565))) (node (node (lf 10404224882845061103626) (lf 10200973336) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161584323) (lf 119858310889516) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 14630764634) (lf 57731273252903) (lf 57731273252903)) (lf 3359079)) (node (node (lf 1351717) (lf 123155772080180) (lf 1351717) (lf 1351717)) (node (lf 127557309112516) (lf 126450683117620) (lf 127557309112516) (lf 127557309112516)) (node (lf 1007667) (lf 96766418878476) (lf 1007667) (lf 1007667)) (lf 10470121526))) (node (node (node (lf 1237127) (lf 6711328779) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 1116987273641295912) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 1008908577824047162) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 13288276038) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 123153758814219) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 954857684640104492) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 8265096220299510841420) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 891813892295540772) (lf 3408193) (lf 3408193))) (node (node (lf 103914386186381) (lf 8265042148516679974936) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289283) (lf 112155286749236) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266164902) (lf 16644030584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408249)) (node (node (lf 56628540203047) (lf 864793393506025530) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 102263037575222) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 127553281785876) (lf 991349) (lf 991349)) (lf 10470121598))) (node (node (node (lf 112709673787525) (lf 1035930177937129530) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 123151745204264) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098995421161226388) (lf 8265060184905422045248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195163) (lf 7305604284502109274124) (lf 3195163) (lf 3195163))) (node (node (lf 117108525670547) (lf 1106046) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956091) (lf 7822257251347178405932) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 13691027532) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178833) (lf 792726998811541546) (lf 3178833) (lf 3178833))) (node (node (lf 6375858207) (lf 8486511163792654336024) (lf 6375858207) (lf 6375858207)) (node (lf 12027736542807803314182) (lf 954868679756480564) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16644907208) (lf 16443572328) (lf 16644907208) (lf 16644907208)) (lf 3383707)) (node (node (lf 1400875) (lf 12886179904) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 112158642372662) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929)) (lf 8456044555)))) (node (node (node (node (lf 1597573) (lf 112159246352436) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 119857237229658) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 8456536118) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105589) (lf 111062083518506) (lf 2105589) (lf 2105589))) (node (node (lf 1433745) (lf 981896874993221643) (lf 1433745) (lf 1433745)) (node (lf 29140480991253) (lf 954875276826345512) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287234073) (lf 12885934144) (lf 53332287234073) (lf 53332287234073)) (node (lf 3391789) (lf 7453376395475658784780) (lf 3391789) (lf 3391789))) (node (node (lf 1253401) (lf 7527046284777389129752) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 918828888695078956) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930162520133) (lf 1035944470984310868) (lf 59930162520133) (lf 59930162520133)) (node (lf 3318163) (lf 1044946171204403274) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 10470015016) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 116554944118836) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291535) (lf 134705745166440) (lf 69826438291535) (lf 69826438291535)) (lf 1035911486239457304))) (node (node (node (lf 4630683653) (lf 102258474139659) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 1278078) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229187940496) (lf 7822338323837052616762) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 141303889002688) (lf 108864402407486) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 663569) (lf 116556688949259) (lf 663569) (lf 663569)) (node (lf 136352328261784) (lf 15033172008) (lf 136352328261784) (lf 136352328261784)) (node (lf 120410684874907) (lf 123158724870216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359031) (lf 7453250302382673575962) (lf 3359031) (lf 3359031))) (node (node (lf 120407194837147) (lf 1008889885857595416) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 123153758847072) (lf 131407277777123) (lf 131407277777123)) (lf 3506535)) (node (node (lf 55528894308389) (lf 136349911810100) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455107) (lf 15435874356) (lf 113813212455107) (lf 113813212455107)) (node (lf 111830139851395718072385586) (lf 111060070252556) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 112160655638539))) (node (node (node (lf 106507) (lf 1138742) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 112155286732840) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 12483067962) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162383) (lf 127556905664586) (lf 3162383) (lf 3162383))) (node (node (lf 10403111059) (lf 1106020) (lf 10403111059) (lf 10403111059)) (node (lf 855787295844155546) (lf 11543150636) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913153249393756454942) (lf 9150539935839179931724) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567))) (node (node (lf 103364630364300) (lf 918817893578801176) (lf 103364630364300) (lf 103364630364300)) (node (lf 117111747289221) (lf 136347495350324) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 16442900502) (lf 57731273498697) (lf 57731273498697)) (lf 3506553)) (node (node (lf 1035923583015338118) (lf 981886983817871418) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939107644646129676) (lf 1008911876090232886) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2040053) (lf 12349259798) (lf 2040053) (lf 2040053)) (lf 116557292929064))) (node (node (node (lf 95118293049477) (lf 102263642112058) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995961004) (lf 8456159272) (lf 105564995961004) (lf 105564995961004)) (node (lf 14161600663) (lf 918839885556187200) (lf 14161600663) (lf 14161600663)) (node (lf 3211553) (lf 8781343810401557757964) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670533) (lf 136348771008632) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823216672815) (lf 9150422824656682041388) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321745) (lf 136353133035596) (lf 6510321745) (lf 6510321745)) (node (lf 3391829) (lf 101166881636400) (lf 3391829) (lf 3391829))) (node (node (lf 12819095703) (lf 1116976278525476888) (lf 12819095703) (lf 12819095703)) (node (lf 127007083520195) (lf 918844280247222324) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878251) (lf 1103509461450686476) (lf 16040878251) (lf 16040878251)) (lf 3506559)) (node (node (lf 10994520702000933650442) (lf 13423050824) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 1035944469373550646) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988130267224) (lf 107763145932836) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 837764092583575563))))) (node (node (node (node (node (lf 548869) (lf 94564711235591) (lf 548869) (lf 548869)) (node (lf 11745452195) (lf 112160655835212) (lf 11745452195) (lf 11745452195)) (node (lf 14027448519) (lf 119853479051318) (lf 14027448519) (lf 14027448519)) (node (lf 1153058410315284712) (lf 127554355527716) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7526974222789667537028) (lf 12886007872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1466419) (lf 12482723880) (lf 1466419) (lf 1466419)) (node (lf 135254830104726) (lf 954868682575216704) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260711) (lf 747674509863337996) (lf 3260711) (lf 3260711))) (node (node (lf 954848893111279748) (lf 981870490875019288) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105565935583390) (lf 105564659515436) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101313232) (lf 9150566961834990714964) (lf 15101313232) (lf 15101313232)) (node (lf 3178841) (lf 1044949475108126800) (lf 3178841) (lf 3178841))) (node (node (lf 6510092319) (lf 94568469332008) (lf 6510092319) (lf 6510092319)) (node (lf 15503777987) (lf 13422362676) (lf 15503777987) (lf 15503777987)) (node (lf 130857723052202) (lf 134702523777060) (lf 130857723052202) (lf 130857723052202)) (lf 85772108619800))) (node (node (node (lf 1204363) (lf 6711312391) (lf 1204363) (lf 1204363)) (node (lf 103915460059277) (lf 1035951070067343456) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858317001) (lf 1032246) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941693) (lf 114361021104176) (lf 1941693) (lf 1941693))) (node (node (lf 1302663) (lf 13690830859) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 112158642372648) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189267) (lf 918844281857867848) (lf 52233044189267) (lf 52233044189267)) (node (lf 3211569) (lf 747678907909849108) (lf 3211569) (lf 3211569))) (node (node (lf 101715094462613) (lf 8486276976612030644248) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231151792) (lf 954857685714108460) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 107598678076773038304280644) (lf 123159932829786) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3514795)) (node (node (lf 15235063971) (lf 10469425204) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 1008926169741606964) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407076245678) (lf 134705744511064) (lf 131407076245678) (lf 131407076245678)) (lf 10470088744))) (node (node (node (lf 13221666949) (lf 112159246352438) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 918828887084204072) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 954865382295502906) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 111063828348996) (lf 3350935) (lf 3350935))) (node (node (lf 114361021636748) (lf 14630871130) (lf 114361021636748) (lf 114361021636748)) (node (lf 11585104751532957909018) (lf 15435874344) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1117002666804543560) (lf 6510321755) (lf 6510321755)) (node (lf 3359035) (lf 7453250307880231714852) (lf 3359035) (lf 3359035))) (node (node (lf 120409073868947) (lf 7822257240352062128152) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 94566456524844) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805324288199) (lf 1117015861346893920) (lf 135805324288199) (lf 135805324288199)) (lf 3482023)) (node (node (lf 11544076450) (lf 116558702215222) (lf 11544076450) (lf 11544076450)) (node (lf 14698520779) (lf 900822184887795766) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 91269397528596) (lf 2023651) (lf 2023651)) (lf 10470121572))) (node (node (node (lf 1269899) (lf 864793387331960843) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 136347495333928) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 7822320312737077985344) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326223) (lf 15570108504) (lf 3326223) (lf 3326223))) (node (node (lf 7748434236364146507923) (lf 15436144742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 918828887084285996) (lf 12685107357) (lf 12685107357)) (node (lf 15101321423) (lf 119860458373196) (lf 15101321423) (lf 15101321423)) (node (lf 3457353) (lf 8560145025396877279270) (lf 3457353) (lf 3457353))) (node (node (lf 253975) (lf 116558433779736) (lf 253975) (lf 253975)) (node (lf 954875284410613892) (lf 981886979388424244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500738601) (lf 2007224) (lf 66527500738601) (lf 66527500738601)) (lf 3391869)) (node (node (lf 57727112241189) (lf 1116994972639232058) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 13422362678) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 127553416003606) (lf 8121147447) (lf 8121147447)) (lf 9328951336)))) (node (node (node (node (lf 548875) (lf 94567060717612) (lf 548875) (lf 548875)) (node (lf 1417261) (lf 112160656048204) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1035951066443415606) (lf 14966972619) (lf 14966972619)) (node (lf 1007707) (lf 107763280150566) (lf 1007707) (lf 1007707))) (node (node (lf 139275) (lf 1116998270033264704) (lf 139275) (lf 139275)) (node (lf 3557187603) (lf 954868679756480552) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 9150593972437638709312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 765688908372852748) (lf 3457321) (lf 3457321))) (node (node (lf 10256524826167014998022) (lf 85772108546072) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 8265042159511796252716) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 123159530176596) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 8191291221909447508030) (lf 3440987) (lf 3440987))) (node (node (lf 6510092305) (lf 112160655638568) (lf 6510092305) (lf 6510092305)) (node (lf 48933166964805) (lf 981896874993221684) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 134701180977188) (lf 7315693645) (lf 7315693645)) (lf 864774700399067160))) (node (node (node (lf 1597587) (lf 126452897726516) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 126454307012708) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724066449) (lf 7822284280641524072506) (lf 114912724066449) (lf 114912724066449)) (node (lf 14093884496544902529086) (lf 13154844740) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695903) (lf 1008922874092453972) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1035944469373550632) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961290) (lf 954873078876897352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326257) (lf 891794095985967124) (lf 3326257) (lf 3326257))) (node (node (lf 12349284502) (lf 954846689523826712) (lf 12349284502) (lf 12349284502)) (node (lf 5033746499) (lf 954857687458938924) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304034852) (lf 119855223963738) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3457381)) (node (node (lf 12013887651) (lf 112160655638580) (lf 12013887651) (lf 12013887651)) (node (lf 114362699792580) (lf 15033172020) (lf 114362699792580) (lf 114362699792580)) (node (lf 974899) (lf 90169349013516) (lf 974899) (lf 974899)) (lf 10470121524))) (node (node (node (lf 188423) (lf 119852807667723) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 94564711235624) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 8265123232001670463546) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 127556503011396) (lf 3383707) (lf 3383707))) (node (node (lf 5570207763) (lf 15033171979) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 94561624293420) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 13422805064) (lf 6510321741) (lf 6510321741)) (node (lf 3522875) (lf 7231916400593078714404) (lf 3522875) (lf 3522875))) (node (node (lf 8043618172539877081226) (lf 864774698050256920) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 1116987274044571692) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 1032292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539315)) (node (node (lf 11544076420) (lf 1278006) (lf 11544076420) (lf 11544076420)) (node (lf 1679437) (lf 102261292744758) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 107762072190996) (lf 1859763) (lf 1859763)) (lf 136349911933048))) (node (node (node (lf 9887652990688889487364) (lf 981886979388424203) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 109955995058216) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 900825487046672448) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 6125012663782550487052) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 16644104312) (lf 46732801122309) (lf 46732801122309)) (node (lf 864795044787617948) (lf 1116987273641377836) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008928926708908190) (lf 8486511192379956658252) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391821) (lf 8191291208715307974694) (lf 3391821) (lf 3391821))) (node (node (lf 4228112411) (lf 8486484142194890063896) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 12482723892) (lf 56630151028807) (lf 56630151028807)) (node (lf 136355080093896) (lf 16443326538) (lf 136355080093896) (lf 136355080093896)) (lf 3506557)) (node (node (lf 1333122667058085924) (lf 954868684588482624) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1062963875027697860) (lf 112156897542198) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 114359544709146) (lf 16712130791) (lf 16712130791)) (lf 1138728)))) (node (node (node (node (lf 1138821) (lf 102263641554996) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 14228357204) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 126450683117622) (lf 16040845519) (lf 16040845519)) (node (lf 958573) (lf 127554489745446) (lf 958573) (lf 958573))) (node (node (lf 1187979) (lf 13422878792) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 105561572507688) (lf 12550824099) (lf 12550824099)) (node (lf 48933972287513) (lf 105561572802624) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260715) (lf 101164465717260) (lf 3260715) (lf 3260715))) (node (node (lf 10268893331) (lf 10200875032) (lf 10268893331) (lf 10268893331)) (node (lf 106115691421873) (lf 7822338316140471222316) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859779) (lf 1117009263874310228) (lf 1859779) (lf 1859779)) (node (lf 3293533) (lf 936856480538820676) (lf 3293533) (lf 3293533))) (node (node (lf 1297089473536000016) (lf 126454307012648) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 57730333745223) (lf 13690830900) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941677) (lf 134702926594110) (lf 1941677) (lf 1941677)) (lf 1008889888475185176))) (node (node (node (lf 1409392645) (lf 9060728884) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 15436316774) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 941365585509941392) (lf 9150449853951027707962) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 15570763880) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473613) (lf 14228185172) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 1008926169741606952) (lf 16644571321) (lf 16644571321)) (node (lf 104576584825607806998102042) (lf 981894676641169480) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3473717) (lf 936831191771381782) (lf 3473717) (lf 3473717))) (node (node (lf 10404368998033136959498) (lf 837753097467379736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 1008900881242652716) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1117012562812010586) (lf 61029808136231) (lf 61029808136231)) (lf 3408231)) (node (node (lf 29139809902627) (lf 10469802036) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 819252) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 12349177868) (lf 811091) (lf 811091)) (lf 102265050841095))) (node (node (node (lf 1368199) (lf 126452897726518) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 94566456066088) (lf 11879702695) (lf 11879702695)) (node (lf 48933972369429) (lf 123157785346106) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260685) (lf 127556637229126) (lf 3260685) (lf 3260685))) (node (node (lf 10403094675) (lf 126452897726564) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 981879282806980652) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825498701915) (lf 954875277900152908) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440961) (lf 101166076330020) (lf 3440961) (lf 3440961))) (node (node (lf 103914386137229) (lf 900803495069286424) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 116553870131252) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 134705744666728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 88858040197222780681601030) (lf 900822190525055034) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947140) (lf 900825483422728246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958565) (lf 90170020102166) (lf 958565) (lf 958565)) (lf 9328558120))) (node (node (node (lf 95118293082253) (lf 12482723851) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 6711328808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134154714382484) (lf 918839883811356736) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244315) (lf 7453178237092054122508) (lf 3244315) (lf 3244315))) (node (node (lf 86321931657349) (lf 1032203) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823350956087) (lf 8043618180232095678508) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338137) (lf 112158642569292) (lf 6510338137) (lf 6510338137)) (node (lf 3244369) (lf 855785095679164458) (lf 3244369) (lf 3244369))) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 981890277923356724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960227) (lf 16443621486) (lf 16040960227) (lf 16040960227)) (lf 3408255)) (node (node (lf 32438747504683) (lf 1116998271174115392) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027648652) (lf 981901273039798326) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13872496543863466164312) (lf 93469494558756) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 94561490010123)))) (node (node (node (node (lf 1138823) (lf 112155286732811) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 14631010394) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 15435874358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 11409227818) (lf 2105581) (lf 2105581))) (node (node (lf 1695889) (lf 112159246549068) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703204) (lf 981896874993221672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769369) (lf 1116998269160849472) (lf 66526963769369) (lf 66526963769369)) (node (lf 3440941) (lf 8781559983183671934988) (lf 3440941) (lf 3440941))) (node (node (lf 1677910037) (lf 7822194189957278826520) (lf 1677910037) (lf 1677910037)) (node (lf 106115557171377) (lf 112161729380396) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162520101) (lf 136353669906516) (lf 59930162520101) (lf 59930162520101)) (lf 3342687)) (node (node (lf 3422871587) (lf 94568469397548) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 1035944469373550644) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438291503) (lf 1103509464806129726) (lf 69826438291503) (lf 69826438291503)) (lf 10201653272))) (node (node (node (lf 10000375941) (lf 105557411676171) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 136349911859320) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8265060181606887161914) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 114361960628286) (lf 3195139) (lf 3195139))) (node (node (lf 5436219409) (lf 1008926169741606919) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261784) (lf 126450683117608) (lf 136352328261784) (lf 136352328261784)) (node (lf 122060489244874) (lf 9150593976835685220424) (lf 122060489244874) (lf 122060489244874)) (node (lf 3408183) (lf 8191291202118238208026) (lf 3408183) (lf 3408183))) (node (node (lf 102814874558611) (lf 83569595039768) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 1008900882987483180) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 126458870415456) (lf 128108608643271) (lf 128108608643271)) (lf 3539303)) (node (node (lf 55528088969221) (lf 10470015028) (lf 55528088969221) (lf 55528088969221)) (node (lf 120410416455883) (lf 126452293746740) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 9395961868) (lf 2023669) (lf 2023669)) (lf 116558702665812))) (node (node (node (lf 221195) (lf 136348502523958) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 116553870114856) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 102263037919290) (lf 51133264076869) (lf 51133264076869)) (node (lf 3211535) (lf 13959364688) (lf 3211535) (lf 3211535))) (node (node (lf 12013723795) (lf 819211) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 1116987273641361452) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357382577569822) (lf 954875279644983372) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211591) (lf 1044925280483475492) (lf 3211591) (lf 3211591))) (node (node (lf 846763051944411276) (lf 112160387203096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 954875284611965122) (lf 8456159284) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731273498665) (lf 16442933274) (lf 57731273498665) (lf 57731273498665)) (lf 3539321)) (node (node (lf 126455045701766) (lf 1008908581582143546) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114897932) (lf 105559827677238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007253) (lf 104463671476246) (lf 2007253) (lf 2007253)) (lf 119852807553035))) (node (node (node (lf 112710479093893) (lf 102263037575179) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318457409680) (lf 864793387331960872) (lf 97318457409680) (lf 97318457409680)) (node (lf 16577716423) (lf 8043735284817523802176) (lf 16577716423) (lf 16577716423)) (node (lf 3244321) (lf 828752500785184780) (lf 3244321) (lf 3244321))) (node (node (lf 702645114753925252) (lf 85772107841560) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115691405487) (lf 837764097147093036) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288977) (lf 13691240524) (lf 6510288977) (lf 6510288977)) (node (lf 3424597) (lf 1044936280431722544) (lf 3424597) (lf 3424597))) (node (node (lf 14966579351) (lf 83571340247064) (lf 14966579351) (lf 14966579351)) (node (lf 13893181639) (lf 954873077803057204) (lf 13893181639) (lf 13893181639)) (node (lf 16040681643) (lf 1103472078591655956) (lf 16040681643) (lf 16040681643)) (lf 3539327)) (node (node (lf 11745468587) (lf 1117002669220626504) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 14227767350) (lf 5302214727) (lf 5302214727)) (node (lf 141303956300009) (lf 108862657576996) (lf 141303956300009) (lf 141303956300009)) (lf 864785690750451723))))) (node (node (node (node (node (lf 548871) (lf 94564711235595) (lf 548871) (lf 548871)) (node (lf 12550791339) (lf 1035940074951065676) (lf 12550791339) (lf 12550791339)) (node (lf 14966989007) (lf 14630469686) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284664) (lf 93469628776486) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7527046280383705464964) (lf 12885426187) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1116994970222805032) (lf 3691421747) (lf 3691421747)) (node (lf 135254024700054) (lf 8265123235300205346880) (lf 135254024700054) (lf 135254024700054)) (node (lf 3309863) (lf 828755799320117260) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 85772108333080) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 864785694911365164) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17181712606) (lf 981901275455766612) (lf 17181712606) (lf 17181712606)) (node (lf 3227993) (lf 127555697705048) (lf 3227993) (lf 3227993))) (node (node (lf 4362280977) (lf 10469408808) (lf 4362280977) (lf 4362280977)) (node (lf 8486430125394151096454) (lf 1117002666804314164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129757540335786) (lf 101166076616740) (lf 129757540335786) (lf 129757540335786)) (lf 774702707851493400))) (node (node (node (lf 1335435) (lf 9060515892) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 15033663584) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573325) (lf 136347898544182) (lf 123709085573325) (lf 123709085573325)) (node (lf 140753864851644) (lf 11811881008) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1433735) (lf 1117004866834595916) (lf 1433735) (lf 1433735)) (node (lf 11437260579116744491030) (lf 981901273039798312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52233044189211) (lf 112163608428616) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244337) (lf 891813891221798932) (lf 3244337) (lf 3244337))) (node (node (lf 10268885140) (lf 94568200896536) (lf 10268885140) (lf 10268885140)) (node (lf 1153027620231119024) (lf 8486457131592242069548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304280612) (lf 9150593986731289870426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375461)) (node (node (lf 11476983971) (lf 102265050841140) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 14630469684) (lf 128107132035271) (lf 128107132035271)) (node (lf 1007735) (lf 1103509466953613406) (lf 1007735) (lf 1007735)) (lf 10470121512))) (node (node (node (lf 13221798021) (lf 112155286749195) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 954857684640038952) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 116560715481146) (lf 14295916691) (lf 14295916691)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 119855223881739) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 126452293746728) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 109959619313736) (lf 6241869909) (lf 6241869909)) (node (lf 3391803) (lf 765702102512386084) (lf 3391803) (lf 3391803))) (node (node (lf 6862900449933387776138) (lf 8264979098121896673304) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 1035922480751755308) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 15435874404) (lf 128108608413863) (lf 128108608413863)) (lf 3359091)) (node (node (lf 94569074278532) (lf 119857237147702) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 918836583665713206) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 93468420816916) (lf 2023635) (lf 2023635)) (lf 1278087))) (node (node (node (lf 1400971) (lf 918836583665713163) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8456142888) (lf 1450033) (lf 1450033)) (node (lf 102762974708232082422267924) (lf 8265042170506912530496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162391) (lf 127558247841886) (lf 3162391) (lf 3162391))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 954857684640120876) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 9150566957436944203852) (lf 15101321375) (lf 15101321375)) (node (lf 3490121) (lf 7674728331454972461094) (lf 3490121) (lf 3490121))) (node (node (lf 516127) (lf 9150539907251877609496) (lf 516127) (lf 516127)) (node (lf 954875284611965060) (lf 1008908577555300404) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 57731139051561) (lf 16443228222) (lf 57731139051561) (lf 57731139051561)) (lf 3416479)) (node (node (lf 57727649128487) (lf 102265051398202) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 109959619084342) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523800679) (lf 90170288537626) (lf 8523800679) (lf 8523800679)) (lf 327687)))) (node (node (node (node (lf 548883) (lf 94566456066059) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1008922875233304660) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 15033172022) (lf 16040714443) (lf 16040714443)) (node (lf 1007675) (lf 108862791794726) (lf 1007675) (lf 1007675))) (node (node (lf 647185) (lf 105562445430848) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 1008911876090232872) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 1008911878103760960) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 828759097855049740) (lf 3522857) (lf 3522857))) (node (node (lf 10256632912558071889926) (lf 774702701744554008) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362592305) (lf 109962706092076) (lf 4362592305) (lf 4362592305)) (node (lf 1892579) (lf 9150593983432754987092) (lf 1892579) (lf 1892579)) (node (lf 3473755) (lf 999903577189843006) (lf 3473755) (lf 3473755))) (node (node (lf 1297089471254298640) (lf 116558702215208) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 57729259987013) (lf 1008918473160097844) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693613) (lf 1103509463061299236) (lf 7315693613) (lf 7315693613)) (lf 900803497418096664))) (node (node (node (lf 1597603) (lf 1105972) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 1278052) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 8265006138411358617658) (lf 123709085556881) (lf 123709085556881)) (node (lf 14093884496544902398014) (lf 13289062470) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695919) (lf 116554944118791) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503480342) (lf 14227767336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961242) (lf 116561655005256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375413) (lf 936830092259754004) (lf 3375413) (lf 3375413))) (node (node (lf 12349284500) (lf 1008889885857579032) (lf 12349284500) (lf 12349284500)) (node (lf 13356277955) (lf 8265123224305089069100) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 126458467762266) (lf 1892455) (lf 1892455)) (lf 3506533)) (node (node (lf 15235113123) (lf 116558702215220) (lf 15235113123) (lf 15235113123)) (node (lf 127556839325892) (lf 1117015860944044084) (lf 127556839325892) (lf 127556839325892)) (node (lf 1007715) (lf 91268860657676) (lf 1007715) (lf 1007715)) (lf 10470088758))) (node (node (node (lf 319495) (lf 123151745204235) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1035922479140667432) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 119859250413626) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 130855037943876) (lf 3178765) (lf 3178765))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 864785690750517292) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 1117002667207360584) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 792723700276658212) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 864774699795087384) (lf 86322065875085) (lf 86322065875085)) (node (lf 112713432342723) (lf 105557411676212) (lf 112713432342723) (lf 112713432342723)) (node (lf 8781695141208057757862) (lf 136354877866086) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3252619)) (node (node (lf 1368103) (lf 136349911810102) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 12482723894) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 108861583835156) (lf 1728691) (lf 1728691)) (lf 136349911965816))) (node (node (node (lf 9887797105876965343236) (lf 102261292744711) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416572945) (lf 116553870131240) (lf 35737416572945) (lf 35737416572945)) (node (lf 134154714497220) (lf 7822338327135587500096) (lf 134154714497220) (lf 134154714497220)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463))) (node (node (lf 86321931657363) (lf 16643981323) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564735) (lf 94566456148012) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 123158993305676) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 1044926379995103270) (lf 3457357) (lf 3457357))) (node (node (lf 6375596059) (lf 119856968712216) (lf 6375596059) (lf 6375596059)) (node (lf 12027628456416746422278) (lf 102263037575220) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16644907238) (lf 16443375696) (lf 16644907238) (lf 16644907238)) (lf 3539325)) (node (node (lf 1333122667527872550) (lf 981890282352754752) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 936861435992506508) (lf 1035940071326974006) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040055) (lf 10335485978) (lf 2040055) (lf 2040055)) (lf 136348502523944)))) (node (node (node (node (lf 1204357) (lf 102258474123275) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1117009266290393172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 819254) (lf 1712209) (lf 1712209)) (node (lf 893021) (lf 96768432144426) (lf 893021) (lf 893021))) (node (node (lf 1187975) (lf 1117002667811340360) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 109957874253864) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 126456722931776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326251) (lf 7453340366678639755276) (lf 3326251) (lf 3326251))) (node (node (lf 10671562903) (lf 774702702281457688) (lf 10671562903) (lf 10671562903)) (node (lf 106115691389105) (lf 8043699245025388494892) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 116556689080404) (lf 1859747) (lf 1859747)) (node (lf 3211615) (lf 999906875724726340) (lf 3211615) (lf 3211615))) (node (node (lf 2617548835) (lf 1277992) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 112158642372660) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 16443179096) (lf 15906480301) (lf 15906480301)) (lf 83569594793991))) (node (node (node (lf 2483134469) (lf 8456142859) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 1117019161895043174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322190992) (lf 109963645616186) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 15973417070) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261784) (lf 14630469672) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 119860189937736) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506485) (lf 8191291199919214952470) (lf 3506485) (lf 3506485))) (node (node (lf 87421711769747) (lf 864774695634255896) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 15033204832) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 29140078370853) (lf 126454307012660) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175202411205714526218) (lf 136347495727156) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 107761535320076) (lf 811059) (lf 811059)) (lf 102265050841099))) (node (node (node (lf 1630343) (lf 1105974) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 3624304680) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 9150593969139103825978) (lf 51132995625029) (lf 51132995625029)) (node (lf 3293453) (lf 114362765934666) (lf 3293453) (lf 3293453))) (node (node (lf 12013707411) (lf 126453166162020) (lf 12013707411) (lf 12013707411)) (node (lf 855787295844221098) (lf 1008900880973856812) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825498701903) (lf 8486457149184428113996) (lf 69825498701903) (lf 69825498701903)) (node (lf 3506497) (lf 1044936279626416164) (lf 3506497) (lf 3506497))) (node (node (lf 86321998758028) (lf 109961363914776) (lf 86321998758028) (lf 86321998758028)) (node (lf 112713432342661) (lf 6711328820) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 16442818572) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 88859811084653856798556166) (lf 918836589034569786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827885064449117683724) (lf 918839882200645686) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 958549) (lf 91269531746326) (lf 958549) (lf 958549)) (lf 102258474024971))) (node (node (node (lf 112710479126669) (lf 12483387450) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783085) (lf 442408) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967005383) (lf 8486421113790339317824) (lf 14967005383) (lf 14967005383)) (node (lf 3277083) (lf 8191048000041778364428) (lf 3277083) (lf 3277083))) (node (node (lf 117108525703317) (lf 1138814) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823350956079) (lf 8264979109117012951084) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338129) (lf 126457528238156) (lf 6510338129) (lf 6510338129)) (node (lf 3342673) (lf 101166478983210) (lf 3342673) (lf 3342673))) (node (node (lf 12819095707) (lf 9150593950447406153752) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 105559827677236) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906463915) (lf 765688910721662988) (lf 15906463915) (lf 15906463915)) (lf 3441023)) (node (node (lf 90067113590792198824411146) (lf 105563586281536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 1008922871206674486) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 96768029491236) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 94567328546860)))) (node (node (node (node (lf 1204359) (lf 116557292929076) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 1117012564825276506) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 1117019159478976566) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 12349472816) (lf 2105533) (lf 2105533))) (node (node (lf 1302667) (lf 1035940073541779532) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703188) (lf 1008918473160097832) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426767385) (lf 7822338331533634011208) (lf 66526426767385) (lf 66526426767385)) (node (lf 3506477) (lf 675621313871790100) (lf 3506477) (lf 3506477))) (node (node (lf 48929945346069) (lf 8043555118842196099096) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197695665) (lf 918828890439909420) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430971941) (lf 14228111444) (lf 59930430971941) (lf 59930430971941)) (lf 3408225)) (node (node (lf 11208532131) (lf 94568469790764) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 14227767348) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1648378493358686254) (lf 1103509465208782916) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 10200743947))) (node (node (node (lf 11074117765) (lf 105562444922934) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 94561490010152) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 112162668904506) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 12751405118) (lf 3252619) (lf 3252619))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 819240) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 1008916276150272072) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424567) (lf 828753601907441700) (lf 3424567) (lf 3424567))) (node (node (lf 120407060603027) (lf 10200989720) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1035922479141126188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726957799) (lf 1035951068054077536) (lf 135805726957799) (lf 135805726957799)) (lf 3285391)) (node (node (lf 55528894341157) (lf 102265050841142) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893214411) (lf 16643981364) (lf 13893214411) (lf 13893214411)) (node (lf 2007267) (lf 82473304375316) (lf 2007267) (lf 2007267)) (lf 119857237549146))) (node (node (node (lf 352267) (lf 136348770959414) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 119852807651368) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 136351925076026) (lf 51133264076821) (lf 51133264076821)) (node (lf 3244303) (lf 122059750096976) (lf 3244303) (lf 3244303))) (node (node (lf 14161207443) (lf 1138788) (lf 14161207443) (lf 14161207443)) (node (lf 855786745484361882) (lf 94566456131628) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 8265123241897275113548) (lf 15101321435) (lf 15101321435)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975))) (node (node (lf 103364630315148) (lf 8043735262827291246616) (lf 103364630315148) (lf 103364630315148)) (node (lf 7822338331541218279556) (lf 864793387331960884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 16443015204) (lf 66527500755017) (lf 66527500755017)) (lf 3187075)) (node (node (lf 126455515504774) (lf 102265051185210) (lf 126455515504774) (lf 126455515504774)) (node (lf 114912724082885) (lf 12885426230) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 107762206408726) (lf 2023543) (lf 2023543)) (lf 123151745089547))) (node (node (node (lf 112711552835717) (lf 954868683179196480) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 954865381221548072) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966907031) (lf 8265096213702441074752) (lf 14966907031) (lf 14966907031)) (node (lf 3277089) (lf 738667310608580620) (lf 3277089) (lf 3277089))) (node (node (lf 954848893111279762) (lf 85772107939864) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 106115691405471) (lf 7527136367765052981292) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517712) (lf 8265123246295321624660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473749) (lf 104465953390654) (lf 3473749) (lf 3473749))) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (node (lf 127007486189767) (lf 981894675969933364) (lf 127007486189767) (lf 127007486189767)) (node (lf 15235375275) (lf 1103509461987557396) (lf 15235375275) (lf 15235375275)) (lf 83571943604235)) (node (node (lf 102815948431523) (lf 109961632792648) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 1117009263874179126) (lf 7449731143) (lf 7449731143)) (node (lf 141303956299961) (lf 111061680865316) (lf 141303956299961) (lf 141303956299961)) (lf 954857684640038923))))))
set_option maxRecDepth 524288 in
private def p28108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4632080108c7b18f400841d980aa07627f8c5d91fe1413e2f68fae9f6317bc7d84f5b8bb63d6a7bfc0431efd0f2e03483ca8117018c045408780c6021a0eec05503b9076e02a81da83bf01540ef420b80ce082a79cc0671e7118162ed860488e31774238438780ae0e1a08cc0530231021603180848107018c041408980c6022223ac5dd08e911be2ee846e88e7177423946098bb61822303c5db0c0d3c960328f24829301940a4414780ca051a826c1252021078602a81e0a0971454018504987d210d2823c5970465411612180b9061e09c20fdc05f02da0b040fd8132a01f05b402782a5201d07ee19381fa8d2b13b433bc44909850c9e34a867686430c9c30f8320a087016c05a8217006e01b2085c0c9023a042a820c239207f02fc140503d805a0d9281dc06502f240ca81cc17909091c6608b84868cc30e0424340938126198439f871909b5108e1c48422a06f10442aa503585ea26fa819c0c3080e02c27ebcfd700e140c64df82f513a540be2098480a05b0964140502b8182057a814c0b1017e057a36ec6dd0dd71d84375502780ce094c058502584ae0c2a811c0bf2043015412a80b0a03f027414046f38de6107a332c6650125137631484dca03b0264055827c8cb7196c049501b839a075a3a4c7670e9216ea80cc2f314d1405e04c80ab0501405633586749f8300440498fc10c79404e0d08236a023034c7f146e38d9e1b8a7ebcfd70125088601f82210342070a32ec65d01253f0e0498fc30265403e067810a83ef0b040fb4fbb80aa3eea806c05f03ed3ff62e98ffca0170bcc18850098eea1b1e3b386c6a00f19ac33e46958e7e1a52322c6450ded40162768411090d076612a81d8a00717dc800c6190ea61d9c3b24fff8d6a1a363a2868c8bf3174c21f8497098e17e2324c6490e013eee12a8fba9ffb17842fb4ffb8eea1c2e3b3870a9ff317942fb82a903ce0c427fbc4d309091d563ab87548cc7198c04946fb8ece1bea7fac5d9023a0a7a7f9c5d905120a7a7d2c3110d8b3e943624ff185120a727f7c5591e6d3fb614782f905891dc63b987711f553fae2e98289058a1b143b987510bed3fa620480b09fcf10542764fe582ee0c2a7f0c5d91fc13f8e029817b02313f861448fe08d2307e40498fc10d210436026810c9fc30a747cd82c49fbf1dcc3624fd18bb20a747d485f68ca319447e882729f6b1d8432846a38d4609ca79dc5bb0c323cec3a3462f9f6a18ba7e9c5d31f6a3eaa326c64d0ee23e7a343c5bb0d0e1c9a341c05f009e066c7e981f90d063f763b086909fb7013c7e94fd982c6024c0378fd78cb61d7c327464581261914332465f8cbe024a36fc74f0dbd3f5632182729fa7066c0eb4fd18ec21a927e7c069080602c27e6cfcd01251aae35580928cd71d3c3354fcd8cd61d3c32f46ab8cc23db408542758126198c13a86438c861aaa7e5c19f038d199e3af86669f9306ec56d4685809a1a127e3c2611f8b01540ec46738ec219ca7e1c6731f831d8432e46798cf2063a340c6810ebe19e27dec0931f7a19e20a5c06502951a16067863f8126197c31f866b021919b6336873f0d091a1e3b98746839b1a1c04986430cc507160e280190399053603280db02993efe13886a381261a8c7dec75f0cb53eee0cf81d89f7317843168f290be93ede3168fb58ee219343b1c7630c313ece032814c9e570da424343058bc23caa181c30501560c0a361c5dd06aa11ba325c64b0d853e6e7cd86c49f63177430341ab835206ac2e84f8985d23e227d7c5db0ad618122fcc4650e0217e4324c6490eb53eb603b83f49f5717847cf4f8f9f1e1b127d4c7530d631d9c35846478eaa191c36a83109f4f3d8c0184fa58c9a1b420e3c03f038d3e8e2f4862e8d771dcc35d4fa18bba110407b84709f3f182c3174f9d8ee23e6e3b986ae9ecb0a7c359c6191eca1aca7ccc385067d3e5e2e985f89f2b0a1c0e882a88e971d2c2dd46fd8eae1bf27c9c043038d1b2e38887250d953e4637c87098ee61c227c7c7730ea13e3632386bf05553e2e3ab86b29f1301dc0ad4f878b7e3d027c2c593078a0fb221dc4ff0eaa1d5c39044338866027421d4f838bd20bd41544f818346068416e4f7f81ae03f27aac3371ea93df66798cfb0ab233da7bdcf7b1cba0e4c7294f7b9ede39841ca8e509ef303f401581c89eef09cc340875f0d453dd617182dc9ee717bc3044f7185ce189a7b7c39d072239527b6c73f0cd915161c3853d0a8a17427b5c0a3015200c27b4c5d50a5a3d9e30c872b1ecb1d5c3b44f63834606942e844838be2120c02b840b070d3d862f786049ebf10540584f5d8b8a172c2424f5b8bda18227acc40708713d5e12c85a49eab01a420583ca891312242e384829ea714043134f518c72189a7a7c485090617c47a64f4b80d20cc47a54f4d880a015c1d1832f070d3d2e1ef840307953d2630c83110eca1d9c3694f478bca12742fc4f458b2e17047a1c2eb0c4d3d0617486269e7f12b479ec6190e123cee3b987629e73069c1054f378ba617dc2938f358ea61ca63b387289e6713142574f3181b2038c0ac4f2f885210c40584f2d8ba6178430585510aaa155c2cc8f2b8bee18b4794c7511e4f1dcc3b84f2581c60522791c5d30bca17e2790c445088e00c278fc60f051e0bc416141e1834e096c0f04f1d83a207aa2fac5d30be9) (ReplayFast.packedGroup 6 0x3a4c15586bd0d7e055c35886d501ce0c4414f82110fed070e012809f0232202c43b80a1227a189430f82eb05d20c040e1480b80c601940928156838701a4031801500ce44ec42f888d10160bc477a8e93042a070c768513d80c601940ad513b8bde181a39bc7370eed44e68778462a26f1ca438385af0a4d44d62f786370c0d44ce3ae85f6a257095489551318082021a897c61b225b06b40d785d0a257067c0ed5129a1e60bac04246dd87fa0cb41ba86dd0771449e0618436a0fb0cbc83e4f1789fa13dc78b512584a609f2664c5631991448e2af855919851dc63b887509e6b3cd42fb4339889611f419c85d0855f014c1575121a0023c8a88fc5890b260f2a88ec6350bde0acc30342af80ae1222153c2a70b5a0aba740c23f04823a0288dc043020144662a481da826705ac0678132a22f164c2c1511581c23eca31fc04d0c7d444e02381c88ceb05ac7bc8675026544460238030a21f09e4173859700f208da87ac23f0332083c0fc4fcd881643d2088c1651f9a0442141c17705a6432213dc283013609ea886cf8b0da9442e17c8f231e523e7a884c08102bd441e5df910594c615945da506ba0d60ca2881c4151ead41ae83585089dc3074477051018a1a149a87fc7230ef543f631b8626820b03540a340ff820a005c07f46c388861b0a87dc25d061143e6221846ea1ef030421b50f5866e0e1a1b3c2a10b6e14aa1aec35d00360d9a879c0c1010d43c614386b9053943be3808764a1db110c23850eb8df61ca429285b508c543a6267834d07b5439e2218472a1cb0bcc16350e38b3218aa870c28705ea0aaa86fc44108e143761e280b6a1b71b247c58ff2a1b3080c7ba50d785de0b6286ac3c50979434e38f84fea1a3050425f50cf89aa12c2866c70d0dfa1192865c5e11f2d432612e8306a18f1d4c7cb50c58e3e1c8437d875508ca16ac7cb50c386821492860c0fb08e542fe20b84fea17b050485dc449097d42ae26390aaa17303dc23850b78406160a85ad0010be942ce10182d68e1f1bbc38742c985120b22858d0011f2d42be38690ad8eaa3e5a855c43f09653f9612e82d31fc942a67c482e90162018c0ad50a780820212852c04303913a7628785809d373a7429a8e9aa14713a4850c4490979427e0ba80db028d42762cb83f2a13712dc7925099813a143c82b509780da418c0c7509582ea424e0928118816f112426f84bc807302dc01c83d300e142460a3814b01c612f2847c0af0869423604c827ca117030c13e504b8a2e412a844c2570611421e0558118a10b095c18b907ea10710141c35081888211ba7f5c22b1fd541fe0618280a0fb0e941c3507b863a189a83cc0d3024a03f283bc17d023141d62c985868cf3199c33c5073844e0712807d0690b091a4e349866b201d41c6286852aa0df0c6c31342c1858205b4099506d85fe02c2835c25702fe40ca7afc17f1ebd41a62d290678a1e161a832c4410d85107627e841ca0c73ed433d5061882a415a7afc2651ebd417e2878550a0bb0a24161505b805e0722117c29d0d621b4c1884011821a3db4008422d845e08b431350598632189a803c4f5031e401c0864f779eee075a32dc65b0cf11bce32d86f2a0af09942d25055821a405409a5053882641461978386a03719043574fed86560dc27f5c3eb010d3f862ca82329fb3034c08c423582d6033c0864231846a189411841c3838606942c34fd78b26189a7e9cf670a553ee606083e9010d3e8e2ca82369ef7194c7bcc66b02193dce19a83330ba13d8613283089e670aa43b9c6bb0d5d194605a865100d9044e06781128edf05bc342476d80b63f5a3b5c04f203518be305862e8ed317947f5476781663f622a2c0570a89120e241848483f709240fd41f780be07da26ec40109b91d863058fd2860b182c182475f8bb63dca3abc5571ef51d3e0218f78821705940854683848e1a0a3a6c60f1fc11d2e3078fec8e8b182c7dc47438c163e8a25ac60d096912c630684b0895b183425645298baa14a2295c5d50a5504ce02e813283ab013c0ea407180b601c20fcc05f03f104d602e813486e701441b9437180a20dc2036c05b00d90ede03083b686df01441b7437580a20dd20ebc04f03ad044e0268112821f01340874111809a0442037c05b00dd0a862ec82a0853f176414f42a38bb20a8a233c5d708cd11ae2eb846a88d3175c23444658bae119214ec5d905390ee603083b88bef174c2fb462b8c1618aa161c60f058512ce30684b2895f183425747418c1a3cca164c60f05910b1e30782c6858b183c16245fb8ba617ea231c5d708c518b6305862c8c67182c31946318c1618c2296c5d50a5914962ea85248a4f1754293473f8bb63d8239bc7570e951cae3ab87368d7f1d5c35f468b8eae1a2a392c7570e551c1e3b3874c8ddb1d9c376469b8ece1a6a374c74f0e0d196e3af865a8db71d7c37446d98db61b62366c6db0d991ae636d86b88d431b6c350468f8db61a3a391c7250e451c4639287108e031c9438046f18e4a1bc2373c7250dcd1ce63a287388ddf1d1437746e58e8a1b92396c7450e5919063b986408e671dcc39946cf8d9e1d0a38ec6cf0e391bde36786f68e371c6c3a0467f8e7e19fa31ec7610c7918663b786188ecb1db430c474d8eca18623a3c76b0c311c563b486188b771d342dd46418e8e16ea268c71509a1)) (q (ReplayFast.packedGroup 6 0xabc1e683df07d20f9c1c491f123e63d4c052801f00260af4172810301fa09c426f8148857b47cc4748dcf23920abc1e683df07d20f9c1c491f103263d4c0529185239a09c48df82bc84e3015405c804b023603dc32a82711c2639646de8e031bde090403083fd0ecd195602b80551c1e37f40f187a484e3015402983951bca385472d8df10482059403083fd0d09064e280917704e2064c01084671f2509c602b8f53063a08fe7148e23072a389a0c9c30d04ce064c173823a832747e405c80a700ae014c025802104161e046d7823f04e237f46ea8e031bfe05940c983fd1f7909c602a8053006e01c432a86570cfe190c13881e31c26375c0c9c12102ca064a11fc055048208fc7034daf8172015c02a8053009636e46d68dbb1b5e36ac740816503c60ff47df51f9814e0084106820b23ea36b41078db0a3ef1f1443b51f3871247ca8fac211042e37d28f9d1cd237646fc2b651f18046004c2ee8362a3df0f9c21a51ed898e1f3a8f4c0a9012e0f8421a5149a2923fca8e4c8e911953bae3a986b110ed3ba602b80551dd647247744dcfa3d2015c6e751eb82ae1e128f4cdd1071a37341c490df2399002637086df1eda197c004810c91d313bc8ed83890152025c02b88e9087239428f3c6b50d1a07b28f1c38f1c8d23a61c480a9012e10e44744767806e1d9a8d3c5cb0b8a121a731d1a71c2923a68ed91b30152029c02a8e111cba12648f188e90a6a169473151e58a1a14928f1c499091a22dc8ddc5f12375154e35882a28a9f154c2e2854ea3c3178431551df878a1602088c2a5049a04428edc4fd23b6015c72951dd8b2e02041fa51dba3b646cc1c48572a3b70e4c1c88e64a3b30bcc7d551d7814a007c0a4918d1f6547563a991d38d620a728e8c1bb1fe146960df858f0a59457617291a49083163c8ae47d9908207443ec51cf898a18ba8dbd1b70fb54736011801306c5472e075846a845f0a1c11751c980ae01541c88e0ea38f015c0298486a037406c14e51c583a2215a8e1c1e31c4d470647d829ca36b02a4052805700a646d28dfc5ef237546f602a80531bae015408f8dc4a377015c02991b98882121a8dbc8b303a221228dac487089213b28d9c2af0152029402b805309da17bc2248486a363014c8d7ce330242376a8d6c2f50e8646ae18891a98db21df28d3c1e31c5144261759108a34b05040ac51a3814e025c14051a18f523fca8cfc013004207223b5c2410ed5467607080d702b1466e17182d8a333104c1c351978a1e16228cac5a10a1e152a8c9c3e523230cc41e544b7896e3eca8c7c1ab1f8946361728626822705ac0894663809a05c4331433d88960cf42e8518b812e025419880450061462625c8f54a30f0ef4851505582d6033c08e90548d2f07e434b86cf0b3d46160a88104a307140c1578f2ea3030bac0ad815f01aa3eca8bfc1310589241e4da890701d628428bec053024d45ee3a987290a4945de17086269ee316348bb44678c723dc21b3c34906ce119c2da85b90a5623ec14f43678dfe1c0c39686b906cd45e62db82a08f7316ac2d687b8a2ef0d1c2b18524a2eb17842fa51738b6a116c29551718c4a45be0ad8159007a021a8b6c3c507e545ae26284d5095945a61758597010208da81ec0172079419e034806720cd20ae2ec882aa2cf074477151658c6e1cfa8b1c3810aa1458638a8f8b0539457e10b8e86a2bb06e4296515b80d201942605159865a3f028abc0271f8945562158508a29b01a40318029002a164c8a651538e02118a8a8c5a50b11453e2cc862ca29b0fcc1f8842b06c5452e14f91498d721d747cb514780c6019c77a8230a28b149c47dc72d0d6921de143829e8cc317c4330485f8ba60be418247ed8fda159446f482b8d663fc23e5c7d30f951f963a986b11fe11f563ea81b7037e1f923eac7d5037220aa3e9c2e922791f3e21f84648f7b01a403287a68f7311943d9c29f0f531ae438147a78886130a0e1c1c30f721ea43d347ad8d7e041c15547a9804a027c08c87a9226a1f3a3d4c2b10f9d1e9e3de81c310ee041c050809500c6019c3d9828f0f4e1eb43e982ab0d7a1ac414e81b3036e1ea414082308fa717a43e9453b8a7617423dec8770f7a1ee443b88fb0c6e217a47dc09f004a046443187b911e1217e42f82f911f5218e158913a907f1d1c39685248f7b1ef443182f3107d450e11b80a1012a0a0277ac015004e0722447d1410bed1efe30787068f730c040e187b90f7d1f062f291428f733bd486f81c310ee1f043dc87b28f7b0bc444747b9820e179414785d30c1e01a403387bd0f7210fc26382f105561af43a487070a16162c2c347c1838621dc08387c10c72141c269885b0bca0a3c3e982f91f563e367c68776a267450415547c19dea070c43b87b321be1f023e2c6b922651f062f2828f0ba6183c3e087bd0f5a131421f848f1e461d4c35887490e0e3fc428e87c4a2870aac7cb91418c961d7277acef503861eca77ac1c310ee041c77a488f85f2223a89fc43907e13bd607387ad1d260be43e9488985123d92405c4d5095d0c0603480650ced070e43b8025013e0464083806300ca202c0e183011112187c0ad4301813e0284031806506023b46174815a9d271794147829f0ee60aaa444c889111b0ba4191488991120bac89e488990b622242f2828f00c6019c03282f11dea) (ReplayFast.packedGroup 6 0x1862045c69f11ba20c4740805b00c2162c02f8595101206fc10d86991fbe3de443a8709079a01740e38ebb1d8a0f6c01f84d3011612c40a088c2838f1a7c46e883100b601842c5805f0b2a20240df821b0d323f7c7bc88750d42176410481c71b12186234fc8dd1062016c2c5805f0b2a20240df821b0d4217642bb869f1aee186234fc57711ba20c402d80610b16017c2ca8809037e086c34c8fdf1ef221d4384862500ba0f6c26984b1118612e475c8f81038d0f6e030805b0b163a0402f880904361a7c37883d9082e1a647ef8f7910ea1a841e685d9117e0f6c7648f931186183430c4ec980be022c01f84f71d913ef60a084c09f2718947bdc141097e173c16e4f7980ba017c16448bf8c3a140a455c4150d3b097c05843db9d02162c030805b00be165440188c9037e086c34e86990d3e3e2c38486f107b60d041a688ab117e11cc07382a2917f0174030843d088612cc45f4f6f828223a279dc19f1f893a062c988a49cb315740dc858f2201393e12a81de9c5300ac00b81c89c2b034c00b802d21be0d8a6efc19f03b9376e88f85829bb30cac1b94089818202226dbc4151b6b05fc2764dab8086040a660ce611ede399225bccc522463302071c0e3096d23a622184be820b05e408248cf8ba23dcc45bc513006122a6185830905c20b723cac54123311e1e07184bb1f651e1620684b909d91e0e2c98515078616023bfc77f0f0626740dd899e8f0706dc0dc89b48eff26144c981bf130d1aae06990928d0b17c42a54671840608ca31ec041010514062c6852482ab178c286917b0bed04461438f3a8097163479b4005800a22dc088805301ce0e246f18391071a37846ef81551f263de46d58dd900960abc0298de31ab6039c7a98127233e048c6ea8785042e0bac3c34375898e10fc231431d8c563ca47cb423f832e08fa085c0e721bd023e25c81488077059408540058222039c01d804b00760014088811f011e0c741b6c6350a110c760738053024e1e82047c03b0222047c07380530926437c0938792800b044401d8005116d012e86f91b31152123424988ce800b047c06480e70712015c029812709120c7428084df011e059408686690ce219ac7da86e30cfa012c002408fa3e23e4c0aa91d7011d0c763ca91b309321e82047c0e723d500161c683890152029c02a8e0d000a1e6c29a85a51c9d001605480970a5e0dd421a8005065a0f340378e4507c636da025c08f06da1e6c8dd8793091a063a01dc111019222dc073838900a61e0c093816500960fe41b683fd1cba1e6c0868e59237619a474087931f6a39241a2803b0f2201bc1f18dbc80971e0c08880e700a6049c3bf80551c260c7445b804b054a38fc31e811101ce014c0938e5d1c2a1e5434285088c7b059402a8e13019242147138241021702e431f404b8efe059402a8e1301920e2405380970096042c33488e90d5602ec05980b91cba36f47138f931c920cac01d863d1c3a087c13e48e980aa384c120824d1c4e23a471f4783823a044218ec111063a1e0c08f8e328f07014c6ed431d863a22dc6da87831c6536d671483cd02220e247c98db5006a014c6ed80c902ca3dec0374e298222039c1c48023002638a27c9c0a9012e41227bcc15523e202a4053809720fe10e4233827c9dd30594064810c9d03008c00983df1e9643b41af4e29a1be0d7a712c2e502b1385627791da9c0f03247bc48b780ae044445b8e528c7b017c0cd863c80df02cc03748b7916e114c02b84611c860e248e648b781ce22da6ffd0df0f2522de86f88b4915322a424c88b69baf015c02a85f10aa1373e1c991e280e3085c0384db98eb217ea6d7c2410d45191618f907a8843191421048e9862e468a3f8c6490bf51fbe35c82a28f4b173c2e4848a8f070e34716411182221e0626982ae8ed717dc3b3cfa9053d1a1605380a50c720c221cac3950736390a32bc6390a0d09fe2c781bf0546075647d852c839b091c7ed41558152025c8f74111a392373c02b802102aa044477490a51bfa142431c91a304fe388a088c021022239741fc90a51c06142402a8e13032e014c6f180a7014a18e48d18e270176078c0e683091c7d0736120816500960a9418781d50f060732088c0570eae01540298021072238446f090a51c02142431c86352346389409081e30fe21fbc05c804b0bc23ff43a88f270c563e7c1ff830f0f06044232ac7711ff90c7602b82bd9c5e38cc1c88e3082ab4724157805700aa014c28081551c5e382c719812d23620e5489d87a30f4217847fe84930ea21e4c79391bb0c5614d43cd4155871202a404b81550869064e72a838d1c9905568e48dcf055e23a40c9815500ae35c46b5838d1ad105568cf850102aa3f5c70180551c26029c18e827f1c4d05568cf8501014e015c0aa8dfd0b263d4c15e8e23063b0c7483f42bd80aa015c707827f83c61fa20aac389014e025c02a8053071a0e547068ddf1bf639340cb812102ca055431391e90b2e0fac722857104fa36dc03083fd0a5e3884059823f83c61daa0aac0531bbe05946fd80a7012e00842b9823f05d6055417482e504fe082c6db8e21016647d401b9096847f007c00991bf0205064e6e7823f032509c617581ca847f0084852419391d2373c8e482af079a0f7c1f483e7071247c48f98193014e025c138828100ae08fa138cdcf2392))) (q (q (ReplayFast.packedGroup 6 0x10962129210a2c306fc8b052fb868242023d3c1410f4d4be607592daa00b401424252f784c6463a97acf971e5218b2658c49b19610f6627b83d8a5e7001444a52f188960de419f4f938ba63e4a869c4c521a612b2977c70d0dfa0dd2431c637091a12444318956a5db106c65752eb8082057287dc2dd21f60b62974c4c51a054b8e9718d0ca5cf09ac8d652e5899a132c5c552e3899e33ba970c7070eea18c296fc4cd19b1458e2f89162a5bb0e041d852db850e3d923dcc4970f714b661c0868499ff0a1c1554cdf99be33fa96bc34506e910ee21d8f9699ff33fc26684c519a133fe66984c919fd202e21f880a997b32f44ac52d5891e124c24b89529d930dd45d34cbd8922125465e4cb39a2212646594d27850e17941544c878996131c693497792ee31fa632c26b06212e1e6328b87175e12345d04c6598ca3b2424c8b7c98cb2e042498b9892ef126463249678996131c643495992ee25642468966a27f018c0348095014644fa3c7c0050f1d0076032801d25914b4e96382d6a5a3131468252cf8bc24b362f285e318414b2e24c892a9e8f174c7a34b8d899a13145c652c985b20b6c03392c69e1f019403382da9e1b13d427e8f0c9e173c2c27b8f0ea58f0a5414b8030a58b0c3c7674f658bb23d92961c3f3018210e2960c2d70af617428d5d1ab0c594afe0db829ca57b098c2a844b3826212ca95dc1b724a5233e0188295119d4ae67fe92b79e6e1d4c2db91d2a56b16b48e052b381ee11d2958c8fb22014aae2c792aaa55f06fc0dd8a4aa55b3e2c8bc52ab837e4a22954c1bf0376294a5d2cb8f09922e92953c07d06b60fd2890c5d32242306a952c5d321614a8e20d84fe949306fc52450b58ba642d2950c5cd05ad4a7e2b2899aa53b0cc494dc04506c14a660738876a52f06dc55c5295a28a0a8a949c0b9047d4a4617a8f230ea213c47938742a51f288c2668a0493d713344f5528d81ce11c2506ca2b099a2832945c9b3099a26b286bcfab0262435a944c5d921e14a1e17a8f48a50b09ac7a44cdd9a0e132466e4bf597ea13145fb52839642131459152818bb21c1a93fc1bf24d5191e32385f6a4fb06fc117c2f5045d454e2c787068e5f454c3974a43837e06ec521527b8676120293cc0eb08c949de2c6834d227149d6246834908c533a626384cf19d1431e1438749218d49ce1a690eaa4e3131c2658ba499bf131c26784cb19bd34a626384cb1a511ee607587b8a4df123c605526d82920c2416d526b836e2aaa3d9c7b308d549a6143877f05394916922872ea4cf06ec52a4fef8a1a178c7f75265850e17ac3205263891e2eaa930c8fb054548de30585e1246d497e25d85d0a273175c89c525d837e47568ea8f22a4b7124c79152598be20e04240523d8bc648f292bc48f246d49560df9253850e0a727bdc2e51ef51fbe3f78618a1e343c430c52518d720a82927ca03140213345074a03899e132c501524d807e0212923c72f0e621ae438092470541492e1338232a493123c4e44fbf891e1ee63dc8fbea48f16e423452458e0211aa7d4cfa90be9490e35d82a8a48306cc14e523f8376440291ec5590bed48ee35b86b90e0218642d88468a47316340aa52378bb242c2877d0ef08d548d616b8177029148ce7b38526a3ab0a1c8ea523180fe08da917c5f10ba148b62018438957b15a42af8abca45701a4790846f08e20cc40798030a453158c5c25227a44e32e424f8970a44f126424e8954a44b02b418452238b563e7a860c35b218142b636485e12159488617390fca43f035407e521d8ba617545db4897800a225a90dc177060d434e38590d2a43304c41645217805a006c08052158262056a909c2870541484621680b0a41f03ac14f520d8bb618d4313520b889600c22fcc0eb0bf148262f482f50c59481e073813102b948162d485f4a40717c424052018be215527cdcf9b20b9222630785d9111147fe23491fd8e021cba8fdcff31f523ff279ecf3d215542be2f0848f215e475a84bd0970eed47e62478493197547d67ce862c9f7f3e5c3a986b10df63efa849c60b212547ce3a985f69f233e4423451f1a1de11a28f7c5ef090147ae2f6854aa3d31abc14e51e381d624328edc5530ea5475e21f916aa39b00c414b8cc1889a17423abc757198147261778654a34743ac3a95185803607228b3c279047543f62ed90fca2530b247cd8ff0a23f1dc47cb5119808e0fd2885c42d219f0d5c1fa4eeb9dd63c8a84dc7030d7221da84bc7551ff942562e985d71741424e38387531ff94216179874c9033001440c49fd891a123c4fe507b891a123c66250498ea617d2803c46b0f520a8a47fc18b11fd3fae1d385550add3f6e06a81029f7f11942dc829e9f27182c2f090b09e8f40042fd4f398bc217945ae4ec9891a123c5c34ec58bd2442a75dc0b3212d3ae60b490068ed3183c3b441558ab20552664c56122cd19c62ca867080e300dc03846758ab2332226ec0cf0ce9092626290ce83ef09240fb417382e61372182c5d3060906a60d481dc8f0b05e43c2408f82f2023a037c03500dd3a0613191189b130bd43a14d7982fe3d826bbc0c1225122fe06d90948de303047f5469f8ba63d1a071c17901c51a6631a913a89630ac489a43db82f2426a0e3c25b1e71022e41885d90b16018402d805f0b2a202446e81bf04361a8434f808b1af2) (ReplayFast.packedGroup 6 0x29483282af21be13b407390f9068220441438815113a1d9c91e4815a472236a408c845247221423edcf670a011f661a0881920ca206c91c882688d717bc46580a9014a014c00f8013055e134c276846b102220cc40f8835091e1f649de87888fb3207c24785c900a6007c009911f05de0be409387d9102911ae05480a5055e13b426985f10b92232c029801f00264eec9df846b11d62154459879b091e447c17782f9024e21cc3ecc10305c24c82235c79d000a0abc26985df0b92015c029801f0026049c073810305d21f6c265848f218a3e5c9dc84ff0ea6105c37d846b06820eb43ec47db91721f6c2b0865523f60bbc9908868a77f232c9dd8053003e004c08d849d277b04049c253bb8bde23b29dcc0551c254ede70585351c5d4ed614782f105514ece17190b2a76342dc10192a0a16f165485b4ee9823a3ba284ec081213919c6171867080e302d4038516d8b2645b29d7c6350a0d31463058c50a43b176490e41118bb204427fcc5d31ff11dbe02e876e8013013400451538baa454a87fc4ff21fe3e7a877c5d721dd44de2ea9136a75b09e413b80b0a757132438a435f808a0d7a3b8c77122e94ea626a8742a74f0874192516780ea459a9d2c583038e15521c7ce49071e39925d2cfcd21060fb2226c48726ea121200ec2e5013e0284184801c81cb4b1c01880ef027a11340724b8d971a2e929d1c0991de54e86174815e926b0bcc49a539f897a130c851817901614e76864817702b544ce0af815b01aa446a64ed13319394e6e018813d2591039608a80e4a73304f407252ef81ee141c0ab80e308e1475e97791d6a3eb0bcc8fa8ff0a72f137c85d539585124e429c9c4df0a0d3146306860f18a14e1e2d68f9ea18311048604cc18be233028afc06500ce0b7277dc61f02bd3bc61798c649d873bc48af8ec29def3bdc77d82111d293bce7d9815a9d8f01a49c34e9182fe0b6273fce7f1de63a4410a8ece9cff39fc10782171d1939fe73f82111d8d2b8617a82f315c14e4617982c4a6c704fc9b1538f8d2a1302129c25304b2160a9c6c25304154e2e0ba80db02314e260bb8fb2a70f0cc40185385a70237429c1caa903a2342a4a2c48f12894e0608e8de2a6fb0cec1e54c1f9f3e1d0c60f44a98d8e1d2425482c4a12b176484a51b5a36a0aba9bac411070d4c1e09b8158a5eb17a4870513398c60bc4613438f871e394a3b9d2530ee6438280cc13b097d2f862f0913321952f169ba8be0952b0bcc5e24a8994f62a241788a9494d706dc894495392a640645354a7d94fa37e2858c1b703d53ee60db8ff09a234c1c6884e1f82fe122265ecefb1daa083c77b4b09961a123c5844cb18ba64b3c8584cab80823ee2588cb11167612345954a7da6fa387a4a9c2f505f229f24a8c95312a212746554953892e123c4a94c358bc24bd218ec5e106392f8661a82f917c1256665e89591962343a9bfc2f31f3e4024163537d83c6382a468c8b911f2123c4684ccf9e4200c40798470997f134c84b4cb3999e32fc6594181822e0602641c08107e131ae2478bc892ef25dc6358c83091a32324bbc9770926123c6334ccf999e34842468d44997f124c2478cbe983f179c60f537b85e60b0a4a5c2f112954de614c8f72a6ef01140804bd9985a0be45ec537585ea0bcc5e853738276130a9b8c6bf0eed4dbe06b80d90ba14db6225833ea6d70a241438bcaa6d31f947fe52fda5fa4822971c1d11f054b7e97184cb25bd4d9e61282f118c14d7e20d935ea6cb01d40ad5181816201d48c0536388a212fa9b0cb9508362e129afc345091a3c5284bd09723c14d762738504a0db0bf4836535b8b2a119a674c2eb00ea09e411b4cdd99d23372011c0130046015c1b283aea6b33e442575357837e4a525bec92d093e2df29aac56514a124669aa8493092e24629aacb09093e24721f0c3e10c4d4d4e317935189a6141a9a7c29b08d14d362f8854c83ab075414e534b87ce42029a4c48720ee12029a3c5e10bca30929a2c55917754d0e2b98f06a57306fc95c53418282130a99fc09b01320c2299ec55b1a9d4cee2b1856515314ce62698d88a66f0bd418853358aca2a4a999c4df21794cc65a481bf177d4cbe31c85088b7706fc2ea85e92512495497f82870d7212942dd532d898e2cca7d7d0cd095d34162f686351f5d339e31a915499b7339c26384c919b5339e68284cf19cd4cae1a385671081109e217842701614ca62478d12a64b0a1c9925327898e300a7ccc3531f314c969928470a2c317548b0532581ce3d9295ad2b50a4d4c8e2f885d1116f144445b532182820b6298fc35308e54c7621f90d78ea61d443858f2721ae12ba98dc48f173d447e2f0911e9b7336e42934aa789962a9a98cc2e5028242f427590faa62f1594565531587020eaa989c44b0a2248ba988c4cb09aa202c7fd8742883f02f420f46858b9a1a126dcc72d1b714c3e24e8964a18f179486347a98f5211a2986c34d0692329a80dc34d0692328a2a7c3810a9d34a6143901a9a2334a4688530b953e132455a530980fa057a907c287241d499e0df9266949306ec524530789961314683530582620562933d26715bd4c0e2d58740a603132c94152ff9b124bf67ce92528d4306fc8d2821b0d421cc2974c4cb25d1340626584c51a0124460dc89108a6f074429b5211824a05621aac3552565)) (q (ReplayFast.packedGroup 6 0x124c4ab848f12ea117c22a846112aa19fc2e18623279e134c26f83dd11fa243448290b11ffa435c48143dd8cfe11849e784df09a6117c22a895501ce188c30d91550a12057c771896f12ba105c03581310b1a0f7438784ae92ab19fc07386230bba241c4b1846108aa117c249848f12aa25c44be8ffd0ea61c2c9e784d309be25ac98284aea79f16f430d85c109024f1c28143e387c603042018434a79b163c98c53cb86d21202343c6870a49460e30d8f5f04ca460a0ebc1970482075a6d1c4f509fa368a9e4c3e506c9429e1f490a6a78f0e8c1d38d9e9447176c5118a30a787176c51853c19ae60e946b453bf8a1a20fa8e3c4e70a0d41ee30d817f0a0d34e62ed85dd170e2c440df8d1520f634e2624c5db0bba2ffc69082f9189140ae54b861b0a0e14242738f2e998b123c24b89749973214469d4a238bba28442478a2291af170c31188d6952f16f42e091c691af457c0e1467fa77e235c65c8493092e265c48a8a970aae176c33f86a8952f4cec54b4cb991ae176c564467f81ce16fc2de86230b820e0424384810a96154408b867e91af4efc2ed88d70aca32e488380eb130532e62b285671972331481552b9882a1202814c623205140ae2ab85db25ba1aa2662c5570aca159c65c80e70b7e16f431185db0b8223b435488f10702121c240854b0aa228e408b840704c640ac0584cb98bb6332a46bd3bf0bb6235c2498d4a91af155c07385bf0b7a188c2ed85c111ae331451892b9090e12040be93c50a96154433fc41504c619fc0af80c10761235e9df80e7091e158424b88d7197211fc95c812712a932e665c92b987024f1265cc61b0a0e32e246bccc30b8216f4240848702fa155c2df93c12786101c46b92b9278b176c35448d780a616fc2de867f0162154446b53c3886234da33fc0530cfd4f0630d85091a6d4efe2ee93bf1a26176c2ee85651a394efe2ee8aaea77b186c2188508a7774d3490083810ae54ee62878582a16306ec9b445378bd614da7ffcfff21614b0616a83db2581492e1788f1f062207cc92553798bba3d0a990c4c3020a12f298cc1bf11154c0e8759048a57b07fc7ba52b9a57a152a95bc261231d45060dd888a9f7b0f147de481185f217942b0881122823ff295ac415081a3a72748c1791d21398e224937c902307444084e059cc63812145c28b053d008601780270042006417292d2a4bf17842c792b8a2ff1774313515789aa478287bc44121be11bc0229078a18f437c862c04508dd421e17c828f058541de92f82dc8d4f1a9c1394fa581aa036425f4ee38c46056276fcf1f05e23e9275fcebf1dae3bf40f18ee29d7f3afc0f481e51dbd3afe76581e71d7d418e26a8f270e124c0c3154fc3868e14027dfd05f0b491aa67ce86a91591294e5608a65037e294a5dbc1b703722eda7cecf9d1f7e2afa566cacd16ae06dc5744acd837606e45664fbf8ab22b127cec5610aca351a354cd4b0aba353a0cac5671a9501be059806f20c6065233fd157016106460c8867f0d51375670181211ba93e362b289969ecf4dbc07e4f0d9ec64292102c5a3040a160a785c12520ed37fe896820a98a705dc16990909677128c0a44b2b8a1e1742494c32d07fa0dc248ec099015a10d2468c01711a10b1614782c491f305e40a348e180be017473748d1805a0d82465c02f005a4de245cc2eb0b2a4832459cf0d1e15096e0d3825b1f89037e3e681df01be421a453c259203e3d5a20ec3910839227e20083fb09fd2276026804f0559225e1e284c29127098c0ef488b911616a495a488ba56e17da43fc5d9218d072e02381ca90f74dbc08048798c6a1cfa288c511070a154239bc7371f3d21ce20683ca90d3173c2e4848490bb2174490848f123921865958b3b092224a242ec49d092e2c8a38bc4db026a19cc38b48558b2643f2428cc5305f2302a424cf2108dd20e61e484bc906715241d7481f87c643da001c6350c09000602e800100063f0a3b9c5e90ee51f862f48f8d0e851f6623e847722591f360d581dc8f1b151c83e41af841606bc2c0478b8a1e42da3c4d0db05891e060a085cf05b111ae2658fbe815317bc235878911961e04054849d091e007c009878b01fa37fa3c5c053056a04b23c4c8cb0f0202a424e848f08d61e2443f8fa10f191e2646587810152127424785f1055e134c3e6878b0f1213e43f04789905a207c3c487d925651e2e4248fa10f151f8617a91ad25fe19543b081e90a3e1f823e6c8d11f421e8a054c78108d6172446580a9014a014c41c883309ea062c3e687a1024e23e415780e709da4c6442e88791b1221167ce8ff28de70fec0c686f28f0311ac3c088392366029c052885d11f20c2417a82b51dfd20e62f7888a8f5f0bc440a47818f021eba413c28f22fd1f4626687068f5f11ac44280a7014a11ac18485df1f2e1d4479385c90152015c0298e3f0fa221843d7848905e613b498c88388fa302a4052805700a6362417887d110f6122498c84ec90370b9416c4819876a1602068c0d1019211923ccd2390f31205614482c490230a3c154476782621d2a2e3c0a5003e45dc31382e9028d11ae2f7846b0b8e20cc2f7885d050e232c47c860b112e419486f88a701ce1334470858d1ec9171e23585f10b8e232c41780050ece23ac42a88930c16419444f84cd11aa1634992476788d620bc00288950152) (ReplayFast.packedGroup 6 0x51e07081469be738148a88df322a237da54ac2f5152932166008c4b05e2321252cca5914862a428a8ce0503d207947044df383ce37ca8a0c38b1c99072e1b1802f03953e3e00c802f06c534a6220922e8fdb179469440258fda0092478cf231f1e3c7a012c02511e141ce051809f00d201949c740258146028403480670aae009439f861d0b4a161282dc2b30ebd009601285570e7e40ce30f913c804b41cc05185ed2066028404f8069004a019c01380650aae181482d861f0cee1a549368fc503863d742a650b380c6019c30e861f047141ce2ab9164a0b717b405180a100d2019c302861d20d140ce2ab887911e140a6170915e9e8716548334db38b2e3d0a6d6c3fd22b1368e6d190291b5a083c6d95029842208546fb4feb81460284034806722a13b8e17a8e2a9c2f019c0328df585c20b6a6d1cdb11bea085c70b4d8ba3ce0a8269cc5650376476c7fe4d15805e00b414c4c4993ba132c4ec48f9805a113c26188f90979309e171821f04ae0b740bb80b0942f285c2658a289813185c5d0c56522811c3e175870e95cf276c26389d8956303dc88443bd8b2e09dc9d68427077a0fc2539c4cd13b928de10182e30ce2288e11c80bf010927f616a85d093f3186c284499b84ca160a486c40f20ad24161df858091af4d145da48ad84b64eea33fd1d30b6e14a20cec58d1115043e064810e832f065c0ce829c89d328cc0dd899a87bb17943e2925280df0f7408d867f01ce186c2ed85dd025e049c02988ad08c213a4277850702fa0ad446b830d08fe24144868d9f06ba0f344fc806f1af513a645684e913fa123c5d649fd8bb613a45df495594c22ea40dc8ad691fb011c82d8362911f14e49de82a689d322b423083dd01ce049c097867f0c46223c0af8ee311fa13a44aa910900f635a42ee8365005e07246af4955838a357a274c1271dc605d406d862302be235c2ed812f056a014c2df85bd0c3617044aa832509d226642478d3913fa12045119029204609649008d690ade32ac1d84a238b7e188493f49fd88fe27f2274c5bd0b86188c2e093ad043e0b5c7d984e9097a102c24049558366176c15a85bd0c4618842e0831712aa12044fe8fe5046527f64cc848f1b464f1c69c4999a55e4a5c59a49558b7e18847f287850b0d23f606d88d70bb60ad4029861b0a12141c5d080c109ca137c8369388911f23f41ee80e7024e235c2ed812f056a22b4029867f0c36045c4478955092626642838ba109a611fc1778655120a27fa4ccc999144606ec4c849558bb625549e149998bb613bc2478a2312ab06ec4cc488f81ce049c08b828711ae176c09782b500a6041c447848f13fa474c35e89550bd228f24aac5db133216fc2de86230c36170415582ad05de073c0e883251abe29cc51b488f850e039c0938107025e2ac42f28955111e264415582ef17412ac614385db020e186c51485071742134c7f58a3c92ab039c0938117050e176c09782b511ae014c08385bf0b7a188c30d85c10bca223c15582ad05de073c0e883251742357c512895514e707141c0920125724eb24fcc61b0bb614248aa83e90ae6367a47ec8ad07ba19fc2ed80e7025e0ad409386230c3627e41928ae7174223f45398ab118152e8630d86230bb60ad41928117022a235c02985bf0b86142428380c309ca137c81993ad204e408412c93bb05ae460c7d992110efd2b9e31185db09de123c47e8a7918322ac60af81bb20e6357a4fcc0e70bb6117c23082ef13f213bc24788fd184e29e460c8ee3037604c43a68bd122ba3024405870d1f161c942948a6f8b6e0a724fcc0e7025e176c15a8127022e235c029861b181e141c23f890512d724346b949058c36141c284840712d523f692489ce915b19fc2de85db0bba17046c588ad11fa2ffc24084d3120a0bbc32a8c00920b17745378bf90bb62ffc2e18623180242c492f8bc921662b9a47ec5dd16a922b633f89f91b1616fc2de85c30c46176c2ee86210b8222b45d084810bca134c2fb87511e4e23f45d18fab05f2425c5b18599279d23f62ee85db17420bbc32a8ba2915b0f740738127025e19fc4fc8d8b115a23f42e085bd0902134c2ed85dd156234540dd8117050e235c15a8053020e241417787e11a4124162e085bd0902134c2ed85dd0b7e170c311861b0c420c944828d210fc231249e7c2d90f0a1602482c41504b24eb481981c5120923f614383dd01ce049c46b85db025e0ad433f8d8b00a6041c2df85bd0c46186c31085c10bca17dc3a987510d621aec15582ef064a494c08b848111fa4eb493fc40d082a160247ed27f0bba23f452353838bb615ba93fc5dd24fd460e2ed93ad038a15bc6c748ad80a6041c2df85bd0c46186c2ed85dd0b8222b46878d091732045c24082b517ee0a1c2f2888f055a0aac0e7938305de48041928415275a4f345914d8b93f219fc2ee8d8b230634329dec64b0e79460e6d185db09ea369c86bc3a70ae53fae17787e09b170f74073847f024d27e62ed89f90ae619fc6b949f987ba039c09388d70bb604bc15a861b0a0e11fc284840702fa014c33f896ba77a40ac6b985bf0c46186c2ed856f12d60c948108259240125ae2df85bd0bb6460c1308fea92ab176c4fe8a29092627e2486c5db0ae5241627e8d8a91fb06ec59243dd82460f742ed898287bb24cc2ee83dd12c91c3e9d6832487bb)))) (q (q (q (ReplayFast.packedGroup 6 0x3ae6020833107ca0d8270fc4031c3d0c5618a906e9ca7048475c49599ca625641c8838d1c8d394e7298e43072e3942902c26103bd3dc6266834d091e4c0a392c5d30e2a42d439285a91ee11c8624c880d0e3e1c843948755240a3dc227fc4ff095a105c1da83eca347468c2fd54119e163ec20a9c15307e1503e35f82a8a81b165c8c6540b8ec63f7c16252318b2e0b5491892c6a1ff135487f41ef8ac207440f7517ba16a17d42d7917aa813166484b540781f250161ac8472a0d718e4174906b1119500e1a8846e8f9f165c9bc44af887e1f3c257930581ce4c12939c4cf24e5424e2e99092a5af124c96b54018ad63d6a9ffc40908714fee2f88486a73f4e7c1e380b1203313ac80c53f9836e06e45da53598baa175c656534f8bb617bc73185d081bb037414c53198b0e160412f85a48d23017c348530d890e034c9a452a3839e3e0a92bc209036147869309100a31314349ef4f0b8882437c237804506c200b419784811e16121a8a7c593231943d62f290038ba6400a57dc2f915f543860dd8db6a133183c1478748a0d3112486a45378e5614da14dc6fb0bb24d3c3a4413585364e4406581349f7f1d8427a92369f2313c432a4135a0ba4e4409a90f49b6f17643a386190e5a1ae46db4e7f8b1e06fc39486b11b6f29bc2934cdd8a1616a48a7858299b7321c2e58896952f0bcc7c984f1223d27e6144860b08e2039c27c8f6491c71274865483585e613c427c911e8df31f843ba86b10d8e1be47f946ff8bd20bd414385d90c161c1c30c862f1eca1af436684d521c21be682a93908b8f1f9486544278996495a168c73f056909c613886210b8e09940bf93f900ca105416886f9084e27e2168c2710c42171c9fd8d7905d2057c132817f27f2105416886f98f0a3f9483442d18b7a186c2ee86210b8203540bf8265082a137c7d982d320d246241e5921713f2121c0618125065109c62e393fb04ca05fc9fc8d7905d2057c09882ef082a1664269830b1fca05041688db70c7241848bb85f10b2642642e88d29087a398c28480c308624b4431c80e7106a1bfc13885570e7e1be465785631a391be631986f919b6131c2b18cb68df311a437c8f270e1247842578d308dff33cc6618d131a56133c1a2935884e309c4319d30d195e0d1c66c427181ce09c4594827f173d09c684b80e70c662c746538cfb096209c44ae84951cfd18ce26784690dfe1be43968f2727be16a431948359a66333467e8d4d1a3e337425783471f21203626692a28b8f09940bf93f90b8e3f9c0a0830a8b8f2a5c132817f27f235e431c85c71f7e16549ff858b0aae0bbc2cc88ed060a203441a931911c54ffe04b82e9082a43f48d9863520c234142c984350a113efe8308265082a015c02a85f11f7d4ff60b2818ea7f705fc1328f5f00ca4fe67688308a7ef03ac4f641d585120752449c543112508462ac85e31fa101ae03582111d8509c6021911b01fe00ac06a827102b545de31c9176a7eb3d549f883aca7e7187c2834c6d85e20be463653f188060f2a6d6c15b007a0562349c0611b5907de0cd869303ed482e38a85af0a49036606c920aa7df1394282840509114fb62ca9220a52b03540a451938376159494a4b318b2216345984abd8b0e08e42079192896f12dc99e856315794cf699e8d4aa7d7138c80c51df8b26477a105c02f0416097c3c153e983764f6415153e7891e42d29f2c517190d4f8e2ca820305c608e28bcc7290d6245e429353e18bb23d229efc34d0a014f762d78f36a7b70bac0ac53d991f614a29ebc44b070a121a9eac61f238d4f4e016801b01f94f4650a80eb13714f3e21583f4a79333942c68d2aa78f05e47d9488d8c722232729c9591ca54f0e2cb84348d671acc95d432781721a8a0fcd0870e9607e409ac32702694ef617a8c64a5a31654101858686330c6418451b5a2da0d4c687c0310a2e0824643c3c520e9320e64392d11a1d252e1f980c10105250e2cb8c82815302a48da465f8172197a49ac93512960bd417c89428ceb0ba419244b7896e19d4665538f8b4a103c2c352d580c60b9496a5125817e087c89252d580fa4e6a95fc3bf2573164c74e513187ca44c2957c12705654a5e2a38570a2230da41d65045833e444a7f6c25b1f7608e232fc2450cbd0e2e1fc838b1fd93fa60618fe8a02b137c7d94fe984b23fa2004c00906dd387e1ef84349bb305ec70f46898d121b8c6ec4d8d9ee6444234bc24b0d2d14fe0f1820f0d050646822830f02ce0642089c113202a04ca29dc53f0a753276175807502bd2586632910d257d2566724838b1cb925464ac895125aa127c24c8960960f163c2c68b1e95e3125c24e8d0895c7306c64a82f118b92b865708bdd05f230c2570c2f505e62f324a7c94f15c62bc417c8b06929f2b8457782f115f9252e49a894b129d24d649a894098d72f1464e4bdb9e46306a49bcbc5126e0bcc5e582f518d524de5ec848f17b60be4617486185c624da42ec85d10c135f66c6806f1af949fe0238364a4db00f4081522f808217749175249808a040a917c3312791478e6b891db80de3562895c1e1225608e28e9c5db056a366a007c63f0012003c1b74f759c6a382c0f28df8926f3dd40bb82d6926b24d449b5183a3c626f28acc5cd0af622a28a8c1b30ce1433621f90cd09592f2e17982f51795381627690730161) (ReplayFast.packedGroup 6 0x3a7c7558ea105ea044a274ca2113ce0a2428384e509d22864220846f02ea437c07380fd053e034c06b86b90eba177c2e891b90c621cfc51e8f2313a118c629e907c8bbf177c2f78f971479157e2208f4f08dd13a68c183c1a34247b209ac61f27260b9c17182eb026a18c422489ab0be20f0427486ff0c161e243d587af106a26fc4f082f5264a29cc7c889d70abe41944ea483593f22a5a3d7c46f068226dc0aa89b48f571e2437f82e705c60bac3188135078213a44d489d31382182c2249419264a12644f447898dfe0b9c17182eb0c6204d44d583c109d217c44e489dc8dff0bac51582e705d627dc17382e305d6128c2248631026a26ac2ef83c109d21bfc0a389e68dff26f44f389d10c1e0a249928a0d20ca27fc24c91490f5641543e044e9947a128c5e284e9175e315c6468c1126d619b426990bb21be04c4073878889d326ec4fa84a3140227943d789ce878326ac2f885df026a0b9c17182eb0c6227ac4e284e90dfe20d41e089368dff285c4fa89e50dfe273a41ac60b106a132c2478cb0906b27644f688351f7d24de3058bc5126e32c2274c9bb09d2123c4d749eb85c60bac4ee89ab05c604d417586310bbe17c44e28a29139328944e48811132127165158a3d138a183c4f349c5937a109c50c49ab826a0b9c17182eb0c6211244e284bf09a626ac4f58a3d212a26f451589e713ee286430784cb091e109c383882b1e8e16ac3ba8ae32271280e1788c1293d70bac3188135135628f486f80e705d60b8c51589bd13ce274430782890bca3d9427c914a935726ac4f54a0193ca26ec33689ce93d70bac09a8a3893570b9c17589ab13e527a64f5906513d126ae5008bad1402182c22489c5097e134c17182eb0c62269c8ec82f30eea1d84504928b135e41944d58499152d280617182eb1402280c26684cb106a27644eb906513aa126494889be9407280422489c5097e134c1758a0323b20a24a0d87750d620a7c073845f21da283a501c2e318a9280622482e3138a12fc31884d30ec227c617992b8938b0b8c17586310262271426981051402174c8568c4913e2280c4d3923721da311c2478c5493e318c450082e705c60bac8568131138a134c0828c4913e23e4c24790ed13d9312617382e305d631244d989dd13e247648049394989331248769426989320d48768c48a15b0b8c17589c5020a42b451584cb21da2862856c2eb05c6279c17582e713ee0bac85689bc95c7148457150ad8c1e18c41758a010ba61d8c7ef8131028e2052500c2eb026a28f417182eb138a04142698131026a0b9c3188a0094070bcc30587630c5e3f7c2d69390940343b43059095142e1c1c3b187751fbe27944fa82f3270e4e424e2c2eb05c6427c4c4c449090913a64dd84e913791ebe27886fe8f571eac2f28f970ea61b1c4c489e70f5e27da4c4c74b2522274a3d5c9bf13a242b44e0476585e20b12274c9a7152e26a2125d229177d051e17982f113a104d617582e3026a17bc224939709be505209ac2e305d6051c31882e7026a2db417382e305d618c40a381350c3e28042ec8c4913ce274c3db89dd0c161d8c79386bb137e0a1c6c4928905ea3e0c4c484d709b24f840e89292826b187c3078a01026a4a2c4de89b30f5626bc4d482f30bae28247a487630eca1af43ba818b1fbe1c044d2828f1b1217a49048f1f0556135c27a824b01a200ea09aca010c1e17644e286190db21d8c7ef82891eca20ac25184e913e60bcc09a49c594062712500c5ef0892420486f873f1f6250849908f0b08160e0483e49c5940228644f68a0f138a133437f41478bde187c0a386049413175c38384cb13650f06a1382f31891051e17182eb283a461c1e085ef0892188c50484eb112e427c0a3941694131124504541da30e17bc30f904f283a1cfaa13c9ed099627c2a12cd1f0996350aa0ec449112e0f1484f84870c4a41f41d383eca15b42b49ca54198bd20be488f8f9709a61d4c85d86c70ecd4ae617a8bce9207276407589029413507425e46f9822a469a336c2f1051e1be46c446318cda0bac17182e7147611243188c3318f22f7c17c889721aa04c4269874b20121d0a318c4490c62134c50484bc8c6318c43ba86c7257228261e28a089fab0a1c92992f5235a3e0c14f8ee90172078c120866f9faa19ba95cc449098604c44f19395283118c66c48bf1179e0bcc7cf8631078a179c2cc92b91839508e2bf85d0a84317bc7d890f7090d507e2f28bf297972f2c645541d889242ec84f8482908b21148ec50858366421209ad3952016058c09a541b85e6447aa0cc74b16b12b8e8ec8a3295c32b8457154178a8a121aa0ad09f090919b62c682eb145d073616282c3046a19b40e6530385f21d0a93ac0f101f200c2939c163260545062c69272a19b132c93a4d29898e43321c9c393228123e62ee8d2887830f0447c50b18aca42c220fc3fb083d459e1749166a047030c9ff451380c6408a102c513040914462f88510903f100c40f401d80520072470c05b11c105d622090c6829b05d40a650a78182429a254c60f095116ee30585baa7370b949cd4c1f9f56307a93dc33724f548ee2eb923aa603187c9c946a18b1e1a8200ec0150039442e27793009017131c405407380e6442a34ec5810b0e104c34e541385c24b227d3c0431f4d4c0e059818ea0df03f407f804521f1)) (q (ReplayFast.packedGroup 6 0x21847f4401381864082002c7e9000a225402a80530f3a004c01180570962007c8df81010152467c68291b7105a235407581bb1b8501568e280538f3a004c01180570962007c8df810100a601548de93808f3b015c01184b10f391e8e26991c880af015c3f447a18b1a029a3cdc63905d20ca23ccc0eb22911e4e26986568f23078c6b0468785720c82257c4cb09aa12ba052c5950b05015e42b80a50ea623b40fb88e500ae23ca052c0a505721ac48be80e7105e0a1c15081bb11b5029651291b10f39015602a91bd1d49008e052802305650abe09887648517128c1e5405780ae014c15791a709a6285a0abc1591aee055a011c02325e5029e30693aa8047467c0114097850e0a2a011c7c7012e029415a8023116a0d5434380a711b51a1e2b58a20814f099c011885700aa1a1c2ab80a68d0f175402a88b50fd220bc47288a3256642e40dd81d1050e17ac286858d068210f46c086868a670bac3c84023812e215c052888500a6008c299856b255e039c41787e911ca0a1c43b85eb03a21abc18792428f2302042cb823a8047114c02b83b1015210ac01140a79be61fa204bc53300ae014c24484d310ae029c04b91b3050234143c887e900aa07447044791910a46b4475478f8b1a3dc2299c2b5014904ae2c6850d0fb502963c780a5236204ac51287a10f26419484091bb0f220d043cc879a825746c429980e702561e72299c0a5236223b415784d300ae014c8d38453025a015c02a801f002604043d18ea71d46285c3cd85350a66425a512c05302591e3e029812d235e1e3a052d2f3014e1d7c2b58885014a0c2402a885711e623943f482f51dc1288602b80550bda417a50cd1df0b96435250bc05700aa375c90085572811283e10482dc941b01149754a098406436416d85cd02fe3d8485b4a0188863c921c9c3931cc11a162e685c90b9e154497b86848257014c09549ff8b02161c12f8dfe87270e4c72a49f9986e106c61f45b3a4760a7c2d985b923e127de30b900693eb157478e49998bba4dbc2368fa692ab123c5694569933225520cac1952676330c2b48abe832b332c0ca8ac8841f102c731400f841e39f2006c00104750026007800d001127be02d80611ce927b65a5826b193527ae17182d693d309ac5a449e785f230ca4f2c451089e00c24f0c48f155d27762cb93ce93b7324c99a8c988cf341fc057867893b318d49c949d7822a4c624ead2d1081e42da4e9c03f039127461339150932313344c849cf8c16183c63149c98b2a145c1008582938b0b8c1018fa293833d749a648ab80ce22aa065c099015a10e2019c0330196279a232c50d037611924ddc5150a2e49d23f2c7e50be926ae17082d6926f3c8c79492089207124c2478b0c906b182c94447f1976e2a1a3dac5f10bde15ba3d7d26714ce1eae0dc81bb15bd1e2607781568e4b12dc2b68f068e07171424246ffa7a2242a365c303258e43ea33dc0a3078e13042618f5f0b96162233cc0c3087119be30e85088cd7133c1a6924527bd18f61f8863d07d918c62c7858d1639177e0dd91d10aba4ac2274c40f232111f62ad850d1f8511962ae85288783080428b81b085ef179c26a8f9e858318343078b64826b1b2c1244001826a0bac0008a1c851b094c83f400185d6000451382eb13720b9c17589f3132e0bac17189e3139a0bc41758a2f05d606ec7f886af1e4e4ea451d428b8bca1daa114ca95187108962b1858d0e4907de2f185610bed063e2b187f12199061e20783ca830719e4774410d85e20a3c749829f0d5e1ae435886bb1fbe1d743698d27058a3fe4188824102c6033c09080b90cde04320b5c4e50a0d044e35785071e4e4ce2000c00105d628ea000c61f26a20b8c089800109de08340b582f51b1246b43ba80b90d8e060c147874b0fc2058c09086790469060e6c487770d7e1dd43588fd516d905ae17589cc829704846df4147987e163462d41158b463a72089c2eb05ce27ca082c1bb03a900d67aa937d090d000630f80010a1100ce065903080030b8c09a82eb27aa052c6f78033006a3a540008105006a0bac096812f022a49b2065c147022627da01ac03509de0004019816b01960b8c173867b0ce60c0c6de8e3f044a0b0470e403589de0004019811b02c6063c05c803482d7046c0c182350cd619f401a818302d6046c05c818e806b36f41148e2680670414000811b09de0834019816324e63aec33e80350cd608d40c1cdd1024a378a019c11b0306046c175820d022a058c75d8033006a040c754410580020bac17182e7041a041487b8e32820b420430f850721be13bc0824183830e3aca089c2f91381041685384410c46187c09681050226110402b847d1e9a0cbc59580f102360c0c0c19275035644b41458e6b1d323a340fb8e848517378c0c3c2350cd619f49394105820a37ba0c1c0270531044ea1082b480030bac17182e7000226f44d389a905e60c0c1598efe80030b8c173830305c604d417593f309ca187c31182e709d2242c000844108de05d486f80e701fa044c7f986b90eba432c2ef89f50bde21e4a10863126dd044e4e990351c7d0006273814b09a603fc1e089db13a61ed457389d91206044c0c18187087e11947558ea11a5211fc38182f71d5a1ae41fe829f05160004146869287830f042efc2f31c7d0f064f789ed27ee0f02089c9d31206) (ReplayFast.packedGroup 6 0xe647284f2f9bc6437a50dca1b09922812324c5e51f2e19244f2cf1d13c93ca62848cab27413c8635786bb1f053c762d88462864f3c8c3ae86d9126e100499b8169064d3ba62f2828701d6125c8a54ee1868a33ca763c877023a4bd2762c49f0926258a75dc287037e495497e92ff0ee61abc2cc84d3020e1aec95189c0980b131c6024eb38d624aea2a6c8b70a993a868859283098e2cba01fc03f0086057a685c6391e8133b67508ced099e342a662ccc5261e3432756c4cf13193aae75589e193c22aea755c5611a7a123c68c4ea984aa422a753cabb09962aba752c09b015e10da189c31320b1297e52f8aae810b026c0424ea3a49a08da503c4cf140d3a8626584cd19ad2dee8768b7b21f125c64b8848f12c53a7e1a88bc49d3b16343e84e93802e021a746ce8d1d253a562678d089d272b0c2b08d489d1b15642b28ac69d0b36b40438ed09cfb112480c4d81835e161252fc4cb099e2a7a524ca4914bd331e020815e996b431c0184ca9800208e21adc35b08e211bc1a98de286b7111451e8de306b611d24e9c23313a608da626c4c709963132495c497092624aa21dc5e1098a135421d4c2982ea0d848404be3a17a2ada5c4ca730a112e0e307915296ff142428384e314e52dee1a88de296a33fc4886900a961f13841e384bc961713342658cd494db0b8c9d847a9832a1ea2451c44b1b011fb626a8f6f16151ea65f28c290ea61ac46618b85050e0a740dd8a988f330ae4783476fa532437a3b4c6bb1a4d1d36263843f0f523fca341c2b91b79120e2448483070a3f3228cc2eb095302040ad42c5892e1e62086c10d19950b0e17c8f271fbe1d0c26982c305890f8e26a91ce858704c4474410d93f6065408685d305860ba461b83e314da333417c8c290caa1d542698b850ed247ec92f813101ce2c3c474815d010232dc45180a7194d0f8e1748cc717c62e0c17c8769260a47ea161c229198630a43a987510d621b1c35d8c3717ca179414782c505860aac1548131048e0f8c42f865508022e1463486471fea02e43b743e38bca2e243b593cd01ce4f6c589424b8c7219d2086cccb13f632bc61b8ccd19862d4417c84a90a32092c891868323f24c049cb84df016e04c432b85050e9a31a41f1815f037e039c08646838aca0be414785e11f2e452c5f087530ea203ac36386bb039a349a28ccccd051e4d6428c8683114643748fc46838bc2424c267845f0ed62e1c86e8b7a8a330be42f0917511e61dc43a9875109a61b1c35d874b210e04c40f984bf087a42642868519216249743418d268a33336c5bd44a9986e33345a882f9051e330c9ac87e90952155c25b824b196e10fc2638ca90a32147c3f644a9986e33345a882f9051e17842548b7f2126228c51282eb01022e1490a876896ff131c22f876b16fd2d466618c3714db33345a890b114d932b626f86569443133c84944a997ca17942fa8a21186e12a417c8ccc895332bc14785e526b233347628cb70bea1d4c37d8375098e12a428d909294431d4c38586fb0fd232b465a84c7087e47b41ba8f471442039c1a084b3144936f63e98dbd0cad1e4e3c98654995317a4383862f0d7a1dd426982a9055618b40e781070b322702636c159029a04a2614c5f71ffa17945f34a218eaa1d4c9ac87e911461c1c5108ca9014e327a512ca2519852f562d085a3016108a61148bd5045231b46144a958b4246542058e9c845308a41788a9517cd39d611b8f6313a539ae2ea883e84230a1c1084ca59f4a41ba514c09b211d228e4518a291949395609c8c569c4f02a42c44e1d9f663b42704d0f30a11381607391089bff0d0413f48b585d622d24fad0410465055e97790b901ee11d4284850700820fa4071815693333024870468f8372396413587310d1e27d2002c005133122ae00288aa937700144dd4def800a3e9a6f1c00524e9375e00294128cf7001433d46cb800a1b2a34ec0050d3936fe002939e9b7b00148354d8d800a48c206cc00501b122de00288b69b0300149914d77800a4b52694c0051f9d343e0028d8c999f00147f44c27800a309a1dec00507791c3e002870e994300147024c8d800a4732424c0051091318e00292d298af00149d64c53800a4e6a072c00501c931260028ec6987300148364bc5800a333a5d7c005230110960028424965700149634b0d800a4b22467c005119d2b9e002922a95c700148134a97800a42a2543c005207502c600280b094e700147974031800a00c251ec0051e4128ae05490b6945316346534a258b1e2c3a510c4c7099e328250bd0910981282618881f304ce45a24f2d1390b564a923c7c59724411406267834d0f1e16a42d5872f0a0123ce8a0904891db06ec286828724ca47a2475c0eb24c1239603b93a289670bac040909d02ba0ed425948db8a1e4e9246ac2e910a922d62cb80810471228e2c68cc2912b0b8c504479d86a60d6c3ce488584064a8496847a7800a0b940a087a707924b2242bc005236a0d6c8b648398aee0b6a3c0c2e50f024d02416c82d05a6225a417c4150d2920b62c983c5190e161428790608fb743547de85cb0fb51fa63058ccc8fb70f146438c5309811f1e00289e5107200c23cec00506c2225c0a28d0e8f131744054c0052095015e2ca862680ab04f43c440538c1a3cfa011c35308dd007e0028595138a080c96885850b9a))) (q (q (ReplayFast.packedGroup 6 0x2c5e58b88f3164142d62fa90b50ea6183c2d886fb08c629fa975c60d0c1e2bd2974c42b27e149369268d36a4f7080c93d52e5885a373a96aca7307593f4e2ea8fd2a3ff14348ff52d38b06161428a83caa59328dc01e93e2a18734dc2c68cee9c4f389c4ab4d358a16430a583cb071a69082e054820b00614b1e2d49198a583105498c52b98b1e2baa959d24d0b1e123c59452b198b6163c57c4cdb8eca336c78f52a397f2133c5f64c2f98aa132c6234c2d985e132c61652a1a5d234942638d0ca5332c142c78c92a527227c26b831c9797163430c4a039796280a0b7c50f25b1033e067816ea52316342c78b1899b707cc0988cda9a6b33d42c88b4499c3182c3068d3496632cc467052838baa4efa93dc2dd24c64a528c3d187078a4c6293bc4d30b3228628ffc34d23fe4f7a93ac4cf24ed37760908ddca4df4fac058526585ae0c24931c2d702ee0b72930d38b02b1414e7e690530b0147165ea85809bcb47145a44dd39bca374a926c58f167149161d485088aeb145c2ba517b8b4e45ea921d24305f20bd46155243978e0bcc5eb522da45a0fca2bac0a90aea019c8ca523b89be1f1a91bc34f0b260f0c21583eca467137c24052258282113c1e484c2a2e702bc9125139a1ea45fa66accd51a9543be3a390ef22721cb48b94c8f8a2a082e10591cc940731645018c8ea463026c04e85a48aeb02a42bd857501423daa915c5e90c5a503c3bb4d07840e4732642c60b0c1a341a58acc850b1a163c58a4377866e0ddc98c4cd58b1a33ea511ca2304653216592859119a92f666428bc997b20bcc17a8bc8a42b0de424051fba3f6260a905c95d0b1a25e28fdc56312f146662ea92329b030e1c8cc8fcd015e36028fcd38b20220b628f8c52d22020d3467b51e99a3e123c6a151cf99de123c66c4f6b8a2a46547b585a4a39b0f0c83a50a3878e428a8e4c60f18b918c63188b410b2233ca8e1d1c3124d47162c78d4aa387163c4bc51bf8b2a08ea8dec593234125462b9819512a146de82987569dc33b846894d099a120d146754cd3868e0d2466951b1a1020cbc6144cc1a0ce33024a8c9511e0d396e2f28c629c9b46dc2424e4787d2032c779439d8a12141c1cdc0c3080e10d21cac4ab1cb50e3e72691b107360e747234193871e0e540c94cc18a1e228a484c1d11211228e66088a3006146468c89318a377143c47c4e619b86078c6e24e4da36239341cb8e60a36f02b47ec51b587da3f341c951b3805a0d8a8d8ce491cba0e647324de5823a3792694c91d1a51389e4ba841b12b934a621a84091a52028c71351a1a71e160a8cfd1951eae4e3c28a8f6aa32b160c2c2806901513f1e0ec8fc70649423670991c31c05373e02283628727373c1c94329883633ea191c3290646409412b908ca30721e48c0c44121be17bc84083a52619271e639834d18fd270e2c69092885f270c26489c68107020c2178508a2ff49bc5fc517d8bee422e3a987550e52422a8bacb112005450e0338063228545662da8468a2a34f3459444b3a3da0dd407384b2a297124c5c2505f899a400a691c06301c9340682f8d01098e348a4d8c9ad099226c28a4c61f05ca055a891d06b12ad24b6496848f125d44860dd9252a21b1ac43b78a62a217096c11950cda3ba31244a14a43948629640dc8acea15b04c49ed49e58b22133c1a289e4a153133487a50a793e6062c51350998be60432280c48f0a01425617393648e43158c3904b118b4e2c421fcc0bb07f12dee3de8b7a910b0b8c44249ef80ba27ba848c445263d13fe26284fea11f0b4c9604abd957a160a845c5d524151cde30587369b7f17bca084d8d85963632349c0510d25318e26593e6984f09948ac471780c6309a0b7c16f0e2d16ee2c785ba964711246df4b118c224f72035c26700d5064605c819090af1ef442b4a378b2a28da20ec5d924c90fe61fc841c9057183c415490392062c42584c5ef24f526ce7878c6291ff23fc4d949039612240c24c8b22a0fb0e149b64f73808a0d921afc5d11ee611b41af506d981e132c5fe506b8926127c4b24f4f805a0e147a7506197da13346054c41988213146214bf597ea132c993505f9a02342282cd3a101aa3b4282ac5f30d05412e542856518b541266de8fa1057112ce1a084b297572eac2658b9ca083187430f8232a077344c2b28aaea06b1ae495d50318892137c92c50278c724552810c44924b124ee530848f14b924e649d848f093a24e280ccc0f091e2ff2509cc170ab23072503ca07142540264d784cf1359401e60b856514ed3fe650a84cb144d3fa698d8bac9fab0a1c5e74fcf92fa24f417a894c9f8705dc7b04fbf88e2500c6f14fa79752123c5cd4fa58bca178c60a4f979fe2494c5e64c058286301426085cf1d2130160a184c28d0b170c3424bf787021c642e781171d221222508cc0517f128165028a10927724ec24b8bf69d2b13347c94b0b96163a546754f919a36123c69f4c0da4c62e72578cc0d091e2fea4b8caf112e13dc67d08f5e9edf2c7c2668b3c9ebf17c41c08441261a437a5c7d2e51732133c5c74f5d9f2644827a7c44b26912646609848f18011c662f883810e3126364c8898c940b133c5024ead891e3e4a4c7cead131d3a8e75182328f5317cc3d44f4d8ec63c9c27a8d889e7f165c8bf4e5182163baa721c49f093225d26e7cdcf1c86) (ReplayFast.packedGroup 6 0x1d4c17d87d1a4be1f4453042fb921e292c522849d1d2909d652a8ac3279a299a0f7cfa1131a29320c4cab9154213345264109842226540848b07259e286c3d58fef1a7e30845de8b47130212747d44109932a084496785f3057204240c48adb03722b8a0c4c5f303762b8a084cffd0ea61ac41868631176a042495d9061212504267fe875b0e461d4435d87590d1a248c59a8ae9167e201c58d8805093a0a1c0e884cd25260ab4154810905f6062413a81ee932b4b3c4ca8b0714361eac7f78bbd279a2d1a50dcbb9183647dc5a249959ffa1d4c358839b042226543c98fa1158d26564ca839b1f42286a4cacffd0ea60e6c1088631132a2b1c07b915d21262e845c64ac7a1262e8494549958c62182c2e98fa1251e1c1a4c3cb9125762fb2108c987132a2b0c5638a7b14ce499c1084995932a261c1cd85f30572412451987ab15c715bc76b49958736261c58390df01ce26543d58ae3232614346a84ae39fde2ef24cac39b1f4228cc4c3c39b15c626544c2c5f3057236f47fe8753162a261473f8986932b2c847fe87510cae3e84269865505de280452689df132a1dfc7f74ae39ffa1d4c358839b0be6412458a879315c62c9e5d0899c95c71ca473f8e59136d28067d08657265e101c31c82e11c2e0c941ce80c3203a2b8c6fa82d714020a547df4b17a40a3dd258acffd0ea61ac44e592691369255612284208737174c1cd89551d1a3aac30590cb0ea61ac458a8a5f16421c1a58ac5650ac22cfc5d992bb182925561cd92cf149e2c5479a8b1712772c9c2b48955091e24ec68d925f148d2c9e2969101181a3e447fe875324be45e42308b2692ab15a40dc81bb12a9240e2f98b8724be240a578ca55158649545334a4f8be6293a510ca2115cb18c48494a21961630245c747938b1e2b942c6912115a110a66698d08873717cc1cd82b91b7a28821cdccad085217cc510856f07364cbc21886571d0a05e420382e9227a1e4c1258ae3199e0ebc1bc847f024e03bc07a80a91bb51e4e7428c391d250e6e2f986a9259e1ea457884930736092c2fb82ef0ea61e4c3948d1a95e317cc3548a4f8ade3992510ccad149e18c42f986a91442424c5a58bc1159635346a893f90421293e502898f181226c2503c265064917d668a833c88c739f49999024885318c42f986a906824b3c21485f70ea61ca42fa8cdf149e118a2fac5f308521aa42b785f50572331478345f58892128c2f986a9259e10a42fb87530e5218c42b783410bea0ba46638365005e0cbc19881dd2682281c58b81550a4a2bc467685af21e92c5e5858b30940f3b7485a8f191e363bbc56681d10db917d63a987290be618c4354834119d634ea214d03d06ba0d0431c8cad0bea3ca47b992170cae139c9978f4b074610a421882e91de636f431c8f29227a049461c8b89234e092c1038f570b1117d631885f30d524b3c2fa8155140e2c5a2faca050be9293e59891e50a5a30340dd81bf149d2cc68bf85f70ea61ac47d38b312576424c5614b31a6162cd258acb150bee123c3a9856925221ac48bf925317512c5e8f9872923ca14b48499267177917d68498a3288c7337c96785f50ea61ca435886fb162e118c8f290eb17f62e7492a8b2688c7118c7ae4b178bea1d4c37d8b1506ea2cc42c78b169a77493c8454ceba49e34ec58a9393091e4a446754d3b9a76123c8498d1a9a7715a429690931a75422e3a985d31bfa424c8458d16a72716342c8899e9e3b06dc7654cc781ea331a40cc599103137f637d8f1c953b2a746fe53918fa629cc99753898ea64b362fb8ffd25990e6e997839b0cad4b2e07d815e9d274e247498e1c9d0b0ba474248a3914600c42e783850915387682c8e1ca16b297c59090b48fa31f4452d492f9f424b2c49753878c720ba41915381899a424a510cbfd17e22884612536b9576133455153659cfa459c17590a31646315c0fe8232a6b32ca41ba8b32a673123c7d453358be64122764cec9173d4c9e31d93789f5317947d492baa3ef1f1495d476b8ed647dc1448bcea64b17dc3a986b1085e400a8a5cb9f23da2e9a642d14b173d118e2d884631909285e1e291df25a24c6420a80ad142d010651b804127c545d60bc80b0a24706dc1ee442f885e21dc4d8463d878a477c98c9231081218f278ecf1d0e0d41ae891906b092e32ba779c657265e139c6558ef297a7124c1ba4ae58b1a163c5724aad8c1e155c17c8fb70b3205bc3544a1b9ffa1d442f0860b13be18c480147618ec2183c80185a90bca46640dc8aee8ec32f4c57e85e5037245d20e6c60b0ba61864366864b1f26178417c87611f6e134c0e649df9436277c50282c3139507362cc8557051e0aa415581cf0a62041c0e689c1092e2ab2526c5e10c163ff48018753149a454c2c68a44949b29342c88aa09a37346c68b8ab31cb22cb255ec20115794c8e59c84cb165127a64f48ac8a64310941fa530b891e2c92752c53d234d388e04a80a10502451a419c5431065383e752907e811302242844a9d9c1e078c71149e993d23262548c3bf0161251624e8944951f2a749854a8d95222a2c547850115194c7e98d81d1261d4bbe9778abe928f125c4a3531b99ee16346a3530fa5e6305a50fc1e30551282e50f84c914154bde0dc919882570d3409552f38b1a2fc2977c58d15452c86528859115452a7626284cd1539)) (q (ReplayFast.packedGroup 6 0x27433d498580ca363238bc0bf0e2d237e65290ec901b16547a192b518ad1e4e2b78b168ed344e47a345c788ea2aba1e7c7bf16c107962c68b9483b34f3452841cd83720e7a0a1c287051229a2084c1b7168100562f985d30212073400a81d907aa17840f285650ac6050c500810d0f264dac1e74143802a07942b1856502120f542f081d9039a17cc2e98143131a42643c983cf879e412a0f2c109002a0f540ec8557039a17cc5178a010d52065436e8b0b1a6e079455592ef1d59079681d8c5b200e123c17c90cb0b8e1d440f28768828700943388203146e09e400d86a90a1e1e2c4ea899917aa30e40a18df483b3005408485f303b23e3451741d98b2a155c9ad9167101a17042de85bf0d5209dc4c28a9513be161c7aa83cb0aa200bc0ec43cf955a401a00ac3cf002a07341e88ba115951f465d08aa487a3163467e43cf9a9a005650d81cd002a1e4c1e793810fa22a8a1e7c1cd143600544df8c5521622aea00accf311be133400a83cf14363ff43a9870b0d62073408482e718b63fcc84980e71f42482c24e89931a5610ec1e88159026209224c9c59526f242cc9b248df937e34da1e7ca1b137e178430581cd079e1e4c46f899318c6268a46fc7930bc2182c82f860b1ffa1d4c4c789c318122aa21e7c109137e005469b8cf30b2a3ff43a986fb11be344c24783cf26ca34aa50dc01514020422502d2fb0a5928062ca867127c6459c031807b132a30e44ea85cd015204f486c49df8fa62c3c93749bf821200549ad85bf0b2a18e440689850b0616649a89096934730f48588a9e931f133c4c747938b1a1f449774015802a3ff43a986b1039a28bc3b5879293334b444ea83ca8f27424c563898c8ed74bbc89092f2808301049648474802b04243d58015039a1dac3c986ff1a71263e2c692808ed728142f0860b2006482c3dc8d12802b17840e68015131e437c073876a931f28bc4c787930fa342c461f4793a5de1f4200ac1090be619c451b80412592005400d87930ae616541738d731ea1264e61d90b11535263e2c687d19742263c84947a38bca3002372c34d174507360e68bc0828f4bcc8438146839b17cc8838b95021216544c98bb50f461f442ee937921661b9418a81cd132b080c4428df514da103c72a46e58ce207367fe875b0e461d6437287530dda1ca45d68a6316da2d640e68811170a3dc45dd499382122ed43d1935b0b7e170c2ca91670fa6203413b8841130a160c2cc8305130f2d6417c8b6c930b09dc173821f02b64cbc54386569083165410190b710c22f548d0480da6b61654173824b0ce208cc12e907b06151e8e3d18b952516270a402cb950fa32eb42808b9e8f471e8c3d5c5dd26b51e8e80489c317291e4e13b8639025e2dfc9fa8317110911f62ca9364879f42bc21d83cf06e90e7e58892c7200507362c6847d073d06265c9834d173904260848189039a0f5698b8d4c839b07342ab85f30dba06520e6c60b042207341ea856514be17cc88392ab200d0f562b285f3220e401c55192ab099e40ec8248996839b17cc0ca85570dba0f5458585e10c1617cc28781950aae174c2f883810c6205bc3428551220e166412d8fb71f261864177917f0d7226ac95d81cd15050f562f981950aae18c41ea816f0b46195c273939087ab17cc2ab819507aa1b761c0868523750f562f99107140a174c30587631e4e186435c85e10be6143c0ca85570be20e040b786850aa2166412d862d05de26ac4c992bb1f7226fa108d3551681062610885d303120f5459082750c163ff43a987d10c16292c52290a914810f56108818907aa2c1c3d586dd279a2f0236ecb111ede36dc56f43d5821208443d1818907aa497c5ca85e103123ff43a986b10f261ca492f860b2656417c3058b811ee24a2c8a943d5842206247fe87530d621e4c30583d513322b421eac21103123ff43a986b10f261784305905f10090e7e2668499101a106c1a384d507aa1b741cf48058ad2222c56b4189900a062413a480594023ff43a986b1100a261c58d48059ffa1d4c35885e10c1620142c8905f0ad22ea49298c0a900b2cd42668ae4819f100406747a384221e8c59082750c163ff44ca8753134639fc52d8a610a0229723d1c2110f462804402899f108233c45f99339172d21061a6850110822ec460990350e61201659e8b1f0a022cb23d1ca21042308443d1898504e91e8e50d82751f422c847fe87a3100a1d4c3a883410e5229344ef877f0a59286e50d8ab314aa2b0c5528a7b14ce0d345788a3f91f6469250dcb210c163ff43a989951346497c53149a3948a28fc52384cf250126565508aab099e2932108c995042217cc50d904913462ae473f89bc95731d4c17d4a1b842228065dc8c1b22462d124cac2111a9a2d2c4ca8841133e0d349e68b96933f4f345d149958e5a1d6417dc5f7279a3ce2108c2110be6412417d8ffd0ea61ca458a92fb108120162f0860b21f211d4073932485f717cc8248ffd0ea61ac417d8793164d1e8e32b87a314010bee2f99049133d08467fe87530e52084417d925f10822e7c1a68b9485f73ff43a986b1130e16448498987099e4a8c95d8b9a84233ff43a986b104221e4c17d439b869a14b217dcba121262b4c2678ad084232c9458d84cf15c907be6049008821317cc354839b0422042459085d304ea182c7fe818903de) (ReplayFast.packedGroup 6 0x4fc06d900484fb03d4984425d84ba0b2417d87cb028e323c1858593134a4acc48183810be2236c2cc827d022e39f424484d3212e09d4688876084fb16842d182e917aa2a5c03b83231f6603bc0af425d85921f2c0a38c8f038a164c18589a505d209741e291df190e04542cc85a104b60c8c13e852309a6425c846827486470f142c98077274245b497283f085930c2c96785f70ea61ca416492b312750b2618592cf0bee1d4c36381470b262694174825d078a477c6439319082a07cc20484c11f0a04c41a0883f279a0b2457c42fb8f960c2c0a389a505d217cc15c87bf05f60c8c1908c87203a449437243f385d217348af85170a2a35dc62983f3008a057a1f9c5170a2a17342c989ab1aee15fc1f9490d878a4d02482c9a50bf61d4c37d870b2296291c9e68b29167212bc599485d8be621749e6888b925a125c24e8b9890bf164c88b8581040e2a42417c59309da3f9c48247e5878a477c7de8141180a20ba3dfc1470b260c2c4d282e90f7e0ef47c347bf83120bec1e28c871fca130217dc5f305f5148e2c983c523be1f945ea9318877b0c2c28792cf0bee1d4c4d2814705d2148c2e583c5112e4dcc09f86e500fa02a217dc25d128a217417d885f0ea509764d285d50bf61d4c37d870b11164f34750825d0f7e0ef2445c5fb0ea61c2c37d89a51116251c42fcb831a22217c5fa488b96ce222c5b747e5878a04ec2604523998a4b3c4d2890d0e161bec2ea93cd1d420ef43f287bf0a464d624a3cad715be2b4c2578ad4921b296c62888051961222e5b184af16c920fe52d815515b22dac5d58b82900b49c45cf46e59df63b4406a937722da3eca1decaf515ee2bf42578af2861726940a3830b0102165c31c8f871da241643e989b10cae05e40c48fb3077a092a185c14706164cbc21587a90926454464245a9a5724484528430b934a051c2f9863905d23f5c81382658ae6369212ed2b12572217c5a5418982fe0c2c12e8265222d051e00a81b3134a06240a393350b5220143728f370bc2507a402c9a51f4220122d4c5a90b6e3f42402c58d1e6e17842f2883f1825051e0c48147002a06cc4028a451115201600a8857134a1dae174803f039206840d28657265e101c2ca876b1392161c4868f570495062600a81b303ca3ce42fb87530e5214b41a09081002a06cc0f28f390bee1d4c394852d1e6e142c7f78857134a0624402876b8b2a154c71482e9265e4d6c01f85c1039206841028ce90b0e34a44ef92e8828f00540d985fb0ea61ac40a3876b1115154e0179184844f33a461c4147802a051c0d985fb0ea61ca40f28a04828f20144a38015134a06cc42b85fb0ea6154c07393a1044e269400a88570bf61d4c363894705d206cc0a3888a928f00544d282e9007e07240d081a5005e1f4c0d9885703ca3ce42fb8fef0ea61ca42ca935b0f562724296858719d217040c4840f17aa4fac1e54945928a251c6214a5f9fe64c1440a41478b164bcc0f283dd036619c40a382329497292c5d84a2194be314a3d3c1410f4e03ec50690e6920717cc4818cb2932328845ae4857838a00523cecc13132212648328be68ee3163c97b414588861ef42ee82e10b26419486a88971ea21e740a28f590182215a3a2c74524ee1dc238bc2e3040619c49f1899300c601fc59589b322e61c5a533d20924ee3622530c50d0839297e10489b294bb17842f28a211e711e76221879d1f0926967c689a5178230941ee81bb159526c62cb914d08ce170c2df89b094b7163c56d4a21a79a2bba160c5d50e0e44dc16081bf25d526f62cc878a9033455c40c916a8fb70f1496888850b961f6a4d8c203276627548878c38934b3ff43a986b11349269e81387a8934b26e44e69121132d26768ef90d50b3232fa42fcffd0ea61b1c42f90870b3207cc88b414783e6051a4a0c2030f16168c932483f8b1a012c6dc85e5093a25023e2c34917a51b961ee92f2839b1b942b281cd15451b96372804103660f7402081b325e6222a372c1cd172910be0d985d3200e0f5430590f0879f0a247ea41cd839a4a7c4dc8041036606720e6cf8d008206cc2c68ffd0ea61ca429683410d62222c89b842f03990e7e14a89c28587182c8e44041808228ba0f7c34d08d107362c6900921261b942d34041932e073460480410585073616181ef132e159400a839f0bca17dc3a9875d0d621b6489083cf039a4f8c33880bf04ce40b441f8310839b15945688a2103990f3e2e98a37079d0e7e5a992f317410b0e0f78997002a2f5c2f2856516e21f1489041ef94b616344cb839f174201062b281ef136226944de8ffd05ea1d443ae82c30db2269c63280411339296e2c689970aca424c5d089bc873f265c00a839f181226a21cfc58d132e2e8452d85e5132e16342b28015073e169c80181b9069a183c5678b7300822d7a52dc58d132e00545d08b4e94ab07cc9bd483f85de29b22d3c5d322fa16a42d3883e885f11d487c80e7085d089624c8224949b3d7c66242258b1a0892525d3cd16790896112834722f5291e5a5925d184929162c691ce946f07945da492b92562df2510c58f0b1a2b4250dd2fb2471051e0a383d09387145c92b49bf8a2a341a4d1c5dd1fad264e28a91cc80471114011498d8c163d32476c4c726390b36166908e905b176447647c7a2b61f1a3edc82d0fb5063e247818e8cf7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x82e03e911881b701542f980db0aae276c88386a904220f5475d900681b7097437285090c3e186c28289a50b26081423a82c1246e036c273850f070217c41de84e107ca0eb2102c05504ba0814215933b0be615cc15a8e34840b09742f98505040a323c3c18993246e26fc20a85a504b615cc2884205934a015412e8505229a142430f827d06aa134c2c985f3056a07143098c6d01ce03bc10588e5040a276c88383d5108a412a102cc5100aa17cc15a850504f629742fb87530d6216a4801935d09ca138c05882050add184e0a38a2116563a44018830904c2270a216c08105d64424216815a85f71b943d4849f2386158c02a825d134a29742fb87530e5242042c992a70046141489e8bc506aa00ac27284e70c260f940ad8fb305f62cac8dd44758f522464495856327990b0603e90ce81b7097437284e709ca015486e914d134a0bec52e85f70ea6134c23a82c101b6131c24b896e81b7015452e85f70ea23c9c2f980db17b2307a309c59307da34d41de44e380aa0c0c7808efd17b2253c18784c7279a2dd217dcb2b05f604f487d44e1a79e057c1ab887a877b164c1f8858120ea01dc45543558b260f1427084e307e201dc05889d70b9602a409f889685f702a417d905714410ade960858084bb26942f9825d0ac615943d48355220e401c35482b70c250d562f989a504ba158c3d485650d520ef415bca4d06aa278213cc3c30061097602a8593134a17cc13c82b704ba1d1499389508e8b0a04040906505d644ca140c08105d6164c45a85332212056c0fe820120fe035414083f123160fd212ec0550be609e415b825d0e8a41949a1474584ba09e44d2906521be1ea484080e7093e12641a0892f04fe248212ec27904ba11d630b876a84bb11d402a85f304f221742fd8753056e17543a2827910ba097223ac0550be609e442e82b708ea1d843b5c58f14b6470c3dc8b288ec317ec3a985d50e8b36643834279934a3e8437282790bee1d4c3588fe9203244844f046e58be6015415a8e328c27381477545a98b1e16a452d42798bc209e229dcc7d098a31fa12ec055134a149452e86170c2609743a28bc918c6280a292c2e5121a172c3f244759d424f34402446da6c61f1a217c3c3069e1454978405580aa269423a846d0ed6005202ac05508da15942f98015220e4dac977842e88eb215c236c475134a11b482a447588da01542b285630be61ea488386a9122a293483285651576401c34f87530df61ac481d8ea701d6472c290921288db01542b189a7134a01542b285f308da2ac488480e7220e401c4f08eea88db269402a85650ac61ea41aa89e100aa0ef62b285f3220e401c92e8a5086f71c549569198828f04f40778158828b164c1df840907d9015602a81450f56051c4d280550bba051417487d322121e4c079837b06a611b401887cf015208044e49169116a41d42078f57063e068c29d8e3486f7269402a8147028a2ac488480f305d21e4c3e9909d23ba100c1e18031040227248b48f571ebe408a191c3e71a1505162f981450c7201544d285dd028e453c0ab82b9270d05164d282e9028e01543c987d30be63e8483284410b261ea4191814506f60d4c5958a2123760ef417e82ff08ea414c417848888eb171405486e527310dee2c9906508ea03cc05482fb06f646ec59583c320f90dee1bd923127fd0c8e0a380550bba269417483230ea61b1c35887290ea241943d4859308823e843e985f30f3a0d04292850b0a1a20fc2f891bb13fe46741e283e50ec23b440bc938b090920fe64782e90b2641947d08d810ada210441f815f02b23ae4098938b0b02374c2cc898112e6418c4b6483f81e620fa420c593230d20fe1748e470ead14964d2852514b64ac495c8e43148e1efe17c8a5e8f3b420402a437b8ada46d21bbc37b06ed1e4e07d93088ec3164c1748fb302b63e2475c91c48dcb177407980fb015246f410482cf147a1e221bfc5730ade0dfc1d6442d81aa4dda1ded01124c10c8e7fe85fb0bee09e62f2879c80ab051c02a8597134a020476883230b7e09e47f2831522d10c8e4d2814700aa0204768806505d209e40bb8fe522d2443c45a8277204a00fc0e481a3108109e64d2814700aa0204768806504f20c2e4ca89c484f326940a3805501020c2c8848ed100ca039c19183bd085a0c8413c827716460534096442da212020476880d500ca165c45f827504f209dc3228b230b8216f481c8fb2877b24e404b888a86474424719859704ea35c43224275a2d214cc10090a484bb26445258e5b01b7267c596405581b607140a38593061626942f980550b9616fc28783f3121a0c4c2b782ef0f263b5c13a85690caa13545244055828e164c02a8073a0ce3faa02ac9a505d2051c18580db038a164c039827d04ba0c8c9598903077a0b2404d8077085a057c02a932107e2031417d834f0afa462c59589b303620c5c18a88931b350ef69678f3512750976174827d015602b417f813904ba206c9088dd70b9e1e0c2d2838527f50c8e4d282e9028e0c2c06d87e5149e0b2403b815f01ce241217dc783222e0824018407381b617cc18581470b26269417482b910ba254412e8f070ade0b2403b8f8900e6057c09e810085932f5442f425da03a0bfc19040db8f960c2c0a38593134a0ba412e85cb0b8a3e1c28b83bd04fa082c0778159260e) (ReplayFast.packedGroup 6 0x13c404943ab882610241d544e387d64f0c87943f98dea0fe2254cf550901129e1438f2110ed11d61d2908088a325e42ac898283eb35fc31341899ff24b7c0c485252541062696f906d08a23404254906d0312083427184751a22270c29190870eca017c0fa8163100a26fc0df826d25fe1dcc97e84f10802129c02680928a4712a423a906d03121b1c36993bd107d138e83692df08a312a40c484510f9e50947538cdb0d8a4ef2228d06d25be12a40c48c2d08a2148c9de91a914cd054e1e2859323be138c15b93190b82130420481531fad148e62c84cb189512a6254805513b512a67fc82e9095243f442244a98b264b7a228ca81099629fa0c4d2df26463fe425482e913ee0f14292894320e6225c20484510b82186c2df90d526e606243874451878a250c174852520e6225c204808122da11442cb857b190e4c6410085f10a460a6468745238b2e0f144eb8943010214cc8b38ed1150e148a2bdc5cd0b8a145c2bd8d0f1169225e040916d08a20f142cb91df139216142e585cd0b7e17140fe8897134e343c8df49f7895227dc64180551a0127de99192df0f1e12a24efc15d03e648624cfc1410406267a4eec2f1133112a6254932288a304fc228889689534a847fc92df0952277496f44a985d6050425443d58b2a0bac11d8fe100f60f524eecff905d61f3c61789dd0996350c40a8bac93bb0bac5cf88151a3d276e68984cb1a6d270e6268c40937f3a846808475100a2fd493e8d109363429c48549a792862a1c25e499f912a3dea4ccd10901ce3fcc35786b11fbe1b4c504905c902b0bcc04089990da61ac43638ff3240e20524ccd00b04ce12a42998131210916ce2eb85b2930b0b9c9d9820314da22144c982db081e3d5c4c2499585ce16541018a6d110a103c4c8d2311eae3a8a4abc597084a0b0486642a18542491c35b852b10e71c048ac48638e620a1c92848398c164a1a1b3c0eb13ee0d9a3f4d06717a91e068db838e897312e443946139846140e02a8c1689ef07146c7839d94a60e745db92a915b90e765608bb71685042e08587a91995092e7cd8ff282af22d40ff8612821727ec0ab8cbb0496255c085818b18d1042e46a824b12ae2e140ab8cbb194e1334661858d0fd22f9497c810b25b5092e1ce8be5096231a40ab8cbb13f63e8465784cb199a17a41258cc30baa329c319835d08661634317898d09ee3c521cecbe5096231a454c8b8502ae32ec6618ccd224206ec35792ff1e4e13545338cb682af27ec2ed8635073a140c65b869919861e04666914f17ca17a412585d511aa4d4c2638caf02ae0aca3c0c8b91449140e05b84df26020f84281439d8c6a092c66185d5199a329c2c68be50bd236fc65784cf26a5092e4fd8ccd17ca0be461b82f518d20b8417790fd049632dc3c081411071092e2ed8ccd17ca0bd4634863705f230dc8a7824b087e0e72125c5db199a2f9417a8c690c6e0be461b914f04960e766df8cae8497176c6618ccd17ca0bd4634863705f230dc8a78ca705de1fa44318cbb073a092a431c86324e926062f482a926e21d0a085c10b195d25ce95d826b1ffd259e35886fb12cd25b60d9801492cf0a7c2dc927892a7154c4cc49518d86324a4a5cafb15d90b7e59582de81bb068c06e438b8ca61b7c1c5852f0add251e29881e7158925165218a5916ee06dc580493b8c6e19d23d6c28f0bd246b480584d30daa1eb42424939964a49ac5cd454588ee15120c9c38f2106064a31ec593142e18f2497d0d90b9a4b42486c5b714aa33721dec2e50b260f144868fbd180a17042e58f53077924b60dc8a78925706fc83847ef8bb21fba490c0f72292057a48cc55d0a1a14e248bc21d038920663a987510e163c9c40c414b99ea2fb417a8c7482474e14091814a9223377471f490f83fa08e2484c95315112416057901e92032424480490384b6393c11848e5802e46ca19ec33d079522fe20485a49157105481b46c3957e09ac5a0469d929610ca206c40d09d9091e0cd82470d2114463618b7b088600647b18510885b10b48ee44ff868213fa205c40b0d39222e305860d1a5921ee2eb85d9173d217e129919e90bb175474e48498406274a422cd41099634721bdc58f06f521068ee894306820ed48eb483f907e2aa42638ab4907f1314553482f80f203123e7cc8b0996320229dc5d50a751f1e1358ada8f731ee47e48a508f7306e40df8a628f3b48b4219476b8b1e2942270c4e1121e06ec48b4745a7a64242146c74505191d8607d8a0d08e51d1607d9404867f164c1bb83c3067d1cbe6a084cd19f51b962ea84cf0255184e01190c1178916a62c785a88b630ba413e45a9837e466229dd0ef0b5e16c4397852a865335041948cca8a2344b451144e38b2643541e282b686f7182c1bd44e1837e24421bdc1bf0baa0dea23ac9670a750f965ea911687ab0804236435583fe008217dc07b259501fe03f835713b90a3674f884884eb164c1e1834f07d909761b18dcf2611082e35886c714bd08161b18ba481b701542c989a504ba036c17580811c460a04102910902b600fc06a80a9051a09d2102c28112860f142c9820b01020bac2828e290392056c4e481a302f23ecc6bc93b281b7097402a89a50be6036c102842b0ae64cec7d082bb1c69081606d89a504ba3e84284861f20ca0bea06dc6e504ba081406d842b20d5)) (q (ReplayFast.packedGroup 6 0x2a4c17889dd1e3e4b6c188821314a10dee09580e714c60a6c55d837b15262b2c53b887705ea1abc7938d892752134c5f1437b8536164c17290fd15922b2c20c89e106f6432a20cc29b0b260b9487e8ac902562aec07b891511c60dee3a986b10256039c3368a628257437c14d8aaf031204ac56489e114ee3c8c3a9837b15462afc977834d0ae90dee06d8abe825704ac2588419025618dc565829b03122abc5318abb122a03ac248873f209e2afc2ab8ac50a1a19ac1bd8aa30f1e2942095c9970832148c562856b14c62a4c5658a7702562afc75d910914a1148e55f8aaf14ee143456587ad2212298c54987eb0fce29443b587b90a451eb65318a9315464bbc4a3466d90ee29da20cc99713820a6c55d8aaf021612340c48acb05362aec2588a9314c617bc08587eb0fce06140c68a7705ea106455b844922ba2a14181866d0f5a134c25e88b3131210cc40f810713ba3a643b9821714a1106617a85e9050e176426a90ff07c64bfc8d68981083208646d749c1955e0a6c55d85db0312298c48a80eb03162a4c4cb86371596182c5318f410b16276a495c5e519fd23a681488e88dbb0bac36e490f8b1e24aa481c595121d1e9e6ef890285f70bac17d414785ca051a0f7c4cf03dd149617287a6877b0ef42924995814e2efa451c5a1257d21762f888a28f83143c7b54083807a020a3cdc49313c915d62eb8dfc8a3b165455e4301860248ea1bbc51506ed118e28785748397011c0e5429b932e04a642e8aaf025224542318a93132a29da094c79b0d322b2442e8aaf1596118c5498a6314ee0bd42f085d70c160a1c4e080e70252041c3e087730556118422a845f0d7a192c14d86190a3a2afa4e0ca77050e21dc04b86af1e4e1aec6c489c1241121762318a9315963e8448a885d14ed1e6e565879b14c527062ab84d30b3217a417a8f830556073c083853113822b123cdc463152629dc15a88b9275e134c97f87b9157d118e4cb84631f421e6a231c463132d1e6e3cd8aae88c724542318a768f371e6c5648055157d1e6e3cd84b112290d161a2810a8f3729dc229811b08c603fc3cd49dba5b629da446c9a5157d1e6e53b90df155e4f4453188770d6a1adc396870110f2155c6568ab723da12540858d0519ce2b1455f91891545118e08d82e908c6171e0ac938b0245118e08d80e713862abc4ed8ac90b8e0ae424b87010f3622348f68463156d276e07382e910f20db465686570aae101c55b84d3098e10fc90689db1a0a339c5628abf23fe2a8a4edc43f098e042c25d849502623eba4e1c6390236177484091c70a1236f47ec8323057217bc8c191b1237121764ca8aaf10ba36248868774932b062c55d830d0236298c1598ee90d322b2242ec4d303162aec186811b21be1414159855f20223b8a41ac30d2239171e3ad8ac9092e3c8a095cacb25de2a8c55f87eb0c160bd4531812b158a341455d936b10ba4f8435e8775017220d2095ca630c160c349778aa3157e04ac4a382b30b8e2aba4a3c52f050e0bd42f4860b0baa1b9426793e10e0e3edc4a386bd0551171e7d0899682574bbc5518abf0baa1a643af936b0aae4b6c09593bf01ce0d042e3490d85e6243241ac2872412362441a8f83080205a411f4985930a2652259c6fb0e1612ca123c0b9048d26fe8408d0c851b110414649a787b627f24cec9ed159525e64bc84951a2524c68978238925b1ac4890483f907e2bb231ec8cb2535054e0a9863c9227094c81f4183823a060a3d7cacd14ae29040df8a7489c31ebc5618b45036e2ee2108c4e1042123a661c89aa908b0e7476b483f925a3062402c02319691d161ad874489c72f543c544bb82b636b406084e2839b12ec792416f96b2074453140a7976a05bc5d69105107e042c0538bbb247a2ed40b78bad220a20fc08580a7177614340e68b9f0ea61ca49ef8804907f07345cf8493069217ec3a986fb22823b2486e8b94814f0e042f8816f175a029c5d384492465029e5da91050ba64d1c06d85f7172a28dc3aa80a682df05bc5da81cd173e4d14280880581b62e520b7c1cd173e123c5da882716f220142ab922902de2d642cc8937178120160e68b9f091e2ed428085fb172a1d4c37d850f107e0d047648449100920fe0e68b9f091e2ed42fd87530e161bec2f98501172a132c0ec89b9096602048b68ba6904f01545da4819887e2062402c99d17811f3e31d8056839b2ed43e788051f420732402c827100a24cc24f8f5f0215209e3e78b951776286c5da4805900a2e9c2218bb516b201544d28b791e461d4c3a886c71e4e2f046c482f509a64344474882716d920163e78b950c1a13245e085e1146e4a923e3c7c714c51f3e06d8bb48e1f00f406a814f01f912ce21f84b28deb0bac04089df116912a673184a88dbb01ec11b46b3a76e38da2ddc5d90d6515ee17a91aa8423248c49881b71225076610885bb03b22afc5da8b41036e0f7460b41d9842216ec3dc81d915b60f7457541d98b7608440ec87b9038a09ec36e8b790f8e15ea36ec5bb04224f320ecc1d914c508462dd921d038a155c10886a9032a441c15a90070dea163c92a80db0aca06fc35c8aa31b0e186426786dd155d1bd613d89511e3a2afa2ddc27b13d207141ce857b856a3b2a0a1c143053d148e92a82870d5e1aec2dd883525fa08bc3b992ff1f06093c13681710802) (ReplayFast.packedGroup 6 0x1d3e809823a8e1f21cc454870f0e9d22a6439860911521c3e000859521be42041ac83510a2241940798463030e0a3410089c90f1e161c2078f57272e1c3c7d148a9934a28e23a7d0df0a2218248328a310e9e0102439c6090f9f00042ee87ce90d33df45f6928d012d18268408511088201242f790df261a0e9415986088e5f26541e7872e8a2314448404863805e1e3a3e0c61920061ae4509925311ad1e3e2ca85170f1d144686f80f106a21104a039065030e26ec2888f2e830f1654013806701421ef43e081868a2316541a88fa120ca00042ee82011392161c0c383c70a2217c44c847a78b2a07240d2878f8402061a3b8c03116564af2399d12d19511cbe3978f648dff15c43af4675857a042a1adc4df175d0d4e2ca82790b0e019c018835b27a60d4c84e427980d209e2322c5950c760ca40ca86450ae63c120c3c583030e161a1c9c3930215171e018913d01f9125647f89a88327064c08544298f722d0220cd1fb02150de627e8e1086cf011c1d642fd8a1a15743b842b18be23d3a116d2270e4908ae1ed90c7243e11c2111cc3905b107ee12d8e4f046505be51f92548233171c21440df91f64792063d3df0b6a07ba024c143083226e40248419018e18dc2f68605226a0ac42ed81191d4a037c22090df218a3d9a06fc0df0c6e17b4302856b021644d415880ff12f2374208cc0df0c6e17b430291350562046407f816f0f1e07143bf8dc282df15ac085835d1dc2373208cd0f72269037e89a82b101ce437c48340c78092106489a82b10bda18dc302856b0bb6031c22090df10aa431c29e8f66818f031c08583491429031e89a82b10216242c0dd8a15092a0d9a047d36f16560a62042c1bb0aba4782024c733226a0ac431b85ef0e7e251c89a82b1010a4e2c024841901fe19d42f785db01be023c0e288e3062e40746e581190056031c9c68dc51b8e066c0fd8dc0811f021433a84190092278c89a82b101fe176c2f780df011e37140b789b683d705bc5dd408fa26a0ac407f86370002023c2ed85ef01be1cfc2ab822b03763fcc35a868d04ce07ac1118a34811f0c940478fe2845703fc6e28a2d03a2272a042d13508320ac407f867505fa02143d3812312023712042d135056203fc31b85db045a0004042822b24410bf609181c506f1088e0e889cc8353163460b408591c607840ee81df0f4e411c00c8084811f00ac71481dd11c5012689a8419056203fc33a87330092261420c87330c6e1cfc33a9135056203fc02482e10bde176c18b82ff05fa451c338808f074e0df461c822d0189023e7148fe3269212242e7844907b63e04454911304460eb42038f531b69012689a81a9038a012418b88e2809344d431b81c503520b8439f85ef0562176c70b808f00920b649c59135038a0ac409183798422370a024c5cf0b9a0a5c14a9349074a0de44718c8d224a0122047d135038a06a417082b105b626ac9c580e10b9a21a404788e3220616220d4c1e1035248144d54675883244d415880e721be1bfa319c4491e49171e9e980ff070e4dd42208e4c8853215407f42a1899e06ec2c6834d054110662e388eb0832218a138c2710b11106631b904f226a0ac420c8657265e139465684e711aa36fc21a80c3018219d49d08e1d1da209c490b84b905a6465a20cc8d50c6e413c0859135056236fc219835d083210a44ae935f12c910a682784331b7e042c24d84291a26336497688728853042c24d835d26be33cc0dd863306cd10664ba8d371a1a10a420c81bb06cd218e2e386370bde18142b888d511d618dc2f786050aae44d41589181183a25fc6a38d19263606ec075886323e123ae5dd9135056224cc31b904f02162ed44758dbf06ba2e7c31984951c9123ae89a8bb502160ac449986370bb6249c24a849b11d62e7a493cdb3038a1ee470148eb975a270c86f4873a09e0f341a38dbf08660d7478a45c78b8e14bc399c6370bde15c430245c78b8e44d415893ed22ca155c8c0887315d62ca45a0893b124d107614385eb0d761ccc20e82ad0a7210f40838f2a90e744d42ab82b1036e14bc4c48bfd127e23ac4394989836e07448f392ba9277074414381bb01d6362a2e3c5c70a5e24ec0b78e128b8f18dc2f78605226a0ac44998989175a22e432b85c7176a071427387b91fb237524c4c5ef131224ca2e3c2e9226a0ac42e34989893612445cf810b128f42042208471074a215249dd2051c9e24ea1a7c59901490cfe1a7833e922b38a488d455b8ab6042a228c45112fd238e7308dc89157028c45b88aa911b37cc0a14873982e396460e485588824c323f5c28725fe0bd48d681e313011f9e30c8fd30f5b1ae4537476b8a8e377a34fc13d132602a42c989b31f86160a33fc2871e6621da2d4c50d0b5119b617580568cd7143489081bb0aba45122bac1bb05464fa443986b68a47131426a92e08963163426690e088d71ca40dd867e8833126c24a8d0c86f729f40a142f18926468a14dcac9025704ac4464143932e04ae53b8a631596182c0a192ef0256039c14d936b25b5084e0a1829b26d604ac0738a630512183c9778f64828704ac0738a6305362aec1bd8a77042624540a186b90eba1a7c564818b15260ba414d8abb122a062c42a8a9284270a6c55d8a630256039c1bd80f7155e11ac564818914ee2a1430781430d5e1ac47ef86d30962))) (q (q (ReplayFast.packedGroup 6 0x1a82112c8a50c6a176c8a78809044a21d2094c2e5275e134c02e805f02521ff43fd880f0ff217a49bf412980ba017c0948865107621f497387d6844b017402f8129a25206dc09441c38b2a080c11341a9a1b63de20c7c04911dd00262f9805501b604640a4810d1672063c0868119001206a439087a88353134c4d281a921321fb458941a9899a158c112418f821a036c58e811902eb036c02a85f3029105b61018595110a24bc7e1858482ab111c221844510c60bec01841198012036c0c481191a1a406c0b68ca3218605520b6c0db02323434004901b031216343d481558ac60bc208cc00902da055400487a902da123c08c818901b6269402a810d0ac6063c1a485fb0b6a10fc8d187530eba162c39486c70db214a40d98bf119ca2c744cf82eb249630fa0b6c00901b605b464f8be909323c8c3a98be9171624b454d416d82ea158c0b6417580121ea20b6c1890449046600480550232320406d805518f2055699d85008233002402a85f312ee062406d8c73138e3434633858d0ac6468a004c0090b1a04640c48155022a424a0aacc251a3e06242c6834d23d2192208cc16d001216344d2810d1f4200148408f7102320d040aa818b124905b6004858d00aa2694086816d000a42047b8834102aa2c0a0b6c0551936015464081890012163402a8ead1915002602a80db134a04340048c7b18e62bfc5eb80d718de123c86587511e4e05b4615924326064ea42698c71204231dc2ac8811151905b62ca82eb133e31c426a88190b9a23b2004c0db134a04340ba80091f4200140c5891a801305d41c480db021a06240d4800917e633e491e87530d622e5c8908aa4801301544d280db163a002466b8be90ab248f417a87530caa1b1c26984d519a2267c85d87671875002606d89a500aa123c86587530ea21c2c793800917de210c423855903862fac8ab880b08760bdc2ce816d0de5070e865875d0db2267c9218bc7060a447c805859909a6099c4e481c280134b3c24789370b32272486587511e4e362426c84d30eb61c8c44f82f527521d7436c86bb0eb21ce406d89a5031a4cdc0c58267048a070c671889b11321a8c0e8891900120a9a0e1c2eb07aa00fc23641a981b6043458e850f02ea036c2ca81a907a24bcc8e78cd905ea432c40c911f19ca134c81041a98312036c0d491cf1f2506a63e88b9682eb036c677411981b6043458c8b37252205541a0834d137d04562b2812a80fb164c1f683f500fa09e2086c055011f083403cc5f303b1018e03380690142028c807402380c601a40a4802321ba05d486f9081000211042ee80790be2143c8dd81a9011d01e6840814900c60f7c06b800521ba437c7e6856d0a0a139c94a88950eae0432031c1490b2e437c00280d70386018c03c822909ca139c05889d7022a17144dd81188453052484083e90a09070e0a48597000217741f88f530292165c1f8800521ba05d486f908101ae0004220855f1c2a165c11484630386161c100880484534b442e6927a82930ad486f800501ae4204468929b01f64a7419a87cf045233541a880b70002042c6708a0b01ce0af448e814921f60a147b2899484532694968830315c238aa0d6c863039103ee197929a800b1104238822b1f42001415c81ac800b0a342ee80d71f4203ec115800108821d84237859501e6118c11487d30be20c04465800508f906b60d680d704560a34086933d0ada38d20d6c0d71f4208ac220846f051a03cc11487ab00aa08b406b85dd0be246ec180863d053206b49f24301800211042ee85f1237606a414c422985760c041a98229126a127c719435386060aec715430186060aec180435186060c066358e2a851b110423780f30456000407d87611f42035c1809095051a1f4c3b8428d888211bc7d080f300520cbc9a485c90be247e4111856d0912101c1464301800200743b8832f2692172440d8dd921f508ae8408fa121be11042f7930d065e03cc00080fb0ec2035c2ee80fd2066171c3b88def225a22d431e40fb9f4211042ee80652716437c07d80f3029e08ac2f79081090e0cbc07e80311bde187439942c3818610cc2cb879c851b1d5c085422b9f420a3415c822a851b437c079806501f602a42ca8fa12716177484093ef051a080c100829900620d4c180931323210a367d0938b21be4fbc3d580f300ca03ec05480010b2a053c06b84411f46161c8ca825315ce120c7e1802109ce0d6a115d0df01e6019407d80a90bba000402b8595029e3e849c584410c7608ac7d185871952465413b8785271e17c47b1885c8457177400080570c76437c079806501f602a406b8fe504020c841a9821d0866005432241a99ec6145c28e41879cea08ca07ec0011e7e36fc06bc5111ebe42041ac851120ca182438781a900aa061c86f80e701fa035c06a87ab21b233544e7872e830f08ac220847101e642041ac835120ca218c0c38bc484571c3c30485110f7a0a3473e90a31392315c11541a98e1e1824840835906a2144483284410b2a06a423880f3030e118c14682011392161c2078f570457415c34341a98e1e1eac304851120ca110422890ed11be41bc11580d721b20b0c0d48d4a88a34204304835906a2419451887a7008106a69478451243a3e9402081b303511146228897b241621ca0d4c7c1218628dc24e886923aa06a2439cfa52005) (ReplayFast.packedGroup 6 0x80202dc061003e053402d80db11610536358801f134a053202dc0e10402080c358813b061a007c2f9805b00be0204114892105763a1a09ac201003e17943d880051095038636386b102760174070822a80c30804376813b061a018409a815d133e1eec0c787c282bb04d437686c7027e063c1094135844a0802030c06100ba1c2c85584530d6204d4929884c826f114c100813b061a071c0ae8717026d071e030805d0e1642ac10086ed0d8e04ec186801f0082071c0c7821e840308044048831037e2372100c69b00b6017c100821b0b1e2372100c6b1040108ae40b9253107508a600f80090299089e5958a0f006105162c983bf028a1602112c7db0d8e007c06d813e843f226c4cf821390ce3de440e415d82760c341e287db04260574040853305d6250c481907e8427029c00f42018fea494c3fc41c782760c3400f80411182267c09f41a99042494c425408b82760c342ca820314da267c045413b803e04ec443418f80c2016c2c690e882bb1b1c7bc87b6829b214c9298828827f20a47bc8870826f1c2c363805d00c204d409f8f79026d04fe38586c710d63de409a413b80aa237209bd0ab10d904d602e8061104242ac41140ff81fe17747b340fd8d8a402a070cf79025102de31a80fc811745cc96940358baa2f2a00fc7c911de063c0458887003e00d44698803109e2eb417a828712c21f7a01ac01f110e00d40708801109a208c05b828712c21f72070c85911ea0bd402e806104923fec9d440b7909a0bd44634035806a007c1de888700b203840c488cd016e2022070c141244a0b9422185250ec239f436540b7816e23d441888a50c1617642c88746816f018402d86ef11ea216441888a505ea17a42ec859107b218ba01ac01f101221d401a88f5110e017402f82c70d8e1b4c7788212806b00d405b82f505f2219205bc83d05e620ea01ac01f101e21f402e805f106e29ac3f9401f85d602dc030805b006a007c02f8e8b273a071c74b4035806a007c09a8137015e02b4207830701c20efc0a64137826e007c181805b016e017c00f81c71d1104de2f7801f026a15f42ed81372192038488a87872845038601a801f026a02dc02e806100b639dc73d8e710c5208ac0704137806a007c2be80b705d6017402d813f273a04dc73b8e7b02ba39c431480e7027504de1758783139202dc02c813702be00c40218280827f04d49be8f5523de00d609a80b70bde04fc056817902fa27bc28c8034827f04d400f80b7081a17bc2ed89ef1f664454071802b0ba213b402d8061015e1054208850f027e239a00fc1a9003e04e428c401f835214640d4801f05a642248b4401f86aa06a400f820722d20964536401f827a02dc0d485db229e007c8ee90cd008a3bea00fc059027a255c00f83df0586271200fc59300b2007c1f841a9816e016c03081a900be080c74541a9840604d405b88e1027206a484489c483534f8c536857912a504fe74d81db1d0504d605b82eb026a05040ad4135845604d209dc87d035220da09ac135016e0bac10f813b027e165c175805900c2016c02f83c522da225c1f88e8b04be333c10089570476154c12e421f80ba016c02f8e6f273a39c40e3c1c7110d04d605b82eb00ba016c02f8887026a39bc9ce81c71ce104d644380b700c2016c02f813b026a3a2c8648e97038f23d41798874826b1e1485090a3089202dc2ca813f0456016409a81c7040215fc14c934e838f0bac11c911b02bd04d625e83c90b2a0bac2ed815f01ea11b43a7820113923d5c11c85ed1bdd038643e88c7117642ac38986cd1ef220da05bc0b700ba0184466888711ea230c12484d50e221dec09a40b7816e23d4443805d00be267c43a90e50d9a1df485d84d32606216205bc0e1016e0504443887511ea017402f90e50d9a1df485084d3026b362442c40b7816e233402e806100be221c47a8875118604d487240b781c202dc30e807b027a055623192d081c3038405b87850c3a01ec040815526c611b41e3846303464d3a0aac785010205543c2814d829a3d542ed85ef0f4a122c19e80ad0f0d0556040886300f6016409e8b090061038605b861d029e020402c805d00be048c070888111a6430c4648c550c16175487286cd0c3206240a8c15508e1048e03a807b0102267c09c813d040619c4271886308c6217a070c059016e1e1440f861d00f6020409180e1103e18741bb83310759048e05b881f1d72048c016851507920cdc7d981510afa071c2b88392838f47ac301867482a3405c820412380b202dc3c2881f0c3a01ec04080e181c24104091846d120a0f2a091c07501021e3c4e4813b078e1fa47ab40e180f60bac2ed8201043e07f42bf803124363cc407085d10bfa17b42ff81e11d7e242445940b78bb619b2045c8b9031e0db40918225011610c48b880b7029e054402d805f0aee36c20a8c06100b636ea05bc0590c6a141c218917102f229cc312806100be057c8798017003612e405b93c7040e386a091c225011648341b681c702a2048c17293010299071e1728d05038e32ac879801b044e4c049fa422780ba01846f54123824e048c3cf41c791ce017402d805f1cde27bc0e3857d1cda39ec29a85311ce60e9c73c42258c6a4554045c08b106104a63b28812811721e42ab8129241a022c31a805b00be08941e684cf1b7e22c43ff8891068e)) (q (ReplayFast.packedGroup 6 0x1b46af81e902a60e8c08c80250c3601c40608cab086e02c410684ef0a0e06440bf8d6680e3054c1d18d6b00da357c0048d63071200dc2ed8d572086194c36f8173125101066af80091ac6355c10b86210c4608ec2ed80411341017e0a983a31ad60cb41fe806d1abe00246b183cd07d2355c02f807082a7054c01b4167a78a00da039c0370aae16fc2de85db00e504662de85c1080e120201bc0370bb635cc2b7896b0b82478c330904d1ac902d62a48e81005e0e1a01bc06d1abe00dc1c481e7023214bc0048d631ae6359c6b583a900a235a4195816703c602d46b04167806e35cc1d48d690232079c6b580091ac60e2429781671ac21a240eb41679ad60ea46b4832b00a2359c1c4852f016b150c6ba83ff06e21b7c0048d6302ce07ba01bc1e700da176c6af8265021600242ee8d631ace35ac1218051071a35a41ae83df07d20f346b68d5707fa00dc05a821702ce1db20f3cd730bb6435a08cd3831ae501b608c806c80df00240f38d6280db01bc2ed86a900de01b41c08557075d05ce29786a880df01b403783a71ae5053e0cf825b13a60712037c06d071235942ed8d6b1ad235cc195856f1ae214bc0378d5b23b61774092891480df38a40e280090c461774310806f06e635643708915214a36ac7b6811b0e9e08d40a78d5c82a7176c0ca4119808e002431185dd0c4207142a981c906ca0fa43a740738aa21aa2004c1f502e6071403980090bb617740a98119073a215c02a89390422409c2b4848f1ae1046608c8d8482a700242ed8557032a054c75492dc8423176c0858573032a124c6d241f582e6071403985db0bba0ae46c2839d0422015449c84971b2d05ce0368073001217040b980ad101a49620b9c06d00e61f2c00485db0b82315c38c82b91ac9054e2df85db0aae458c0ca41198bb617046c785730cc204946be40b387ba2ee2039c0b300e6188431185db001216fc2e08257207e3fb49dd806d1af24962059c5db056a365403986210c46450c80b85bf0b86186c2ee8253276631ac5708119171201b2039d0170bb60ad40e28d85128a1ebc84484e105ea3652036c5db0ae606546b940098bb615bc2ed86a902a6366c18b8d9d02ce176c0048d4f0b7e18840fa820d04ee01b40568f5723424c646d481e1224a245c6c98d7b1b1e013c29a80370166368419b80730b36354a039c251015a1db40a883cd0e3a0f2c25184eb02e6369a036c153001207d413b820d1b360c5c6ce816700e616fc3108c5707ee46840f09125122e364c6bd8d8f009e093401b80b3029a3ed403641f58bb613da0a9c5db0d52474a004c1f500e64f1410e80091aaa16fc31082530bba186c2ed92cd0ea61bec4ca8d19131e40ac67b810b02a61f14697421d9a8e07d62ed86a903ea16fc3108253234207846c98c1703a22afa0fac5bf0c42094c2de85c10ab207d46d485a5220640ba0fac5bf0c42094c8d081f50bba176c91e87530ab2265473f821d165107d631085bf0b3216042ac85e30c46186c2ee82fb079a23cc1a6806f1b3e07d41988f7285f715649c485590c4216fc12991a105f6087610e8d8f0bb626540dd814285f71bec2ac86210b7e186c2ed89951cfe2d2c58e8ffd02a62ccc40c87c51672455408540738b7e1884039401f89aa007a178c7070c321dd40d441118baa163c94240cd8baa186435c87070eea1af42f3850d0222482443b92f5107203342ce859b023a00ea02dc61700b606ec8e042d39fba4032163d36117590b0e21f84d509fe0dd215ec2eb10290aee13d8eca80cf019c034907485430a54507428d823206243b4410d9652043468940118926004213cd32d1651097e0d983d484bb20b4308866a80d7389c718400f9d8601ac0078e8e84b307440a14249838a211211fd3291a6d08b612c8a068457437c76242298be61e62112cb5b03a229920d4d2091b12100417a82870db21ae4325831124a63e0c05c81690351087e1728a20843706fc048421589ea3c4a008c4991a19002e00580108427002c4aa420180160c9a0fdc00b0cb507be005865e8127002c04941c780163f020d4c00b047d00ee005803a833b002c210418f8016198a0aec00b0c7d05460058664829b002c32e413f80161a8a09dc9f918a904de91888bf0812387c4eb4135869a06ec2c682a10b6e16e429591fd03dd04ae6ef81fa8253279c64d40e1a2c60e0437c88b68123163c6db408d81d6259a035cec300d60854765408b8722042a030c38d0215017e32786db076d0176203917480b7157491f405981ce1bd200fc4b310821c7c85f400b803e04ac47a801f027601643a988590bca17dc2b281f711ce143c00587750da648249de8599216e201a005c8751062017c09d88591e3e1b247c5801f1dbe01643a985e50bee1af49da81e7011a002c048805b247a49547bb405b80be007c09d885900b21d4c2f285f71dbe1af49da81e70fc5016602d81b3040201649f18671026e007c02e804100f604d409d830d133e218c13382e30406022c2cc825924ca17349688ae7109615ec45d405d82760c3438b40598d8e04ec02e80590252205a02cc05b036604dc10086c70d62007c02c8f7910d620ec43b80e7027e036c0a889a480b7038402d82010d62007c09d830d05c601844098847053a214c142819d1282284a030c6b100c206a400f9253029a2694414414d800a) (ReplayFast.packedGroup 6 0x3c9c3a986fb192a182c2e9809316021e6c63a83bd00b6131c94c87068017166408683750686002a086c05b03f228643cd8c74819f046c067882516ae2ee45cd82f50926496c88f8c350ea61d74269816908021b1c36c9337017209140fd84d500b642f485d82af16d1033e067807881d710040fd40cf841a165417580cf15c206640db87530ea21d7435886c71e4e1aec36c8f97062206cc133823303e641745e6886f18ba17940d48d27223e3e540e98200819f066410681b70ea61d443ae8f270d761b640498bf9115e345c2f2828725ea06a499b92091b120bd47c181711f2a074c2cd8097817204fa049c6fb133e222c02d82030b2a10fc26392d7096633d45f6814b19ba21fa046c01102163b1405381b70ea21aec3a986b103ae033c2f08093041a02340db875d0db21d4435d8f270ea61ac449e87971f9e25346c492531a4e4cdc12081e30401024e06785e10c1606dc3a986b103ae1d7436c87511e4e024c49e87971f9e258c491894d1b12494c1888c3502d2086413682690802109c0fd40938bc206dc3a886bb0ea61ac4046c08d19023b1c5fc408d836e1d4c35882c5011a483c5e684cf14220ef45f640118216209c008815d012e015404980cf983625f47748d168127002402a8ec5036e1d4c35886fb03ae0ba430585e10126258c491879b12b6470c95281890c723f5a049c5e100aa3b14067805b0bf2024a067c055036e1d4c35881d70ea21aec79386c70946043427780eb17f20a1c77580cf01ce457462240eb81d606120ebc90710ee272a086c055036e1d4c0c4808d0219025e0ae882700aa17cc08581d7093e08ac49e80e70832025a0ebc8271ca2140a0dbd0cb17b5057602a815d145d06662498d12830b17cc775861282bb3e84008815d104e17cc08581950be6184c004805502e63ff43a986c705d20f7404b893901ce124c0ac815f02621d2c0c28d0b07d64cba0c2c9391ffa1d4c38586fb0c160a342b492b1095e0ef402d4173983613841ee415d90ae00460088055145d004606880550be605747d080d100220d742f9810b086615cc1c74011821603442f98173156200440ca85731cc905ce06880550be6057691381950ae608a2068c00926b5024e02a8d1280b7016c024817280b732245d3819900b634ac6998c070126287406880cd02ba3e840c2827882bb34ac6998c0700b60344066815d0125066602d81731a5634cc60380930c6a0344066815d82ba0622068c58f1665016e0b98d2b1a66301c0498a1d0332016c0db80d105ea0a1c08d84ef275e044c2699253224246b43f0898101724ff434081d680b706640b98d2b1a66301c17a85e9050e024c2ec8a1d0a1a016c0db81e7275e044c7d084d310ee1cdc22c8d0283cf062485c8f45151d06de31a80d08333301c6958d33019a34ac2c68a1d05d6301c049830d19ca23144ee8c4f0406146413e869e819b182c2ec80cc82bb3e8450e40d19f420622049c96f0316301c0498d3302e6349431a81130edd024e04980d11a05024e6998093180503460688199036e29c40b9863512de0574699419982e618d44b780eb1a660a8c0898c06830b044c92a40d1830a03420c6c49b0215061641a817282bb044c90740d1833234cc50e8c07000a024a064c9610285024e0c4828705ea024c0c5895f02ba1af4369877525ea3e0c1888d890482135c27a803b01a2032484d415d85ea182c2ec8a1d0d621b1c383925310ee162c0d980e902ba0c441338219123e0bac119924b040625220aec18d030a0a1c36a86d10dae1afc793872325ea3e0c9048d891ca6227c127815c81270bd445e8d0d12d2483c07586af0d62129c79386d324123624188824f02d2100405c80928333247c0c58b2e8323014429c418f87720f5a0b9cd31028634ac06d93c917422e9a0b3c58d0c163f4c3d68034819f17a417c93030e9618b406782aa82a7163c8b0414f8692042a066c0cd05e1047e2ea858d006a3d247358f690c9616dc50f41198a2e00ac10482950542321c91a4109a772143c4564071817201be2cf86cf0e3605440c7804f054d01b64d28a2e80732b842f9899518b60f3c0478b410b2a305c64980390a5e3e7202fc0b9008f05a409f40398bc2351c287804700be417412588f10d921b3435f877d1a4e24ac3168fab0482047c064803880bf07cc2c1859923ea14fc91540478bc246ac5a88edf235a10040cc86968083096c9dc4039880200ea01bc397021500262ed829b007201c42978041006e002431185db0c4201b40e282371ade35840378d730ae6011c02f83811ad5017e1a09110808f0e242a985dd1ad24f04917927f1ad635c46b683cd12521b7c1fc40398012358c01b81090442017c0d081c9008e071410680710082176c6b78d611aae35a4037803907a635cc32c838b0ae61bdc6b58389083e15046ba41098bb6010414d806d80da1e446af40718bb601c2020c5db008201c62b786a91ae501062ed804100e207146af8073932a050c3dc8108808301042a38d7280e3010401b80090c46176c3108d730ae60eb4822910a80db00246b140418012358c00486230c42050c0f4814f1abd00de0a98041006e155c1d7838102cd017e2ed829a808301b401b8153074601cc03886230bba017c6b68331245e0f7c7b9815f008101c62ab85bf0b7a098c2a593c480bf017c01b80091ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x12ea185c5d50f410abe2f58f94805300a415740b5882602d2032c5f127ad0176032805c860f11147cc422b916e08aa182c4f91319084e1fd821281130b8c4a0408381060222180c515067d0bee70b830a859b183ca0540a589a60292164c61726ad0b161a3810a85872eb462a856910550a263c0810a822b0a2414381148583151c53e42b58836042a157c02f0e89002e0058d4a844b002c112427580161fc2124c00b0491098e005898284bf002c41f42478016252a11fc00b1a9d08e600593308467002c194420b801633520fbc00b1bc907d60058c6a83e3002c25041ef801632620f1c00b19f506de0058a38835b002c5ff41a980162d320c3c00b1a8105d60058c1082e7002c6a9416380163512095c00b1a4104660058c5e822b002c5e840eb80162f0a06ec00b1a39036e0058c22811b002c5a4407987060eec9b6406da6c6016a00ac0b9048a03aa008c4f525fd002e06d8079002a01b400580110be61aa46a68c5b011a265206dc011002a01b403c82eb001617cc3548d4d18b6265464992cd05e6082c3a940798016004403c8bb91d1a05ca03cc00b0022351c06d8079002a050c00881f710221d4c7598b6881b70054005814300222d5c5e687af182a15849b440a783a2309200ac06d001617cc053856f0166036c13d81c500da050c00a8201063e3dd206dc00b00da02cc2f9856f014e050c0e28df28167096c0ee92050041029e101859500da002c0a185f30d52018c13192cd0eb21a340538a01016645a436e81ac816706cc13381f0814f17cc00586a900224b343a88f270eba15bc2ca806d05ca04ac0a182b50352332460b40a589aa015203cc011168100e61358bde8017002c01c80a68017004400580390be601e4215932f03b101e6008800b20ca08fc03c8593007217c4008800b0702236c2cc81b70ea23c9c6a68011063a30d42698cb920d2455c02d407f8b260b0413a821e80f300e42f981d9014a01fc03c40a58a1e019c04d80ab040e0f9203fc0110016164c0fa82e10a1e1f941e291df190e408433b85f103c501e603682010022002c2c981f505c241942878067085e01e44b885b117ee087c1648425063601dc06240798022002c832805b0b2606dc3a9875b0df61c2c3918d4d1a6e0b0c689403980721e2c2d182030a1e4b444ea82e31e861654008800b0be20e0403c80db1cc60a5c14a818700fe449c05283670391029600a804a80ff0e042f890310cc213a49a4811725a901e6287803925a20b8c7a1801100160f0c03c807f02962cac4a040798072080c7a185f300f206ac04091690c760c6c185407980721f6c02d850f0022002c3c5859905c6046403c91630aae28cc84b84d51a6d00e6008800b070217c401c80a5029641942878d4d1a6e02cc6898f2d091e096c1a78c348167316c17c8c16814b00e405280150022002c28785f30be211241c080cf011e01e434293bb0aae166405984d3212e3532059c50f0be21124047838101ba122a052c039002a004400582e70b2a143c2f9805b10c601e42f8838122c64eec2ab85990b420294796909705de134c26a88510c7212a49d38586814b004400580390a1e218c03c91630aae00540d980b280f3143c12d8fc50b46029201cc01115c204542cc807900720c1208ac5f10a1e029412d801100160e042aa40db811e2754968937d05c64b4410181ee814f17cc42b81d8811b3ff43a986c70d624da402c896c80f300446a64055a0d2016a025c5950466244c11c4011802205d403c4011822a004403c805501b608349a38bf119fa228463c85f705ea1d4c3a8875d060a195436386bb0db210040258c3f0eca4ed478f900b02c6091a025c08d014d00464d280790b2a018c2e9858d0096098c02d860d09920abc08a90010021012e15782c500aa2f6408a80551902174c00887530ea21d743aa86c71e4e1b643d0831100b6099c68f89a500f216542f0890d23b2012c269825e858b311c157c58d069a133c08a85a685370ba410c428d897a016a03cc05500f109e62c6839a84ef12241d38504835330545d98c9103523522059c0b3183509b636986d10e163c9c911874084d3182c26284d507c61d8c2d587090e81055609e820302aa4b442c286dd0a1e229a132c5d90ec5098e0a08203133e37d484a867b187103f607e93948297165c0a5425793b2016a082cb4115b6041457c42539bd212ac722425192b20eb4085424d837615740e881ec80b33fc47f981b300b1002600485f4830f00240c3424b8012269a121c0090cd909060048544847700241f0423780120c8a02bc00900ad08ae004885c845300243c4422180120d7a10ec009198108660048fd6842f002418942118012342a100c009229d07ee004940c83f3002418a41f5801245da0f7c00920ed079e0048f0c83c7002416641d780124ada0d5c0091b65066600487d8832f00243e6418580124dba0b8c009119d0576004918c82970024233413f801206aa086c009231d03b6004912c81d3002419c40cf80123d8a049c0090c4d023e00485d080233ff43d185f680170044036800b000a2d02008c011011d02361ee89d10c8d002e008810b011a01b408d80cf1902220c5ee8b77192a124c14381b71dd61d4c3a880e901da1ac436386fb0d76024c5708c311a4e447c61a8be1049e065c26981710015024e24981b70ea2) (ReplayFast.packedGroup 6 0xa426984e50626121c284827b0ae22cec3c683e7211a48340f882ed0e0a1ba40b886670cfa01e44a284e1159a1f543f587f680f3379c11a92731cd101960e280f1088242e403980e70bde01ec3bf806500fa01e46f9810d027e3c2c050880480f3110485c877f038a01ec032807904d637da03cc073088217bc073807b009242e43bf806500fa049424381c50ae2151c84680791c0213f4645407d838a01243af8ecb0aae09ac4a890811bfe2de203dc04904f501960e280f100e617bc22080651c0201e4086813f01422014514407980e617bc2208df314fa04943018485090e104407490810822110485c8073009203ec1ef83e70196024c34a82cb05d901960e28065211a13f459c406581f2110485c80730bde065c086813f0142378c032838520f23b4c0458e3280e717bc039844100f23ec439f812508ea121a03cc0d70bde0714024827b088201e4a00819706f501e606b85ef00e60714024827b0882180c0928661032e2232039c5ef0092215484083a520b501a609d8889058d019e2b98eda8063036c0a185bb132900b6015802f0a2e00c200bc0d105ca01f400b814102560a847688dad1a45005e03d801700e6143c03e8fa105ca019c12d802d00d201e430e8fc7003200bc1b2883325b21624145834306fd01e612d85f10a1e04242c385a30b42398c086402d802e096c306850f00c6002c2c785d50b2641d401680dd076a04c403c406780f6005c039850f00fa3e840c481c500c60e7c04a85930b62019c01680e5043a0b544c940958a1e002c03491630aae183410d899480d308cc0ca806880e7005c03d80b3047e01f47d0818900e6071400580630d5215bc6c88ec10b520892043c2b9049101f603d82b9038a01cc6fc401780f601f430e859301a20214341850f0fa60b9432b8dbd002e03d40928e0900ca056c07284b9043e0824138407d8422034203cc4c71e7900c60188209232a161c207828a80db1fbc230834e80d315cc2198073038a3b6a031c07b011900b603d813905ca0a84034860d00c601b404e807d02b236b48b788a3047e076c04382d9042e036401680f7028e03940c480a9060201e425b8341001607dc941402d9146404401685c502960adc244402d81b2228c11f80ad012a023c01680f3184e1acc1be8204812b02a4018822906660512043c8a30b9e17242e6814b056e120203ec09d00f60b941df916e80db01ec172806900c6056c6d6806d103e01f403b828b066e0cc4128407d85ca0a84898808704460a5c03e406d85ca01ec0318dad02b601a4036832701320bfc0be808707e6087c032931880db0b9403181591b5a0a8403680d90272403c16782e51b5a05641508063012a034c10e87032631025611480a90be24c62036c2e500c6056c0ac8dad00da02fc04c82a105b20c842e682970d5608ac98c406d80f6018c09c80b1010e088c61c85cd052e2cac98c830703020402034c06d00d2025404f80a10146007414a8211194101b6172809300da04e6172820705ba0b6c2e6899a80db04ac17282a102b236b4629803100da034c0a3817f04c60c648d7412b85c20c5418e40d183b201ee0e180d100f604e409e812b0506165400e90891ec20b22095c1c301a2008c9d981c300f6050409880d103f21c343bb859502aa29b41da8599215604ac6409209035907e67c581c3132a0a1403d80d12482165400e812327c501ee172807b04060b6a03dc1c303f214640e180d105ca056c03a917300f610d4282407b83860b946d682fb00f6034400e90fb0d96172490a42fb85f602ac056817b0a320c5c145892e862f0b940e18dad01a20074017802d04561694515407b8896070c068801d05ca056c03d8f310ee10bee172815b0386034400e807b05f601b402d82e10ee10bee0e181f981a222520e1c1f902820b94101892f04860b6c0348317038618ea0fcc1730c16002c2ea82e503f20bec10190d905b6173417790b7030e082c2cc852285f714640fcc1f9030d09a64de823e83f3265426281730262182c0fc820b04d229b42cc82fa84d307e410581730262002c2ea82ef04d1007e2628329003d0bee831826485931b7451541f984061654040820122d218ec0fc82fa852b050418f4157a0ca165c89f815705d60a543c981c8852b07ec31b859701020bac14a81ff0e9e00849319088845b07bc4cc8994829702b404e80a308150216042814b0d5208fc005801b03ee08b2042c00b0416050c11f801b010a2652116c50d011a4d5c4ca4179822a0a7a02ec50d059216a200dc01b009206da00dc65701ce005e174815902f24e8431c816b265e030402e822d06a20c9489282110de20fac00b801b09720c4c19188e90b9a16221a8d3a1265e030431c816b05d205640bc80d10fa630e41a8842b21e6005c80a4351a7424cbc060863902d610d41f58210848f399c1ca8df08353091c0d4434f8baa1f9a1a5c00b037626521a4cc1d068f050c2ae8c168687100c145428d84820a3219fc38906dd042e1d0810a867b0dac08543398ace042a19ac39902150cb61a5810a865312340854327894613b2191c4a31f65016e25f805a863f130402d431d8986016a18dc3c500b50c5e1e3805a862b0f2402d431389be016a0a0c14100b50b86227805a8483112402d40e981d20902111c2e10445084e31a8dbe817b02f4109430d8c4a)) (q (ReplayFast.packedGroup 6 0x4ae0248bd8824b012445341239172002a001c00300150466024933e822f34140054115809243ea087d1ef001504369d7800a821344ec00541059eb6002a080c605001503fe301800a81f718d400540f98bde002a07bc5ed001503d60248c8081e7012454540f1809231e2077c049131503ae02489f281d3012418140e58092324a06ec049192d036e2b5800a81b301245ef40d7809209ea06ac0490565034e303800a81a3012458240c78092322a059c049193502a60248c3280e7001408140458e7e002a01ec32f000a0d8a00ec60b04ca1aec2ec82f5055e0bc200bc017016238f200bc9b9009200748b9817b0606005c06382e502b213bc054401d802e031c00e803d008a0124005813105de13bc181917316aa050426a807327521dd438585ef090a10f43a04045809205dc141813105de13bc022811b060645cc18482bf028208f413084d500e64c441368eb11d6e3bb477c8b4f14ae043c632819b05a619a2022c9330922034475a403d8092005c06384ef024e125200ec9b9002e01247128302802f012406384ef1c6200f4826804512660c0c00b80b3137203bc07a82e5003a034c14a805b0676089a069c00b009245cc0bf86950bde090424383370d9502ce0248017007a38c40228303057e45cc82680c709de13540398eb709ba3af200bc049007a45cc18180c709de05dc00b80a9828213541938e5e802f002c01e8e3102ee035472e904d01ce031c277860b135e492493685d706520ecc2ab86010c6612143c283ef146e26b400b89b4808b0124022403d809200f4022c11b056638c201ece5d018e38c44998e3d01520ca40698045024a00f46f0404580920ecc1d88045065e02cc00e821e816701241d983b1065e01147ed8b0d0c3e0b4201ec00b018e38c471e80a90652034c277860b0aae1804301856b016626d406c8019008a00f40ee80d7069a26b410c862507e903664da818902063f6c0c282970a16466c3bf8a5b233102ce00580c701520ca42b580b303d60de206bcee7054a2d62069c9871c79034608e8eae818f02dc5d640bf90f2002a05bc36d001502c65ac82f5015f01245bc40a98092320417a8b5481471d7c00540a1800a2ca204fc00511f902560178b2b03fe27aa046c049133a0aea043c049038a13844ce827b1b05021602481c509c2267413d8ece8107095c00540578002015a03ec049136101ee0a7857480c71a64005402389a6135401140498092002a02cd2c30865002611d800906850156123805500b201f46f64059866a094a02ace5f066a392a018c2e51e1e165410193e31402048c16d40299c7238ec0308e3e80370b142668166801700140054017899e1d1c38a872d0dfa031a005c029036e04643078017031200c406e85d700aa186435c86cd001601644ca400b802e002c08c818900aa265411c882a802f00c40058995002e18e400d80dd0052046432b83130e9a45540a740318062005c173820d01ba078c26785d700aa05cc30586190d9a1ae44ca81b700c604643df80da806303740f184cf00aa05cc30580310119005e0db801701ba07d44ca811500f607bc064808c80f707d408c899500aa176406d822d03c6133c44480e7215a0b3203cc1d1245501561058173132a036c2f4814303ee037400591210d6a1abc3468f2700f210fc02a84d3260618ac1268269023101e60a180db0016448435b87010d5e0a1c2f481f701ba185c30886150c82146c23480e7221206da039c17f064d019e002818880cb050c9fc81048097274c0cf90408053005c0db40238282016a002c029009606540148073057200a40118065009601cc131800500ce437c0c38f7f031a46ec3924073888211c4033804b0aa63bd401480650ae6378c0d281a3034223e40c9929b0b2e160c09b82888047019403380290882437c01180850be2079a033c02900ce00140db4067805202344ca81f700161104039834108e6039c9ab850d00ce08fa039c08d132a05bc06d40678be200a40258067082e01cc9978995046607dc00584411cfe4d5c03c87750a1606dc47c801705d213ec8ce829b0b260a640ba8c5502c644bc17c8cdc80f306fc04885af26ad01ce014806502920004011863b13450196032802903ee4bec0058017047226540ea811880cf019403980670052012c0028fa100f64d2c840823707d2032c1748263002e057c7ec91af1baa085c03c891080f700a400281d880e700a44ca802921020d0486f80e7009630a4039800b036e3e8400b82b102f2037c11f40678052019c1a5814280cf012c014806680f3097c00581a9037e09d417c80ea80e700a4105404b80963dc4032c029036d012e01480d70ade1aa401480871f4206da014d0df0bde00a442a80730092110486382b30ebe079c2b8853d0a8e03fc002827b06f500a603280b700ca000407880f9088242e403985ef009201ec711804b24064fec83c8117227618740f38079210200a434a8c491d7224c2014c8b7000217bc220909f049605c40148a22809711042f7804900ca01ec71183851bc603c407c88b70002079c076804a80f703e422090b900e617bc03d8029089a41e437f407d9cae12ac72f407b80e617bc78586fe80cb01940a14079815e04344554065838a03c407c84412172046c03985ef0092114c03284ef0c6a000c34c9081238e084c0418507024a) (ReplayFast.packedGroup 6 0x5dc8e880fb0066044c575403384d6050a016c0d5001100a61218630804f0ad407840218c3e187412d804b04aa3eec0ab4019800a03d2007d3f9085100360b781788013042430e861f0012003412d800f009605cc2898fec801f002412d80a300c6001406b8019005a00cc1948027252e00840078b38804301540108028804f1dac0e580268067002406b825b00663bdc7e58cbc806703440318009167203e4019814315d62b6c3f582f509aa3bfc12081d6805b0014594800501ea00240e780a30aae050c5fe8973173d0066084800901f200f40cb861d04b6028c44985cb0b05003605580090146018c00281df1f8a036c2a38f8f01960942004c00902c202b405580a30aae018c00280330c16050c705804f001a00f42d28e331c6e093c0168e31074e376400c8e2a805b02ec27e83fb1a1a34f469b86e50339006600480ad0156050c006803d0b4a00cc359802d01b90036004816f015a018c0658e331c6200dc00c4009801200f402480a30aae018c00281890066050c53e8e0b0366003430581eb0056039400e8c1680574664870850d177500360048049028629f4705800d0212187430f814b007a018c98f803f005601f201fce29010245a43a781fd12ad00ae71480051b5604ba006c04900ed0026024805300ee00ac71881090c3e18740318055080a10e40608009001a072401f8043025e01f202ac0271c65014e002804911fa0dea024c063000a01240b38e31005623947c7835d00a6035c084861f00aa331c8664055800a4924097405380c6059c71880d7000a01f4015842d06b901260a180491c16074406c8055009200cc2f3805904ce028c01982bf05e6402c8128eff0da2014c32640598286012470581d1007a049406b817914da2f3a02ac1430092382c0e88063181d014e26984d509e6090471883a7021d01260a1803d1a8e00f4133803301ba2eec0dd822f183900ce0a18033009200f40b7817301ae0424000861d00a6382c0538d5080a7144c8954049828601540028bc11a3e35340dd814f1daa027c78140338092041406d80f701a603ec00280331c6501266a8814300a60784084861f0c3a012c0244055800a018c0194053814e382a024c1c509c2023201ec0db020900de082802b0042027c16040339a860ca468f402f863605b2016c2f5183900ae71980371c5900a66558e30804f38bc0308e2c803300dc0458e2d20a238ba004c019001215c2010c08b1c5d0066004802f028a064a004c0210b2604640108625005e009c00c80091656082416b4009805e00641b080f700421874069809d0012094421985070052038c186802b003211e4039817a805300bc00c83610012094406080c3023200a407b813f01da033c237804902e208c47108059061e04da004c0210c4a187401680270056006445b80f7005e1e5401984330a0e066418980090b1100ce0178005005a00641b0811901ee008430e80d30b16155c3378189025601a4163813b0066039c415847f007a00dc0248e3e807b3c5c0328c9d144d00ce042817a804300b40158033004211ec2a380051f1e014c01e80d700ee031402a8fad01aa49b40934055805a00cc017809d00421e54013802b003222dc7318580807b0084002803308ee014c282802d02323e3c23d809b004e006404a8001025601540ba83f5007a01aa042c0e700d101ae8d7812d1c4d0156417809301fe46bc096806a80a7030c0608055005a00cc017802108f6151c061807701fe105c23b8795048200142e7843d004e00ac00c88b7013607140bd81b101ce040c0f9815d021a06bc2198189076a014c04780a509ea0212047d24d0585014e0c4887b095a014c3868713249a051c9588f8b0d9a434c78f8ff306522d5203bc1c506f500860a2825101860304010805580021d3a010c2510182030c019802d01360464014802102e204f409c81b900aa071402cca9d211a01846fd405584b63cec6d140218232173c013802b003222dc04e8099013600bc0e280552402096c0a082df0042187c0e683db0a0e016202ac543073d00ce0178019004e00ac45b80f70232023c59580cf01da00147c7803304a200a406180c1001a368c09c403d81fe024a019c02f01ee03b40168795277100b607b81010c3a187c016813f01da033c04d815701ae2232016c0f70202187401680770b9e03ec013802b003222dc04e809904820c9c01981a7034215442a6803d078215f402a403381ee00142e7802d020a009c0158019116e00cc2a881b108f636ac0bd4033813203dc08080050b9e187c30e802d00ee04547c78033016a4ee202ac69d00a900ce08c8033005101de04c8632805b03dc013802b003222dc03b8241013200ac19180f70202187c30e8027003208240be802c80ef173c080861f02b2056c06080770442094423b820f00aa09020a2c0051f1d04ae07481811e2a3c240958329028906060748e3d009304ac0a7813c8073012401c4157809227d2005c157001504a6024812882db01240b6417fa09e002a0bec0490d3d05ee02492ae82f301248444177809225420bac049207d05ce024890482e30124484416f8092405a0b3c0490cf1058e024871681130124044415580920a020a5c049228505260248e0e828f012494c41458092280a0a0c04924c900ce0248032827b012457041398092253a09bc0491289))) (q (q (ReplayFast.packedGroup 6 0x624008804b0c1602bc0888ada8027050c2ae804b06922eec01780dc8007004c07b800302860044006804b176a305c0728d370fd6135427a8a2f09a6090402d8023026203a462d8ed903d203f2009c1430022012c5da8c171a8e0a1c00380788023004c07280050026003400885d90096182c0a1803301b2448419c855d0d723e2c06e8117031200d438a80f102c6051a009c03100960bcc17a80130b1e00f2009c005001a00b402582f500620d240a1833902fe187c00881bb01ee000c019834700322ff40c480250c160d3c0368341258a4c541d58bf700260052018c04b05ea305a00ac02d01c20e041d783b11be60d5c0a440118162012a006c0bf001a305c002800d16b2050c00881890096182c870821b25e60554575400d800a004400a81430312012c30585e900860bd401c8b9f176a044456d8031001a14cc5ca834d023d00c6002818900220054025804305ea00e40a1860b176a044456d803101d2390201cc04b05ea050c3f584d309aa090401180e90071010e002814300220624025860b015e0394870814702aa00ea00ac1430096010c5d68c0f018e00540dd8d368023289c0a189b9145e06ec76e804b01d600444e6404b9782012c043860f0c2216bc61281431a9a31840dd91210cd61ad46a8872d0112149c34283810671012e00280bf0312309414381430166353447b81bb02a64a245a583d1009a28ec17589dd00963182026c1551475012e01685530b2e4424040827d214a087c006874e8093001468f4047817e2eb2019c03313e24d9a020c0bf181d00fe19c807a807703c42c680e4804f009c0634039842a3c42019c12901b100be0dd92fd05ea001c89081bb0fd61abc11784010d7605a412280708033182c60e8019182e050c19c8b5903761e2c06b81c5000a2bac5fe803904363b3c0a7845f04fd006607b80db0202187402080db0a9d005e0dd85df16a24bcc0058032800f001c00c85570c16050c60b8b590376005c575800501ae071401c82fd00ba2ff422f8ece802f182c0028bfd0dca005a00fc00517f900660a1801f0aba006200fc007182d006605f80050286001c305818905fa303c5758b590962005e0058bf0800f005c00380ae802f005c00381430d1e2ed200bc0070b32005c56d89c9176a165417a852f028607ac0ee855d1dca003407482e31091005e0038bb5028614342ab82f50bce074400b804d00a2223a00bc01903a20bd400b82a7020e1754286801f051e0a4c14881d10aae0bd42cd859d0bce001401785390e6a1cf439d87390e561bec36c86e70ef20c446c4826f02d200ec2698151023a04840c5871d09b60c2c8f680bd1a1a09dc085402f820e1ed42ab83690912121c2698241235a36240b2826f0eea1ddc0a6870b0d1607b433981bd02661a4c25a40178baa143400c801f05260a440e887b50aae0bd4003859b0b3a179c29786bd0d82192c35f87290e721df436a89191b120c441b484d304de05a40a886910dc60014240824106160bdc05e8017005e0cf40e381bd065a14a2017c33f07520cac70681e11c31007e2f3860b0e921af497140198a1a1ed417a859b0b3a179c21e85b90032074497189810d82134c39c93cb123100662dc855705ea179c00c82ab0d8200bc39c804f0321006621e87b5009a041c7fb8046800f166c2ce85e70c16176414380490a1a012c00385570f6a006417a801f009e074401792f5020e011c01f84d30da61d2421e84848033012400c825d0285006600c843d000e1ed42ab804b0092143414385e70c16166421f806306d214d42408487083a0c4c08387270d5e0ab4325877d00be014c02c405f8aae4624143805f0a1a1194294806108aa21da031c5570a1a0a1c2f382590a721cf43258053055101863d980e7026e03cc88480ee80bf185c22c845701be0a7a003c259000d016600280f5069a03c406380a50e8501569ec9252800f012c02482870b36167402a82f51f06007c35e86bf0aba1ac436a9253000e0c4202ac04b00920a1c2f3860b0b32001407a80bf00a6031c1548981014a1af44c780f080a70bbc0688a6d0251012e02482870bb2182c92a858f037e1ad43578f8b0e5a1aec530890f220210f41a085311f061c5422b846f01e9012607282f500920a1c0644049850e166c2ce814301ca0bd43f592e30d7a1afc0b486b10d8e1b549298311036606d41378177009223640258c5a80931664024404b8d22421a024c67114da42dc10181790b9a218201fc03f0621011e01f91ac8087046c016403f82ca025a017c64b0d7e1df436a8f9f00be0c4200fc50d050e0bd42f382a9130205a435e86c10d7e1ac439c86d5224214e41888051012d002607f80088017273406c885b024602046078b59057a2f3c017800b138a2ff40b7800d003e29b4667807e807b4c3c5758163179d001e286803d038202e401f81bf05ea0a1c2f485d90c16010c027800700a2227433f86bd0d821bb43a4873904e6194429c86a50d5a190c28f85210ab61bac37b80cd09e2116425284d10846063a021c0b9008e00f201fc1690802135c90487750eee1ac435f887703064bd201ec2f5050e4bfc6c489810fc206fc3ba81d302ca02e435888771fea381c35340378b1a0d34305834e802b4bfc3b992fd045e05a4026801480670bcc15f8033038a003c01b8b3901d22bac0088ed8806f) (ReplayFast.packedGroup 5 0x353400a86c3001d005600b801519e5005e01182bd18b500561e68345001216ca007cd4d0286004c006800f045e305a001c0050006019a000c0010286155c0028019001a004c0a781bb08d61dd400a861700ce14b4012810d0e62071406b84d30d72448414e82a3184a16b422f92c51f3d005600680130032001400081430aae00fc870821b01ce163400a802f15d600845f8401587a244245a540058092005c00681430032004c002810d09a61fac00f40058376182c000855700ce0014048801b002a00840504009801200a2012c009048500160028d0c804700240fd4021801206aa00cca2f001a004c0a189cd005e28ea009c00d01ca004c0a180190002001400481bb01ea155c06d814f01d6080405481d50486051a00cc00701b9004e00380130002036c06e4013800a002407280f5001a053c0098001007603c42ab8143037604d40ea827901d6039c054873101b20b9435c850902d649540af843500ea0342009c00506ba039407a814f000a03d4063802708660ca478a40078026001c0724017800a344a003c017002600042ab8143000e305a00bc0131a9900560028cd88027001400980f5002a050c2ae800717f9005600980488013002400040138026273400681430aba004c000800901b2309400b860b0dca2f3c1008bf0802700340a1850d0aba06ec02a825d03a206ec2ae828708b6362a006c00d0285001e00381d105ea482491587770b6e14da006cbb517820014006801114b6035c0e280af0f8e000400485570c16003c767801302fe053c1948f691d9a2eb4263835d016e0f7c189828c8027001400080af00221f1c06b81c5001e3b3c305800d14b600242ab85710056062422e92451d990046000800900ad00360028b9e8017036c0004003898e020a000c00b008e001400580af173e2d64006887b000606cc02584cb00022e540f2834d060a14ea000c00b13720014005801100022e7c5ac804b015e0bd4001808101f2057c0ad81e702624c44120400b800a00340a1804b001603d40178bfc8017002c020800d0286012c01780bf018d002e00984cb001a000c0d9804b001600dc5f8400b8022002c02540138022003402280210996012c0a1860b0bd200bc89086b50d5e1ae43468f27006a093407880dd0a1e0294871934c80230714001400d982e000c0d98bb524a61abc35d80e5050e050c00181b300960bd497e822f0ee64bfc9718401048a09bc0b2806e800700140018011001a0094025860b02860ce4009817f022e062400a80210032008c06c80d1028e16ea011c1430096182c088802f15d500660028003001a050c19c801302fe009408b80150042)) (q (ReplayFast.packedGroup 1 0x1c6a840018002182c00880868003050c00c8013001a0004001800501ce353460b8287003a0bd44b08b4122120022002c0010006001400c8013001a) (ReplayFast.packedGroup 0 0x800b000e000c00680130286351c0178c1c8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28108 : (runProg 6 (evenMask 217) (s28108,get4 s28108 0) p28108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h4 h14 h16 h28 h30 h56 h64 h68 h80 h84 h90 h91 h107 h108 h110 h114 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4223,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u117 Z1056 117),(R Z5002 u14 14),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),(R (R Z5472 u91 91) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3106,(R (R Z6801 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z293,Z4443,Z293,Z293⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5108 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z5614 u56 56) u120 120),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3498,Z6959,Z3498,Z3498⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4736 u14 14) u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1600 u91 91),(R Z5241 u114 114),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2488,(R Z5762 u114 114),Z2488,Z2488⟩,⟨Z3713,(R Z7739 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z754 u80 80),(R Z4897 u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1799 107),(R Z5356 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6351,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4275 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R Z5035 u14 14) u127 127),Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R (R Z5502 u91 91) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3204 126),(R (R Z6831 u4 4) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4541 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),(R (R Z5142 u84 84) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2265 u43 43),Z5655,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3534,(R Z7064 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u16 Z553 16),Z4777,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R Z1653 u80 80),Z5269,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2576,(R Z5788 u127 127),Z2576,Z2576⟩,Z3760⟩,⟨⟨(R u65 Z843 65),(R Z4935 u14 14),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1843 u4 4),(R Z5380 u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u117 Z2863 117),Z6646,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4322 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R (R Z5058 u84 84) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5543,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3323,(R (R Z6854 u4 4) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z364 71),(R Z4627 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R Z5181 u84 84) u114 114),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5693 u114 114),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3577,Z7499,Z3577,Z3577⟩⟩,⟨⟨Z635,(R (R Z4812 u91 91) u127 127),Z635,Z635⟩,⟨Z1712,(R (R (R Z5300 u56 56) u114 114) u120 120),Z1712,Z1712⟩,⟨Z2645,(R (R Z5850 u56 56) u120 120),Z2645,Z2645⟩,Z3824⟩,⟨⟨Z884,(R (R Z4953 u14 14) u91 91),Z884,Z884⟩,⟨Z1902,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4096 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4366 u91 91) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R (R Z5585 u56 56) u120 120) u127 127),Z2151,Z2151⟩,⟨Z3386,(R (R Z6876 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z430 65),(R Z4686 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R Z5208 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2429,(R Z5726 u114 114),Z2429,Z2429⟩,⟨Z3647,(R Z7588 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z705,Z4861,Z705,Z705⟩,⟨(R Z1761 u114 114),(R Z5329 u90 90),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2675,(R (R Z5978 u4 4) u68 68),Z2675,Z2675⟩,Z3868⟩,⟨⟨(R Z969 u91 91),(R Z4974 u14 14),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1953,(R Z5441 u91 91),Z1953,Z1953⟩,⟨(R u57 Z3019 57),(R (R Z6759 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4243 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z5009 u14 14) u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2013 71),(R Z5486 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3121 u108 108),(R (R Z6807 u4 4) u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z297,(R (R Z4460 u56 56) u120 120),Z297,Z297⟩,⟨(R u57 Z1242 57),(R (R Z5114 u84 84) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 Z2240 107) u108 108),(R (R Z5629 u56 56) u120 120),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3506,Z6973,Z3506,Z3506⟩⟩,⟨⟨Z499,(R Z4746 u14 14),Z499,Z499⟩,⟨(R (R Z1604 u91 91) u127 127),Z5248,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z5768 u114 114),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3733,Z7771,Z3733,Z3733⟩⟩,⟨⟨(R u16 Z776 16),(R (R Z4907 u14 14) u84 84),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1818,(R (R Z5362 u90 90) u127 127),Z1818,Z1818⟩,⟨(R (R u117 Z2771 117) u125 125),Z6379,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4291 u90 90) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,(R Z5040 u14 14),Z1116,Z1116⟩,⟨Z2061,Z5509,Z2061,Z2061⟩,⟨Z3231,(R (R Z6837 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z329 71),Z4562,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5150 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z5664,Z2308,Z2308⟩,⟨Z3548,(R (R Z7133 u28 28) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4782,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R Z1658 u80 80),(R (R Z5274 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2584,(R Z5822 u127 127),Z2584,Z2584⟩,Z3776⟩,⟨⟨(R u65 Z851 65),(R (R Z4939 u14 14) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R (R Z5397 u90 90) u114 114),Z1856,Z1856⟩,⟨(R u57 Z2939 57),Z6710,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4056 u14 14)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4330 u91 91),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1143 7),(R Z5065 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5549,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3337,(R (R (R Z6859 u4 4) u68 68) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R Z4651 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),(R (R Z5699 u56 56) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3593,Z7509,Z3593,Z3593⟩⟩,⟨⟨Z647,(R (R Z4823 u56 56) u120 120),Z647,Z647⟩,⟨Z1726,(R (R Z5310 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2658,(R (R Z5856 u114 114) u127 127),Z2658,Z2658⟩,Z3835⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4959 u14 14) u91 91),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1914 117),(R Z5421 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4111 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4382,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1184,(R (R Z5088 u84 84) u91 91),Z1184,Z1184⟩,⟨Z2161,(R (R Z5595 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3424,Z6903,Z3424,Z3424⟩⟩,⟨⟨Z450,Z4702,Z450,Z450⟩,⟨(R u126 Z1542 126),(R (R Z5216 u91 91) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2438 107),(R Z5731 u127 127),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3661,Z7613,Z3661,Z3661⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4876,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1765,(R (R Z5334 u90 90) u114 114),Z1765,Z1765⟩,⟨Z2686,(R (R Z5998 u4 4) u68 68),Z2686,Z2686⟩,Z3876⟩,⟨⟨Z983,(R Z4979 u14 14),Z983,Z983⟩,⟨Z1963,(R Z5454 u91 91),Z1963,Z1963⟩,⟨(R u57 Z3031 57),(R (R Z6771 u4 4) u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4254 u90 90) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z5015 u14 14) u114 114),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5492 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3181 62),(R (R Z6813 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4475,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1250 57),(R (R Z5121 u84 84) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2255,(R Z5638 u114 114),Z2255,Z2255⟩,⟨Z3519,(R Z6988 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4752 u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5256,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z5773 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R Z7792 u108 108),Z3739,Z3739⟩⟩,⟨⟨(R u16 (R Z782 u14 14) 16),(R (R Z4914 u14 14) u84 84),(R u16 (R Z782 u14 14) 16),(R u16 (R Z782 u14 14) 16)⟩,⟨Z1823,(R (R Z5367 u90 90) u114 114),Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z6395,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1123,(R (R Z5045 u14 14) u114 114),Z1123,Z1123⟩,⟨Z2074,(R Z5515 u114 114),Z2074,Z2074⟩,⟨(R Z3235 u64 64),(R (R (R Z6843 u4 4) u28 28) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4567 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1439,(R Z5155 u84 84),Z1439,Z1439⟩,⟨Z2319,Z5670,Z2319,Z2319⟩,⟨Z3564,Z7164,Z3564,Z3564⟩⟩,⟨⟨Z599,(R (R Z4793 u90 90) u114 114),Z599,Z599⟩,⟨(R u65 Z1692 65),(R Z5286 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R (R Z5835 u56 56) u120 120),Z2620,Z2620⟩,Z3783⟩,⟨⟨Z859,(R (R Z4944 u14 14) u90 90),Z859,Z859⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5402 u90 90) u127 127),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u57 Z2943 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4063 u14 14) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4346 u91 91) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5565 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R (R Z6864 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z402 1),(R Z4670 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1485,(R Z5197 u90 90),Z1485,Z1485⟩,⟨(R Z2370 u14 14),Z5709,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3614,(R Z7522 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z684,Z4839,Z684,Z684⟩,⟨Z1740,(R (R Z5315 u90 90) u91 91),Z1740,Z1740⟩,⟨Z2663,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2663,Z2663⟩,Z3858⟩,⟨⟨Z926,(R (R (R Z4965 u14 14) u91 91) u127 127),Z926,Z926⟩,⟨Z1927,(R Z5429 u91 91),Z1927,Z1927⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z6744 u4 4) u68 68) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4118 u14 14) u127 127)⟩⟩,⟨⟨⟨Z270,(R Z4399 u114 114),Z270,Z270⟩,⟨Z1203,(R (R Z5094 u84 84) u91 91),Z1203,Z1203⟩,⟨(R (R Z2185 u108 108) u110 110),Z5600,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3430,Z6923,Z3430,Z3430⟩⟩,⟨⟨Z470,(R (R Z4724 u56 56) u120 120),Z470,Z470⟩,⟨Z1554,Z5222,Z1554,Z1554⟩,⟨(R u16 Z2458 16),(R Z5737 u127 127),(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3677,(R Z7633 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z723 7),(R Z4883 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z5341 u90 90),Z1788,Z1788⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z6014 u4 4) u68 68) u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3880⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R Z4984 u14 14),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1974 u110 110),(R (R (R Z5461 u56 56) u91 91) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6777 u4 4) u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,(R (R Z5020 u14 14) u127 127),Z1089,Z1089⟩,⟨Z2035,(R (R Z5497 u91 91) u114 114),Z2035,Z2035⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6821 u4 4) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4521,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2259,(R (R Z5650 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3527,(R Z7005 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R Z540 u91 91),Z4772,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1639,Z5261,Z1639,Z1639⟩,⟨Z2561,(R (R Z5780 u56 56) u120 120),Z2561,Z2561⟩,⟨Z3754,(R Z7828 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4919 u14 14) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R Z5375 u90 90),Z1830,Z1830⟩,⟨Z2825,(R (R Z6555 u28 28) u108 108),Z2825,Z2825⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4314 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R (R (R Z5054 u14 14) u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z2081 u120 120),(R Z5531 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),(R (R Z6848 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4586 u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5172 u84 84) u114 114),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2336,(R Z5687 u114 114),Z2336,Z2336⟩,⟨Z3570,Z7308,Z3570,Z3570⟩⟩,⟨⟨Z628,(R Z4803 u91 91),Z628,Z628⟩,⟨(R u65 Z1701 65),(R (R Z5295 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2637,(R Z5841 u114 114),Z2637,Z2637⟩,Z3789⟩,⟨⟨Z877,(R (R (R (R Z4949 u14 14) u56 56) u90 90) u120 120),Z877,Z877⟩,⟨(R Z1897 u53 53),(R (R (R Z5407 u90 90) u114 114) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),(R (R Z6724 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4072 u14 14)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4359 u56 56) u91 91) u120 120),Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2143,(R Z5571 u127 127),Z2143,Z2143⟩,⟨Z3380,(R (R (R Z6870 u4 4) u68 68) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1496 u125 125),(R Z5203 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2411,(R (R Z5714 u56 56) u120 120),Z2411,Z2411⟩,⟨Z3619,(R Z7535 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z4847,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1753,(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),Z1753,Z1753⟩,⟨Z2668,(R (R Z5958 u4 4) u68 68),Z2668,Z2668⟩,Z3862⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z4969 u14 14),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1948,(R Z5433 u91 91),Z1948,Z1948⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6753 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z289,Z4414,Z289,Z289⟩,⟨Z1222,(R (R Z5100 u84 84) u91 91),Z1222,Z1222⟩,⟨(R u107 Z2228 107),(R (R Z5605 u56 56) u120 120),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3469,Z6930,Z3469,Z3469⟩⟩,⟨⟨Z481,(R Z4730 u127 127),Z481,Z481⟩,⟨Z1566,(R (R Z5232 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u16 Z2467 16),(R Z5746 u127 127),(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3707,Z7679,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4891 u56 56) u114 114) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1793 107),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u117 Z2757 117),Z6079,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3884⟩,⟨⟨(R Z1046 u53 53),(R Z4995 u14 14),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),(R (R Z5467 u91 91) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4195 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4227,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1058 117),(R Z5005 u14 14),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2007 71),(R Z5481 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3115,(R (R (R Z6802 u4 4) u68 68) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z294,(R Z4445 u114 114),Z294,Z294⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5109 u84 84) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5615,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3500,Z6965,Z3500,Z3500⟩⟩,⟨⟨(R Z491 u90 90),(R Z4737 u14 14),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5242,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5765 u56 56) u120 120),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3715,(R (R Z7744 u28 28) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u16 Z764 16),(R (R Z4901 u56 56) u120 120),(R u16 Z764 16),(R u16 Z764 16)⟩,⟨(R u107 Z1802 107),(R (R Z5357 u90 90) u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6359,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4283 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R (R Z5036 u14 14) u114 114),Z1109,Z1109⟩,⟨(R Z2055 u56 56),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3206 126),(R (R Z6832 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4542 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5145 u56 56) u84 84) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z5656,Z2295,Z2295⟩,⟨Z3545,(R Z7097 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u16 Z559 16),(R Z4778 u114 114),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R Z1655 u80 80),Z5270,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2579,(R Z5817 u114 114),Z2579,Z2579⟩,Z3762⟩,⟨⟨(R u65 Z845 65),(R (R Z4936 u14 14) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,(R (R Z5381 u90 90) u127 127),Z1845,Z1845⟩,⟨(R u117 Z2864 117),Z6678,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4325 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5060 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z5544,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,(R (R Z6856 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4639 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),(R (R (R Z5182 u84 84) u114 114) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5695 u56 56) u114 114) u120 120),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3579,(R Z7502 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z641,Z4813,Z641,Z641⟩,⟨Z1714,(R Z5301 u114 114),Z1714,Z1714⟩,⟨Z2646,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2646,Z2646⟩,Z3825⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4955 u14 14) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1903 117),(R (R Z5417 u90 90) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2953 121),(R (R Z6734 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4099 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4368 u91 91) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,(R Z5586 u127 127),Z2157,Z2157⟩,⟨Z3388,(R (R Z6877 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4690 u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R Z5209 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2431,Z5727,Z2431,Z2431⟩,⟨Z3651,(R Z7595 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4862 u114 114),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1762 u114 114),(R Z5330 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2680,(R (R Z5986 u4 4) u68 68),Z2680,Z2680⟩,Z3873⟩,⟨⟨Z971,(R (R (R Z4976 u14 14) u56 56) u120 120),Z971,Z971⟩,⟨Z1954,(R (R Z5448 u91 91) u114 114),Z1954,Z1954⟩,⟨(R u57 Z3020 57),(R (R (R Z6760 u4 4) u68 68) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1070,(R Z5010 u14 14),Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R (R Z5488 u91 91) u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z298,Z4462,Z298,Z298⟩,⟨(R u57 Z1244 57),(R Z5116 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2241 107),(R (R Z5635 u56 56) u120 120),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3510,Z6976,Z3510,Z3510⟩⟩,⟨⟨Z514,(R (R (R Z4748 u14 14) u56 56) u120 120),Z514,Z514⟩,⟨(R (R Z1605 u91 91) u127 127),Z5250,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2507,Z5769,Z2507,Z2507⟩,⟨Z3735,(R Z7787 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u16 Z777 16),(R (R Z4908 u14 14) u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1819,(R Z5363 u90 90),Z1819,Z1819⟩,⟨Z2772,Z6382,Z2772,Z2772⟩,(R Z3990 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4292 u90 90) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R (R Z5041 u14 14) u127 127),Z1118,Z1118⟩,⟨Z2067,Z5510,Z2067,Z2067⟩,⟨(R Z3232 u64 64),(R (R (R Z6839 u4 4) u28 28) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4563,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R Z5151 u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z5665,Z2310,Z2310⟩,⟨Z3550,(R Z7141 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z4787 u90 90),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R u1 Z1663 1),Z5275,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2585,Z2585⟩,Z3778⟩,⟨⟨(R u65 Z853 65),(R (R Z4940 u14 14) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u108 108),(R Z5398 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u57 Z2940 57),(R (R Z6714 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4331 u91 91),Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5066 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5550 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3339,(R (R Z6860 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4662 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1479,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),Z1479,Z1479⟩,⟨(R u62 Z2360 62),(R (R Z5705 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3595,(R Z7512 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z649,(R Z4825 u127 127),Z649,Z649⟩,⟨Z1728,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1728,Z1728⟩,⟨Z2660,(R (R (R Z5860 u56 56) u114 114) u120 120),Z2660,Z2660⟩,Z3837⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z4960 u14 14) u91 91) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1919,(R Z5424 u91 91),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R (R Z6739 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4112 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z4383,Z247,Z247⟩,⟨Z1193,(R (R Z5089 u84 84) u91 91),Z1193,Z1193⟩,⟨Z2162,Z5596,Z2162,Z2162⟩,⟨Z3425,(R Z6913 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z456,(R Z4706 u127 127),Z456,Z456⟩,⟨(R u126 Z1546 126),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2440 107),(R Z5732 u114 114),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3663,(R Z7614 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z716 7),(R Z4877 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,(R Z5335 u90 90),Z1768,Z1768⟩,⟨Z2700,(R (R Z6002 u4 4) u68 68),Z2700,Z2700⟩,Z3877⟩,⟨⟨(R Z992 u28 28),(R Z4980 u14 14),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1966,(R Z5456 u91 91),Z1966,Z1966⟩,⟨(R u57 Z3033 57),(R (R Z6773 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4255 u90 90) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1080,(R Z5016 u14 14),Z1080,Z1080⟩,⟨(R u71 Z2022 71),(R (R Z5493 u91 91) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3182 62),(R (R (R Z6814 u4 4) u68 68) u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2256,(R (R (R Z5640 u56 56) u114 114) u120 120),Z2256,Z2256⟩,⟨Z3521,(R Z6992 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4762 u84 84) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1633,(R Z5257 u127 127),Z1633,Z1633⟩,⟨(R u121 Z2548 121),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3741,Z7794,Z3741,Z3741⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1824,(R Z5368 u90 90),Z1824,Z1824⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6442,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z4010⟩⟩,⟨⟨⟨Z35,(R Z4306 u90 90),Z35,Z35⟩,⟨Z1124,(R (R (R Z5046 u14 14) u114 114) u127 127),Z1124,Z1124⟩,⟨(R Z2077 u120 120),(R (R Z5518 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3237,(R (R (R (R Z6844 u4 4) u28 28) u68 68) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4570,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5156 u84 84) u127 127),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2320,(R Z5671 u127 127),Z2320,Z2320⟩,⟨Z3566,(R (R Z7253 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4796 u56 56) u90 90) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1694 65),(R (R Z5289 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2623,Z2623⟩,Z3784⟩,⟨⟨Z864,(R (R Z4945 u14 14) u90 90),Z864,Z864⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5403 u90 90) u114 114),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u57 Z2944 57),(R (R Z6720 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4064 u14 14) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4347 u91 91) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5071 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z5566 u114 114),Z2136,Z2136⟩,⟨Z3375,(R (R (R Z6865 u4 4) u68 68) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R Z4671 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z5198 u90 90),Z1487,Z1487⟩,⟨Z2401,Z5710,Z2401,Z2401⟩,⟨Z3615,(R Z7524 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z686,Z4842,Z686,Z686⟩,⟨Z1743,(R (R Z5316 u90 90) u91 91),Z1743,Z1743⟩,⟨Z2664,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2664,Z2664⟩,Z3859⟩,⟨⟨Z935,(R Z4966 u14 14),Z935,Z935⟩,⟨Z1937,(R (R Z5430 u91 91) u127 127),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6746 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4120 u14 14) u127 127)⟩⟩,⟨⟨⟨Z286,Z4402,Z286,Z286⟩,⟨(R Z1205 u56 56),(R (R Z5095 u84 84) u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2187 u110 110),Z5601,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3443,Z6925,Z3443,Z3443⟩⟩,⟨⟨Z473,(R (R (R Z4726 u56 56) u120 120) u127 127),Z473,Z473⟩,⟨Z1557,Z5225,Z1557,Z1557⟩,⟨Z2459,(R (R (R Z5740 u56 56) u114 114) u120 120),Z2459,Z2459⟩,⟨Z3689,(R Z7639 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z725 7),Z4884,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1789 u43 43),(R Z5342 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z6022 u4 4) u68 68),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3881⟩,⟨⟨Z1023,(R (R (R Z4988 u14 14) u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1975 u110 110),(R (R Z5463 u91 91) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,(R (R Z6793 u4 4) u68 68),Z3071,Z3071⟩,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4270 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),(R (R Z5030 u14 14) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R (R (R Z5498 u91 91) u114 114) u127 127),Z2041,Z2041⟩,⟨(R u126 Z3200 126),(R (R Z6823 u4 4) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4523,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1296,(R Z5138 u84 84),Z1296,Z1296⟩,⟨Z2260,(R (R (R Z5651 u56 56) u120 120) u127 127),Z2260,Z2260⟩,⟨Z3528,Z7016,Z3528,Z3528⟩⟩,⟨⟨Z546,Z4773,Z546,Z546⟩,⟨Z1641,(R Z5262 u114 114),Z1641,Z1641⟩,⟨Z2566,(R Z5782 u127 127),Z2566,Z2566⟩,⟨Z3756,(R Z7838 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4920 u14 14) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z5376 u90 90) u114 114),Z1832,Z1832⟩,⟨Z2842,(R Z6562 u28 28),Z2842,Z2842⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4315 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R (R (R Z5055 u14 14) u56 56) u120 120) u127 127),Z1128,Z1128⟩,⟨(R Z2082 u120 120),Z5532,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z6849 u4 4) u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4587 u127 127),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2339,(R (R Z5690 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3572,Z7337,Z3572,Z3572⟩⟩,⟨⟨Z629,(R Z4806 u91 91),Z629,Z629⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,(R (R Z5842 u114 114) u127 127),Z2640,Z2640⟩,Z3791⟩,⟨⟨Z879,(R (R Z4950 u14 14) u90 90),Z879,Z879⟩,⟨Z1898,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1898,Z1898⟩,⟨(R u57 Z2948 57),(R (R Z6725 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4079 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R (R (R Z5574 u56 56) u114 114) u120 120),Z2145,Z2145⟩,⟨Z3382,(R (R Z6872 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u125 125),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2423 u43 43),Z5715,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z4853 u114 114),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1756,(R (R Z5325 u90 90) u91 91),Z1756,Z1756⟩,⟨Z2669,(R (R Z5962 u4 4) u68 68),Z2669,Z2669⟩,Z3863⟩,⟨⟨(R Z966 u84 84),(R Z4971 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1949,(R Z5436 u91 91),Z1949,Z1949⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨Z290,(R Z4418 u127 127),Z290,Z290⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5101 u84 84) u91 91) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),(R Z5607 u127 127),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3470,Z6931,Z3470,Z3470⟩⟩,⟨⟨Z484,(R Z4732 u127 127),Z484,Z484⟩,⟨Z1571,Z5233,Z1571,Z1571⟩,⟨(R u16 Z2469 16),(R (R Z5750 u56 56) u120 120),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3708,(R (R Z7693 u28 28) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z748 71),(R Z4892 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1794,(R Z5352 u90 90),Z1794,Z1794⟩,⟨(R u117 Z2758 117),Z6094,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3885⟩,⟨⟨(R Z1049 u53 53),(R (R (R Z4999 u14 14) u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1987 7),(R Z5468 u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6798 u4 4) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4229 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1062 117),(R (R Z5006 u14 14) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2010 71),(R (R Z5482 u91 91) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3118 u108 108),(R (R Z6804 u4 4) u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z295,(R (R Z4458 u56 56) u120 120),Z295,Z295⟩,⟨Z1235,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5616 u127 127),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3503,(R Z6967 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z492 u90 90),(R Z4743 u14 14),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5244 u56 56) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z5766,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3725,(R Z7761 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4904 u14 14) u84 84),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨(R u107 Z1805 107),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6362 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4289 u90 90) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,(R Z5037 u14 14),Z1110,Z1110⟩,⟨Z2057,(R (R (R (R Z5507 u56 56) u91 91) u120 120) u127 127),Z2057,Z2057⟩,⟨(R u126 Z3208 126),(R (R Z6834 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4543 u56 56) u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R (R Z5147 u84 84) u127 127),Z1358,Z1358⟩,⟨Z2296,(R Z5657 u114 114),Z2296,Z2296⟩,⟨Z3546,(R Z7103 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z575,Z4779,Z575,Z575⟩,⟨(R Z1656 u80 80),(R Z5271 u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2581,(R (R Z5820 u56 56) u120 120),Z2581,Z2581⟩,Z3763⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4937 u14 14) u90 90) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,(R Z5390 u90 90),Z1847,Z1847⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6694 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4326 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5062 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5545 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,(R (R Z6857 u4 4) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4640 u56 56) u120 120),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1470 u30 30),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),(R Z5696 u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩,⟨⟨Z644,Z4816,Z644,Z644⟩,⟨Z1723,(R (R Z5302 u114 114) u127 127),Z1723,Z1723⟩,⟨Z2647,(R Z5852 u127 127),Z2647,Z2647⟩,Z3830⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4956 u14 14) u91 91),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u117 Z1905 117),(R Z5419 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),(R (R Z6735 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4100 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4371,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,Z5588,Z2159,Z2159⟩,⟨Z3390,(R (R (R Z6879 u4 4) u68 68) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z436,(R (R Z4698 u56 56) u120 120),Z436,Z436⟩,⟨(R u126 Z1536 126),(R Z5211 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2432 107),(R (R Z5729 u56 56) u120 120),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3656,Z7603,Z3656,Z3656⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4865 u56 56) u120 120),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1763 u114 114),(R Z5332 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2681,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2681,Z2681⟩,Z3874⟩,⟨⟨Z974,(R Z4977 u14 14),Z974,Z974⟩,⟨Z1957,(R (R (R Z5451 u56 56) u91 91) u120 120),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R (R Z6762 u4 4) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4250 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1076,(R (R Z5011 u14 14) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5489 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6810 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4464,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1245 57),(R Z5117 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2253,Z5636,Z2253,Z2253⟩,⟨Z3512,(R Z6978 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4750 u14 14) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1606,Z5251,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R (R Z5771 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7788,Z3737,Z3737⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4910 u14 14) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1820,(R Z5365 u90 90),Z1820,Z1820⟩,⟨(R u62 Z2789 62),(R Z6386 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4294 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R (R Z5042 u14 14) u114 114),Z1119,Z1119⟩,⟨Z2069,Z5511,Z2069,Z2069⟩,⟨(R Z3233 u64 64),(R (R (R Z6840 u4 4) u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4564,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5152 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2316,(R Z5666 u114 114),Z2316,Z2316⟩,⟨Z3551,(R Z7154 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z597 u68 68) u80 80) u108 108),(R Z4789 u90 90),(R (R (R Z597 u68 68) u80 80) u108 108),(R (R (R Z597 u68 68) u80 80) u108 108)⟩,⟨(R u1 Z1672 1),(R Z5276 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2586,(R (R Z5827 u114 114) u127 127),Z2586,Z2586⟩,Z3780⟩,⟨⟨(R u65 Z854 65),(R (R Z4941 u14 14) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u57 Z2941 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4060 u14 14) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4339 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5067 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5559,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3341,(R (R Z6861 u4 4) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4663 u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1481,(R (R Z5193 u90 90) u91 91),Z1481,Z1481⟩,⟨(R u62 Z2362 62),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3596,Z7514,Z3596,Z3596⟩⟩,⟨⟨Z651,(R Z4832 u114 114),Z651,Z651⟩,⟨Z1729,(R Z5312 u127 127),Z1729,Z1729⟩,⟨Z2661,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z2661,Z2661⟩,Z3841⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R (R Z4963 u14 14) u56 56) u91 91) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1924,(R (R Z5425 u91 91) u114 114),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R (R Z6740 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4391,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1196,(R (R Z5090 u84 84) u91 91),Z1196,Z1196⟩,⟨Z2171,(R Z5597 u127 127),Z2171,Z2171⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩,⟨⟨Z460,(R (R Z4722 u56 56) u120 120),Z460,Z460⟩,⟨(R Z1547 u90 90),(R Z5220 u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2451 u127 127),Z5733,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3672,Z7624,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z719 7),Z4878,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1771,Z1771⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6006 u4 4) u68 68),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3878⟩,⟨⟨(R (R Z994 u4 4) u28 28),(R Z4981 u14 14),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R Z1971 u110 110),(R (R Z5458 u91 91) u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),(R (R Z6774 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4258 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R (R (R Z5018 u14 14) u56 56) u120 120),Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R (R Z5494 u91 91) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3188 62),(R (R Z6816 u4 4) u68 68),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4502 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R (R Z5126 u84 84) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2257,(R (R Z5642 u114 114) u127 127),Z2257,Z2257⟩,⟨Z3522,(R (R Z6997 u28 28) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1634,Z5258,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5777 u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3747,(R Z7808 u108 108),Z3747,Z3747⟩⟩,⟨⟨(R u16 (R Z784 u14 14) 16),(R (R Z4916 u14 14) u84 84),(R u16 (R Z784 u14 14) 16),(R u16 (R Z784 u14 14) 16)⟩,⟨Z1826,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1826,Z1826⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6534 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4310 u90 90) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,(R (R (R Z5048 u14 14) u56 56) u120 120),Z1125,Z1125⟩,⟨(R Z2079 u120 120),Z5519,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4578 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5165 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2321,(R Z5681 u114 114),Z2321,Z2321⟩,⟨Z3568,(R Z7283 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z621 u14 14),(R Z4799 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5292 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z5837 u127 127),Z2632,Z2632⟩,Z3786⟩,⟨⟨Z866,(R (R (R Z4946 u14 14) u90 90) u114 114),Z866,Z866⟩,⟨Z1871,(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4065 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4350 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5072 u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2140,(R (R Z5569 u56 56) u120 120),Z2140,Z2140⟩,⟨Z3376,(R (R Z6867 u4 4) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z418 65),(R Z4674 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R Z5200 u90 90),Z1490,Z1490⟩,⟨Z2404,(R Z5711 u114 114),Z2404,Z2404⟩,⟨Z3616,(R (R Z7527 u28 28) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z695,(R Z4843 u114 114),Z695,Z695⟩,⟨Z1749,(R (R Z5317 u90 90) u91 91),Z1749,Z1749⟩,⟨Z2665,Z5947,Z2665,Z2665⟩,Z3860⟩,⟨⟨Z938,(R Z4967 u14 14),Z938,Z938⟩,⟨Z1945,(R Z5431 u91 91),Z1945,Z1945⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6750 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z4411 u56 56) u120 120),Z287,Z287⟩,⟨(R Z1206 u56 56),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z5602 u114 114),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3445,Z6926,Z3445,Z3445⟩⟩,⟨⟨Z477,(R (R (R Z4727 u56 56) u120 120) u127 127),Z477,Z477⟩,⟨Z1560,Z5227,Z1560,Z1560⟩,⟨(R u16 Z2461 16),(R (R Z5742 u114 114) u127 127),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3691,(R Z7643 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4886 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),(R Z5344 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2746 117),(R (R Z6026 u4 4) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩,Z3882⟩,⟨⟨Z1025,(R Z4989 u14 14),Z1025,Z1025⟩,⟨(R Z1976 u110 110),(R Z5465 u91 91),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3092 u64 64),(R (R Z6794 u4 4) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4271 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,(R (R (R Z5033 u14 14) u56 56) u120 120),Z1103,Z1103⟩,⟨Z2052,(R (R (R Z5500 u56 56) u91 91) u120 120),Z2052,Z2052⟩,⟨(R u126 Z3201 126),(R (R (R Z6825 u4 4) u68 68) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4530 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2261,(R Z5652 u127 127),Z2261,Z2261⟩,⟨Z3530,Z7026,Z3530,Z3530⟩⟩,⟨⟨(R u16 Z547 16),Z4774,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1643,(R (R Z5265 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2567,(R (R Z5786 u56 56) u120 120),Z2567,Z2567⟩,Z3757⟩,⟨⟨(R u1 Z825 1),(R (R Z4921 u14 14) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,(R Z5377 u90 90),Z1835,Z1835⟩,⟨Z2843,Z6594,Z2843,Z2843⟩,(R (R Z4038 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4319 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5056 u14 14) u127 127),Z1129,Z1129⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨Z3319,(R (R Z6851 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z344 7),Z4621,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5178 u84 84) u114 114),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5691,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3574,Z7389,Z3574,Z3574⟩⟩,⟨⟨Z631,(R (R Z4807 u91 91) u114 114),Z631,Z631⟩,⟨(R u65 Z1704 65),(R Z5297 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,(R (R Z5844 u56 56) u120 120),Z2642,Z2642⟩,Z3792⟩,⟨⟨Z880,(R (R (R Z4951 u14 14) u90 90) u127 127),Z880,Z880⟩,⟨Z1899,(R (R Z5411 u90 90) u127 127),Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R (R (R Z6727 u4 4) u68 68) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4084 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4362 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R (R Z5576 u114 114) u127 127),Z2147,Z2147⟩,⟨Z3384,(R (R (R Z6874 u4 4) u68 68) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u125 125),(R Z5206 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2427 u43 43),(R Z5716 u127 127),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3644,(R Z7562 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4856 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1759 u114 114),(R (R (R Z5326 u90 90) u91 91) u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2670,(R (R Z5966 u4 4) u68 68),Z2670,Z2670⟩,Z3864⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z4972 u14 14),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1950,(R (R Z5437 u91 91) u114 114),Z1950,Z1950⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6755 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4159 u84 84)⟩⟩,⟨⟨⟨Z291,(R Z4419 u127 127),Z291,Z291⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5102 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2232 107),Z5609,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3471,(R Z6949 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4733 u14 14) u84 84),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1581,(R Z5234 u127 127),Z1581,Z1581⟩,⟨(R u16 Z2472 16),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3710,(R Z7695 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4893 u114 114) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1796 107),(R Z5353 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2761 117),Z6114,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3886⟩,⟨⟨(R u117 Z1053 117),(R Z5000 u14 14),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1990 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3102,(R (R Z6799 u4 4) u68 68),Z3102,Z3102⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4231 u114 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1064 117),(R Z5007 u14 14),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2012 71),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3120 u108 108),(R (R Z6806 u4 4) u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z296,(R (R Z4459 u56 56) u120 120),Z296,Z296⟩,⟨(R u57 Z1239 57),(R Z5113 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5625,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3505,(R Z6972 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z493,(R (R Z4745 u14 14) u114 114),Z493,Z493⟩,⟨(R Z1603 u127 127),(R Z5246 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z5767 u127 127),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3727,(R (R Z7764 u28 28) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R Z4905 u14 14) u84 84) u90 90),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1814,(R Z5361 u90 90),Z1814,Z1814⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6363 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4290 u90 90) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R (R (R Z5039 u14 14) u56 56) u120 120),Z1114,Z1114⟩,⟨Z2058,(R (R Z5508 u91 91) u127 127),Z2058,Z2058⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R (R Z6835 u4 4) u68 68) u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4546,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),(R Z5149 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2299,(R (R Z5660 u56 56) u120 120),Z2299,Z2299⟩,⟨Z3547,(R Z7130 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),(R (R Z4781 u56 56) u120 120),(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨(R Z1657 u80 80),Z5272,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2582,Z5821,Z2582,Z2582⟩,Z3775⟩,⟨⟨(R u65 Z849 65),(R (R Z4938 u14 14) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1850,Z1850⟩,⟨(R u57 Z2938 57),Z6702,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4327 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R Z5063 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R (R Z5548 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3333,(R (R Z6858 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z387,(R Z4647 u127 127),Z387,Z387⟩,⟨(R Z1471 u30 30),(R (R Z5186 u84 84) u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),(R (R Z5697 u114 114) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3591,(R Z7508 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z646,Z4819,Z646,Z646⟩,⟨Z1724,(R Z5306 u127 127),Z1724,Z1724⟩,⟨Z2649,(R (R (R Z5854 u56 56) u114 114) u120 120),Z2649,Z2649⟩,Z3833⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4958 u14 14) u91 91),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u117 Z1911 117),(R Z5420 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),(R (R Z6736 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4110 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4379,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1182,Z1182⟩,⟨Z2160,Z5591,Z2160,Z2160⟩,⟨Z3422,(R (R Z6881 u4 4) u68 68),Z3422,Z3422⟩⟩,⟨⟨Z440,(R (R Z4699 u56 56) u120 120),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5212 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2434 107),Z5730,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3658,Z7607,Z3658,Z3658⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4866,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1764 u114 114),(R Z5333 u90 90),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2682,(R (R Z5994 u4 4) u68 68),Z2682,Z2682⟩,Z3875⟩,⟨⟨Z977,(R (R Z4978 u14 14) u127 127),Z977,Z977⟩,⟨Z1962,(R (R Z5453 u91 91) u127 127),Z1962,Z1962⟩,⟨(R u57 Z3029 57),(R (R Z6765 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4251 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5014 u14 14),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6811 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4468 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),(R Z5120 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R Z5637 u127 127),Z2254,Z2254⟩,⟨Z3515,(R Z6982 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z517 u43 43),(R Z4751 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u16 Z1614 16),(R (R Z5255 u56 56) u120 120),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5772,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3738,(R Z7791 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z4911 u14 14) u84 84),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1821,(R Z5366 u90 90),Z1821,Z1821⟩,⟨(R u62 Z2790 62),Z6394,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R (R (R (R Z5044 u14 14) u56 56) u114 114) u120 120),Z1121,Z1121⟩,⟨Z2071,Z5514,Z2071,Z2071⟩,⟨(R Z3234 u64 64),(R (R (R Z6841 u4 4) u28 28) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4565 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2318,(R (R Z5669 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3563,(R Z7163 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z598 u68 68) u80 80) u108 108),(R Z4792 u90 90),(R (R (R Z598 u68 68) u80 80) u108 108),(R (R (R Z598 u68 68) u80 80) u108 108)⟩,⟨(R u65 Z1689 65),Z5285,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R (R Z5829 u56 56) u120 120),Z2613,Z2613⟩,Z3782⟩,⟨⟨(R u65 Z856 65),(R (R Z4942 u14 14) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5401 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u57 Z2942 57),(R (R Z6718 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4343 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5068 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R (R Z5563 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R (R Z6862 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R Z5195 u90 90),Z1484,Z1484⟩,⟨(R u62 Z2365 62),(R Z5707 u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3613,(R Z7518 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z683,(R Z4837 u127 127),Z683,Z683⟩,⟨Z1739,(R (R Z5314 u90 90) u91 91),Z1739,Z1739⟩,⟨Z2662,(R (R Z5866 u56 56) u120 120),Z2662,Z2662⟩,Z3854⟩,⟨⟨Z917,(R (R Z4964 u14 14) u91 91),Z917,Z917⟩,⟨Z1925,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R (R Z6741 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4397 u114 114),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1199,(R (R Z5092 u84 84) u91 91),Z1199,Z1199⟩,⟨(R (R Z2183 u108 108) u110 110),Z5598,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩,⟨⟨Z467,(R (R Z4723 u56 56) u120 120),Z467,Z467⟩,⟨Z1553,(R (R Z5221 u91 91) u127 127),Z1553,Z1553⟩,⟨Z2454,(R (R Z5735 u56 56) u120 120),Z2454,Z2454⟩,⟨Z3675,(R Z7628 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4880 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u43 43),(R (R Z5339 u90 90) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z6010 u4 4) u68 68),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3879⟩,⟨⟨(R (R Z995 u4 4) u28 28),(R Z4983 u14 14),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨(R Z1972 u110 110),(R Z5459 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z6775 u4 4) u68 68) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4259 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5019 u14 14),Z1088,Z1088⟩,⟨Z2030,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z2030,Z2030⟩,⟨(R u62 Z3191 62),(R (R Z6818 u4 4) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4506,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),(R (R Z5132 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R (R Z5644 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3525,Z7003,Z3525,Z3525⟩⟩,⟨⟨(R u107 Z526 107),(R Z4768 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1637,Z5260,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5778 u114 114) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3752,(R Z7812 u108 108),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4918 u14 14) u56 56) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R (R Z5372 u90 90) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2818 126),(R (R Z6554 u28 28) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4025 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4311 u90 90) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,(R Z5049 u14 14),Z1126,Z1126⟩,⟨(R Z2080 u120 120),(R (R Z5529 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2334,(R (R Z5684 u56 56) u120 120),Z2334,Z2334⟩,⟨Z3569,Z7284,Z3569,Z3569⟩⟩,⟨⟨Z626,(R Z4800 u91 91),Z626,Z626⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R (R (R Z5840 u56 56) u114 114) u120 120),Z2635,Z2635⟩,Z3787⟩,⟨⟨Z875,(R (R Z4947 u14 14) u90 90),Z875,Z875⟩,⟨(R Z1894 u53 53),(R (R Z5406 u90 90) u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),(R (R Z6723 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4067 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,Z5570,Z2141,Z2141⟩,⟨Z3378,(R (R Z6869 u4 4) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z421 65),(R Z4676 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1495 u125 125),(R Z5201 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2409,Z5712,Z2409,Z2409⟩,⟨Z3618,(R Z7529 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z4846 u56 56) u120 120),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1751,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1751,Z1751⟩,⟨Z2666,(R (R Z5954 u4 4) u68 68),Z2666,Z2666⟩,Z3861⟩,⟨⟨Z940,(R Z4968 u14 14),Z940,Z940⟩,⟨Z1947,(R Z5432 u91 91),Z1947,Z1947⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6751 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨Z288,(R (R Z4412 u56 56) u120 120),Z288,Z288⟩,⟨Z1210,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1210,Z1210⟩,⟨(R u107 Z2226 107),Z5603,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3446,Z6929,Z3446,Z3446⟩⟩,⟨⟨Z479,(R (R (R Z4728 u56 56) u120 120) u127 127),Z479,Z479⟩,⟨Z1562,Z5228,Z1562,Z1562⟩,⟨(R u16 Z2463 16),(R (R Z5744 u56 56) u120 120),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3696,(R (R Z7648 u28 28) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z745 71),Z4887,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R (R Z5346 u90 90) u114 114),Z1792,Z1792⟩,⟨(R u117 Z2755 117),Z6055,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3883⟩,⟨⟨Z1044,(R (R Z4990 u14 14) u127 127),Z1044,Z1044⟩,⟨Z1977,(R Z5466 u91 91),Z1977,Z1977⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6795 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4274 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R Z5034 u14 14),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z5501 u91 91),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4534,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5141 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2262,Z5653,Z2262,Z2262⟩,⟨Z3533,(R Z7049 u108 108),Z3533,Z3533⟩⟩,⟨⟨Z550,Z4776,Z550,Z550⟩,⟨Z1650,(R Z5267 u127 127),Z1650,Z1650⟩,⟨Z2573,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2573,Z2573⟩,Z3759⟩,⟨⟨(R u65 Z840 65),(R (R Z4931 u14 14) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1839,Z1839⟩,⟨(R (R Z2848 u53 53) u56 56),Z6622,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R (R Z4039 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4320 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z5539 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R (R (R Z6852 u4 4) u68 68) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5692 u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3575,(R Z7491 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z632,(R (R (R Z4810 u56 56) u91 91) u120 120),Z632,Z632⟩,⟨Z1706,(R Z5298 u114 114),Z1706,Z1706⟩,⟨Z2644,(R Z5846 u127 127),Z2644,Z2644⟩,Z3823⟩,⟨⟨Z882,(R (R Z4952 u14 14) u91 91),Z882,Z882⟩,⟨(R u117 Z1900 117),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2951 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4364 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,(R (R Z5584 u56 56) u120 120),Z2149,Z2149⟩,⟨Z3385,(R (R Z6875 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1499 u125 125),(R (R Z5207 u90 90) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2428 107),Z5725,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z4860,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1760,(R Z5327 u90 90),Z1760,Z1760⟩,⟨Z2674,(R (R Z5974 u4 4) u68 68),Z2674,Z2674⟩,Z3866⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z4973 u14 14) u114 114),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1951,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1951,Z1951⟩,⟨Z3018,(R (R Z6756 u4 4) u68 68),Z3018,Z3018⟩,(R Z4163 u84 84)⟩⟩,⟨⟨⟨Z292,Z4430,Z292,Z292⟩,⟨(R Z1232 u120 120),(R Z5105 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2233 107),Z5610,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3472,(R Z6955 u108 108),Z3472,Z3472⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4735 u14 14) u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1582,Z5236,Z1582,Z1582⟩,⟨(R Z2475 u64 64),Z5761,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3712,(R (R Z7737 u28 28) u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4895 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1797,(R Z5355 u90 90),Z1797,Z1797⟩,⟨(R u117 Z2764 117),Z6162,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3895⟩,⟨⟨Z1054,(R (R Z5001 u14 14) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R Z5471 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3104,(R (R Z6800 u4 4) u68 68),Z3104,Z3104⟩,Z4215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28108 ok28108)
