import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33351 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424613) (lf 936842191316533274) (lf 155653)) (node (lf 11476967587) (lf 7379562415175108132908) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 1117012562409111638) (lf 58829979639883) (lf 58829979639883)) (node (lf 893029) (lf 138004279394374) (lf 893029) (lf 893029))) (node (node (lf 95118293082253) (lf 10469212171) (lf 936856485773213734) (lf 95118293082253)) (node (lf 1351139264859242508) (lf 1117004865827602484) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 1008921229187940496) (lf 134703328296968) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023543) (lf 114360349671432) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 105562176651328) (lf 8560289168072744091736) (lf 10182981046450943836164)) (node (lf 1531963) (lf 704566) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 1130511268676403222) (lf 14832853149) (lf 14832853149)) (node (lf 3416479) (lf 8781343810401557757964) (lf 3416479) (lf 3416479))) (node (node (lf 121506840682637) (lf 15301927012) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1026930672914841672) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 134704134406182) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 999900282278887444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3457393) (lf 882806692772347936) (lf 1204363)) (node (lf 29140078338053) (lf 94565114216492) (lf 29140078338053) (lf 29140078338053)) (node (lf 1495254455082893324) (lf 8486511200076538052698) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 13503516619794991923246) (lf 1103509466953613406) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 102263641554996) (lf 114361961480254) (lf 647199)) (node (lf 3154468903) (lf 1117012562409111604) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 1130485979237498892) (lf 52232775721031) (lf 52232775721031)) (node (lf 136905775456473) (lf 972881979022753800) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416458901) (lf 109960491778120) (lf 12416458901) (lf 12416458901)) (node (lf 12685107357) (lf 864793390150582330) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708908190) (lf 134700509741082) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162383) (lf 8191102043237306908684) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 774704904928591900) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 1035940071327039564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1130525563669954602) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 8560262109091584475156) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 114361558663204) (lf 10000375941)) (node (lf 1035923583015338118) (lf 125355869110316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 1117015860944126048) (lf 130305886822541) (lf 130305886822541)) (node (lf 974931) (lf 882786895388639240) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1105972) (lf 127557308973160) (lf 1695919)) (node (lf 12953444525) (lf 12482723894) (lf 12953444525) (lf 12953444525)) (node (lf 66526963769431) (lf 138002669076492) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056411) (lf 127557308317704) (lf 2056411) (lf 2056411))) (node (node (lf 85232590831888008332066826) (lf 123154362794068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 126456320278586) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490593) (lf 138002669240352) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162395) (lf 1044912086343794700) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293663) (lf 8043681221830785957916) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630151028807) (lf 8486529206778466173004) (lf 56630151028807) (lf 56630151028807)) (node (lf 860263) (lf 134704671424600) (lf 860263) (lf 860263)) (node (lf 3391821) (lf 747680006213517334) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 85770967105564) (lf 8560054953404329705510) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 1035933474257109044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 16846028917) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 999881586956746760) (lf 2023635) (lf 2023635))) (node (node (lf 5570256915) (lf 136348502523958) (lf 999906875724578884) (lf 5570256915)) (node (lf 102266595197074) (lf 112157300195382) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909905995) (lf 137998641971220) (lf 52232909905995) (lf 52232909905995)) (node (lf 1941693) (lf 936830095748923404) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236565) (lf 1138774) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248559295) (lf 125357211287616) (lf 17248559295) (lf 17248559295)) (node (lf 7181459523) (lf 134704134389796) (lf 7181459523) (lf 7181459523)) (node (lf 3408169) (lf 720657308937617428) (lf 3408169) (lf 3408169))) (node (node (lf 15100813469) (lf 125354795368476) (lf 15100813469) (lf 15100813469)) (node (lf 12101532535098123534404) (lf 1117012562409111636) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136355080093896) (lf 138001863196740) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391835) (lf 114359276191766) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 999900282681540634) (lf 286739)) (node (lf 12013854883) (lf 900814490588217388) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 123152416637014) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693613) (lf 1130525565817438282) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 837764098019508268) (lf 972868784883286054) (lf 112711552835717)) (node (lf 15906218155) (lf 123151745450036) (lf 15906218155) (lf 15906218155)) (node (lf 5704933443) (lf 138002265882632) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 104465953177608) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1035933476472012864) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 1026943867054456886) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826911) (lf 138002669158422) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7231844329804901122060) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 15436144742) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 119860189937736) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 1130525563401519142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391803) (lf 7969876226739257507860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3359091) (lf 882793492593016864) (lf 1597587)) (node (lf 94569074278532) (lf 1035922479141011500) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 125358956118106) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 666609712007053320) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187975) (lf 109955995041803) (lf 972885284000301124) (lf 1187975)) (node (lf 7449468967) (lf 1117015860944044084) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 747674511809495052) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303956185273) (lf 999906875724562440) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808402580) (lf 112159246417996) (lf 101165808402580) (lf 101165808402580)) (node (lf 864795044787617948) (lf 918836585679126586) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018337) (lf 1130525562596212762) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 864776894657511452) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 981896874993303628) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 138001461477438) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 936833394954944534) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 882795691616272420) (lf 13221666949)) (node (lf 2617548809) (lf 11543593004) (lf 2617548809) (lf 2617548809)) (node (lf 8707854107422429315212) (lf 9150621013826612281444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 972858889278226440) (lf 1007667) (lf 1007667))) (node (node (lf 2214731789) (lf 105557411676171) (lf 1071975470918910040) (lf 2214731789)) (node (lf 11678351504) (lf 1026926274868150326) (lf 11678351504) (lf 11678351504)) (node (lf 66526426865737) (lf 1130534357749841932) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105595) (lf 1071984262045827080) (lf 2105595) (lf 2105595))) (node (node (lf 102815008792731) (lf 136347495596043) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935485086) (lf 8265060184905422045248) (lf 105565935485086) (lf 105565935485086)) (node (lf 123709622460577) (lf 1103509462792863776) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 5903633724897170210836) (lf 3391773) (lf 3391773))) (node (node (lf 10625612834976808796176) (lf 112160655638556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 1035940071595622476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860261) (lf 134705745166440) (lf 860261) (lf 860261)) (node (lf 3375445) (lf 882806692101259286) (lf 3375445) (lf 3375445)))) (node (node (node (lf 614411) (lf 900805692213133323) (lf 101166210400294) (lf 614411)) (node (lf 102816082649251) (lf 109956934729780) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912858317001) (lf 137998641561608) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056371) (lf 882790193923571720) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1138742) (lf 1044949475913433156) (lf 14161191059)) (node (lf 1387172460461588500) (lf 119852807913526) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696389844703002650) (lf 1130525562193559572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249018049) (lf 8781316788803793485836) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305635340) (lf 14630469643) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559201) (lf 12885770304) (lf 12953559201) (lf 12953559201)) (node (lf 15369789603) (lf 1103509463061299236) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 936838892378947604) (lf 3244331) (lf 3244331))) (node (node (lf 15100813457) (lf 136349911810076) (lf 15100813457) (lf 15100813457)) (node (lf 128107132035269) (lf 1117015860944044116) (lf 128107132035269) (lf 128107132035269)) (node (lf 61030076801099) (lf 1130522266879852612) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539291) (lf 999913476552638486) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 972891879056801818) (lf 1138821)) (node (lf 8338730055520019054755) (lf 8265060173910305767468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 125351439925334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 138003206504536) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 1026915279751708683) (lf 999913477626380326) (lf 7527046280383705464964)) (node (lf 11611185293) (lf 136347495596084) (lf 11611185293) (lf 11611185293)) (node (lf 14698569875) (lf 138003205521416) (lf 14698569875) (lf 14698569875)) (node (lf 16645021926) (lf 13960151048) (lf 16645021926) (lf 16645021926))) (node (node (lf 84023517546408279781031942) (lf 918844280247222283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911211163) (lf 15033172022) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 1130491477735243802) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260681) (lf 6125057699778824273932) (lf 3260681) (lf 3260681))) (node (node (lf 8117414157133615890572) (lf 868359) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734143692867) (lf 123158724870216) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074085041039229124) (lf 1130534359494672422) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162431) (lf 114359141974036) (lf 3162431) (lf 3162431)))) (node (node (node (lf 872488965) (lf 3506547) (lf 1044923081460072480) (lf 872488965)) (node (lf 125355869642884) (lf 119858310889516) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713566560397) (lf 14630600794) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370664) (lf 101164465094664) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1302667) (lf 5771788299) (lf 118759604551750) (lf 1302667)) (node (lf 1564847) (lf 1117018059967332404) (lf 1564847) (lf 1564847)) (node (lf 103367511432038939215151174) (lf 134702523580428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445854497302812360888) (lf 122052099489800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 118759605141654) (lf 1026932871938015243) (lf 118759605141654) (lf 118759605141654)) (node (lf 35738356211759) (lf 12482953274) (lf 35738356211759) (lf 35738356211759)) (node (lf 193520556769312) (lf 1130496975696117792) (lf 193520556769312) (lf 193520556769312)) (node (lf 3227925) (lf 1071957875780075532) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 1008892084880850972) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649893058) (lf 112157300277324) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9076870068535266394278) (lf 16443179078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 720658408449245206) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 3506557) (lf 972867685371658276) (lf 188423)) (node (lf 162734700544036) (lf 5637586996) (lf 162734700544036) (lf 162734700544036)) (node (lf 6375989323) (lf 136354743648356) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 693636807732150280) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 9060384822) (lf 7969876249829001691198) (lf 14026940557)) (node (lf 1466419) (lf 981894675969933366) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498056) (lf 1130494775867523092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2105589) (lf 6051198665889813790732) (lf 2105589) (lf 2105589))) (node (node (lf 120409073885339) (lf 123154362794070) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028256) (lf 12885590080) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005191840) (lf 134702523777060) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178785) (lf 6125012668180596998164) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225552) (lf 1026906483659030556) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259987013) (lf 136353133035596) (lf 57729259987013) (lf 57729259987013)) (node (lf 860233) (lf 1130514569895690302) (lf 860233) (lf 860233)) (node (lf 3490133) (lf 1044936278686892054) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1663115) (lf 85767678558219) (lf 999900283486847014) (lf 1663115)) (node (lf 837764100167843978) (lf 109958276907060) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724066449) (lf 137999446966280) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056518695862450) (lf 882793492458504200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 102260353220619) (lf 127557308317766) (lf 12013756563)) (node (lf 34638307581975) (lf 136347495596086) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 1130488178931875862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 936831195260567564) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 15033491552) (lf 103914654638235) (lf 103914654638235)) (node (lf 17248559265) (lf 9150503904843137646664) (lf 17248559265) (lf 17248559265)) (node (lf 57731139264581) (lf 101166210834470) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457325) (lf 747678906701889556) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 11543150636) (lf 2617548835) (lf 2617548835)) (node (lf 118761216090308) (lf 1117018059967332436) (lf 118761216090308) (lf 118761216090308)) (node (lf 109412288176133265261609034) (lf 138002265882694) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342687) (lf 7010483408616565243930) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 747685503771656224) (lf 1138823)) (node (lf 29140078338083) (lf 9150503889449974857772) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982089117834) (lf 15435874390) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 127557308473448) (lf 7449960527) (lf 7449960527))) (node (node (lf 385041) (lf 1116987273641295883) (lf 8560262118987189125158) (lf 385041)) (node (lf 103915460010125) (lf 125351037157428) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544308436063486623764) (lf 138004279394312) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1693419988264583256) (lf 130854232637448) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14563860629) (lf 1008916274136809483) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150619963546) (lf 15435874358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025195679) (lf 134702523695130) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 16644104312) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 126457259802696) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 138000118366250) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3350935) (lf 8560199058696801173524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 936839992964333604) (lf 1409392645)) (node (lf 30239724199971) (lf 123156845821996) (lf 30239724199971) (lf 30239724199971)) (node (lf 114912724033677) (lf 9150612004428334268512) (lf 114912724033677) (lf 114912724033677)) (node (lf 958563) (lf 675621309442588680) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 136348502523956) (lf 999910180299456586) (lf 1433735)) (node (lf 16040452267) (lf 868404) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 134699570216972) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056315) (lf 972888576092618760) (lf 2056315) (lf 2056315))) (node (node (lf 50029725442067) (lf 1117004865827602443) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732417495893667069982) (lf 123157785346106) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 141302345490649) (lf 1130511269347491872) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227927) (lf 936856484028383244) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 10469425180) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 9150566957436944203852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1108016365720846502) (lf 13960151157) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 828752501456273430) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 9060401163) (lf 1044949473765949476) (lf 1368199)) (node (lf 58827026571307) (lf 125351036895284) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 137999045009434) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 82468069883912) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 125353386082358) (lf 999903577189695550) (lf 1204243)) (node (lf 3691405347) (lf 981896874993221686) (lf 3691405347) (lf 3691405347)) (node (lf 16711950553) (lf 1130507970007253012) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 7010429357724455305228) (lf 2007277) (lf 2007277))) (node (node (lf 8043618172539944263818) (lf 136348502523990) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421857) (lf 1008911876761583680) (lf 106115691421857) (lf 106115691421857)) (node (lf 1859683) (lf 1130511269615927332) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 936833394820726804) (lf 3211559) (lf 3211559))) (node (node (lf 123705863954589) (lf 1008892085552283676) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259986953) (lf 136347495612500) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1130525565012131902) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 936856484699471894) (lf 3178841) (lf 3178841)))) (node (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 936853187238281254) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 112155958018100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8265082710607389065360) (lf 16443179016) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958549) (lf 101166075904008) (lf 958549) (lf 958549))) (node (node (lf 46732801122323) (lf 102263910383674) (lf 1071971074080358474) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 125351037157430) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 1130496975025029142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 125353654567012) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1026930672914825288) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 1130511269750145062) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424565) (lf 8560036929110215540756) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 1035922479140749356) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 868436) (lf 50033081294923) (lf 50033081294923)) (node (lf 893035) (lf 138003205521478) (lf 893035) (lf 893035)) (node (lf 3490145) (lf 828753601236353050) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 882806692369694746) (lf 548869)) (node (lf 12013838499) (lf 864785693569187884) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 14630469718) (lf 58829979607107) (lf 58829979607107)) (node (lf 893005) (lf 138004682096710) (lf 893005) (lf 893005))) (node (node (lf 112710479126669) (lf 94561490010123) (lf 8191237165519779430438) (lf 112710479126669)) (node (lf 11611234469) (lf 13690830900) (lf 11611234469) (lf 11611234469)) (node (lf 1728595) (lf 138001863180296) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1044926379994693640) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 105562176667712) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115739) (lf 119853881704502) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 137998776188950) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 6272613637970259607564) (lf 3449251) (lf 3449251))) (node (node (lf 103914386137229) (lf 15301640203) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 109958277021768) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 138002669289510) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 8560145015501272629268) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3482023) (lf 101165807747104) (lf 1335435)) (node (lf 55528894341157) (lf 11543412780) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124496039062568972) (lf 1008926170412744794) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902862) (lf 1130531064717836382) (lf 16040902862) (lf 16040902862))) (node (node (lf 647215) (lf 102263909990452) (lf 107764488126532) (lf 647215)) (node (lf 4228243499) (lf 14630469684) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 1130488178260787212) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456441) (lf 107756837699592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563942549) (lf 1117002667811340360) (lf 14563942549) (lf 14563942549)) (node (lf 12953559213) (lf 105565599039546) (lf 12953559213) (lf 12953559213)) (node (lf 123160269275294) (lf 137999044624410) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211535) (lf 8560036924712169029644) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 85765531271196) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115943860034904068) (lf 112157300260940) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 1130531061228175402) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522881) (lf 8560289130689348747284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 972878685588357156) (lf 11074117765)) (node (lf 126455045701766) (lf 1035922479409578028) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898132676) (lf 15033253984) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 81368558239752) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 425995) (lf 130855843856494) (lf 7600842271574581133446)) (node (lf 12953428113) (lf 900825483422728246) (lf 12953428113) (lf 12953428113)) (node (lf 66526426882121) (lf 1103500665357533196) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 130855843250184) (lf 2056379) (lf 2056379))) (node (node (lf 85232590957989897477251082) (lf 125353386082388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583406) (lf 12483117114) (lf 105565935583406) (lf 105565935583406)) (node (lf 123709890961617) (lf 1103500666699710496) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195163) (lf 8191264172823892541452) (lf 3195163) (lf 3195163))) (node (node (lf 53328528777233) (lf 8486403079600620503068) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687899719) (lf 1026932872340865100) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274569) (lf 118759604838488) (lf 7047274569) (lf 7047274569)) (node (lf 3440973) (lf 936839992024809494) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106507) (lf 837755301926486044) (lf 8781415882289246978086) (lf 106507)) (node (lf 90068884532267569981440010) (lf 12885426228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 134699569741832) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 1044917583901540360) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 136347495350283) (lf 936859786321412164) (lf 10134659219)) (node (lf 1387172460461703204) (lf 1117004865827602486) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909905947) (lf 134704134258708) (lf 52232909905947) (lf 52232909905947)) (node (lf 1810621) (lf 7969660049559096819724) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 1117012562409111563) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 1035933474525855808) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459491) (lf 972867687720615972) (lf 7181459491) (lf 7181459491)) (node (lf 3457321) (lf 7453205263087864905748) (lf 3457321) (lf 3457321))) (node (node (lf 106113677893777) (lf 1035913683316555804) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101532535098123534344) (lf 14630469716) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136355080077512) (lf 134704134651972) (lf 136355080077512) (lf 136355080077512)) (node (lf 3440987) (lf 999881586957139990) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 882790194058133530) (lf 548883)) (node (lf 15235080355) (lf 109962706092076) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 1117015860944044118) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315497005) (lf 1130534361910591562) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 900814492534374444) (lf 1044926379994955814) (lf 112711552966797)) (node (lf 95119232770189) (lf 125351037141044) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933395) (lf 16443375624) (lf 5704933395) (lf 5704933395)) (node (lf 7986798647) (lf 107764488110088) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856606773254) (lf 12886007872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559979) (lf 1035951066443415606) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 1130525562327777302) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 720652910891106316) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 15435874315) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1017928978064244931) (lf 8486511190180933402696) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307766132933) (lf 1044926381270302758) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473723) (lf 8191237155624174780436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3391859) (lf 936856485370560544) (lf 1597603)) (node (lf 125355869642914) (lf 11543429164) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724082829) (lf 1035947768177016922) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 675616911396012040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 9060384820) (lf 999906881764573252) (lf 1302673)) (node (lf 7449600047) (lf 15033172020) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 747674512212148236) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956054201) (lf 1044942872669356040) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118757994446996) (lf 112155958018059) (lf 118757994446996) (lf 118757994446996)) (node (lf 1564735) (lf 102261695610938) (lf 1564735) (lf 1564735)) (node (lf 193520556818520) (lf 1130534358689366042) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326223) (lf 101164465569804) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 900805692213346332) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 1008918473160179788) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 107764488511556) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 8191048005539336503318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7453367401470543560740) (lf 13221798021)) (node (lf 7046750245) (lf 136350985551916) (lf 7046750245) (lf 7046750245)) (node (lf 8707854109071898083468) (lf 126459138850916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 999880487445102600) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 109960223064118) (lf 1044957171689521246) (lf 2214731785)) (node (lf 105564794618000) (lf 105560230330422) (lf 105564794618000) (lf 105564794618000)) (node (lf 66526963769417) (lf 1130485979774369812) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056429) (lf 5534689831825006821388) (lf 2056429) (lf 2056429))) (node (node (lf 120407194837147) (lf 1106004) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844126878) (lf 8486421113790339317824) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345375905) (lf 1130534359092019232) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440925) (lf 7231799298206673846292) (lf 3440925) (lf 3440925))) (node (node (lf 10625756950164884652048) (lf 85767679016988) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 126457528238156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032805) (lf 138004682702958) (lf 8121032805) (lf 8121032805)) (node (lf 3391829) (lf 101165136658454) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155211) (lf 918820090991050763) (lf 909828290939273254) (lf 1155211)) (node (lf 6862972516324592599178) (lf 1008916274136809524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 134700240912392) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 84667093172232) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 864793392096739386) (lf 8191327254005001420868) (lf 10403111059)) (node (lf 34638307680295) (lf 125351037141046) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696388194831515674) (lf 1103509461987557396) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248821441) (lf 5682272791614206427148) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 14630871130) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953526433) (lf 136352327729216) (lf 12953526433) (lf 12953526433)) (node (lf 15504007363) (lf 1130534359360454692) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 7969732111551181389844) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 918828887084269612) (lf 15101075617) (lf 15101075617)) (node (lf 128107668906181) (lf 15033172052) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030076801067) (lf 1130525565414785092) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211615) (lf 1044949472826425366) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 738678304516898848) (lf 1204357)) (node (lf 1351717) (lf 8412634126500250615852) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1117018059967332438) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307430383788) (lf 138003609157726) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046286980976582794) (lf 1035922481355735084) (lf 1044949473900167206) (lf 7527046286980976582794)) (node (lf 15906218149) (lf 688180) (lf 15906218149) (lf 15906218149)) (node (lf 119860928987282) (lf 134705073340424) (lf 119860928987282) (lf 119860928987282)) (node (lf 2039929) (lf 118759604551688) (lf 2039929) (lf 2039929))) (node (node (lf 86871553228934) (lf 109960223162440) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 1035953265466703926) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393488019486) (lf 1130493676758532122) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326217) (lf 936838891842076684) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 1106026) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 9150611991234194735176) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229092) (lf 138001058709546) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244351) (lf 972858889278636052) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 972891879459455008) (lf 1409359877)) (node (lf 3691307043) (lf 8412724198492798189612) (lf 3691307043) (lf 3691307043)) (node (lf 130305886871693) (lf 136354072559706) (lf 130305886871693) (lf 130305886871693)) (node (lf 24696963180) (lf 76970511663112) (lf 24696963180) (lf 24696963180))) (node (node (lf 1433739) (lf 119855827861556) (lf 122058139484230) (lf 1433739)) (node (lf 1958063) (lf 15301640244) (lf 1958063) (lf 1958063)) (node (lf 103367511432038939215151126) (lf 138001058463756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 127550328717320) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118759605141652) (lf 112157300195335) (lf 118759605141652) (lf 118759605141652)) (node (lf 34638576148527) (lf 981886980462428218) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 138001058627616) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277077) (lf 8191210129628363997196) (lf 3277077) (lf 3277077))) (node (node (lf 12819095707) (lf 1026906483658768412) (lf 12819095707) (lf 12819095707)) (node (lf 918844288368394372) (lf 13690912844) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1071984270166999206) (lf 12349038662) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342663) (lf 936836693489877014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 319495) (lf 3539325) (lf 1044925280483328036) (lf 319495)) (node (lf 162734700527624) (lf 5771804724) (lf 162734700527624) (lf 162734700527624)) (node (lf 7449731147) (lf 15435907174) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 720658405899026440) (lf 2023669) (lf 2023669))) (node (node (lf 1319057) (lf 9060401206) (lf 8191237178713918963774) (lf 1319057)) (node (lf 3691421747) (lf 1035937872303685686) (lf 3691421747) (lf 3691421747)) (node (lf 12691900407449987481672) (lf 1130496974890811412) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 2105581) (lf 6124985642184786214924) (lf 2105581) (lf 2105581))) (node (node (lf 120409073868947) (lf 123151745466379) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028256) (lf 1116998268757917760) (lf 175926223028256) (lf 175926223028256)) (node (lf 9445746397716005126304) (lf 101166076616740) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3211553) (lf 6272586620770541846548) (lf 3211553) (lf 3211553))) (node (node (lf 10625756967207516209168) (lf 10469687324) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 40136939708425) (lf 123151745466452) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032777) (lf 134704134602814) (lf 8121032777) (lf 8121032777)) (node (lf 3539285) (lf 855766397270605846) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155085) (lf 1008892084880637963) (lf 1044936279760633894) (lf 1155085)) (node (lf 837765199679471754) (lf 1117002666804314164) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085556881) (lf 137999715434504) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 87965628104712) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 102263910219834) (lf 999917870841004102) (lf 14161240211)) (node (lf 65425170161703) (lf 688182) (lf 65425170161703) (lf 65425170161703)) (node (lf 120410684874907) (lf 1130491477466808342) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 8559964867118130970636) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 15033171979) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595545760) (lf 112163608428616) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 59930162520133) (lf 138001058676774) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522861) (lf 936839991890591764) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 900814488306368556) (lf 2885984291) (lf 2885984291)) (node (lf 127557309112516) (lf 15301640276) (lf 127557309112516) (lf 127557309112516)) (node (lf 109412288176133265261609002) (lf 16443375686) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375457) (lf 720660607472500762) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 936839992695898144) (lf 1204359)) (node (lf 3557138469) (lf 112161729380396) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 136347495776342) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 138004682899566) (lf 7449927727) (lf 7449927727))) (node (node (lf 647185) (lf 11543085067) (lf 8560289140584953397286) (lf 647185)) (node (lf 130303739076749) (lf 136347495612468) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974708232082422267924) (lf 138004682096648) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988130267224) (lf 882809985133166600) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12416458903) (lf 1026930675263766600) (lf 12416458903) (lf 12416458903)) (node (lf 9224218816401005428890) (lf 868406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269373646) (lf 138001058578458) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260685) (lf 747674508655378444) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 16643981323) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 13422641224) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1130514568553513002) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 972891878654148628) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 855785095276511268) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301325) (lf 125359358771296) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 720657306387382280) (lf 958547) (lf 958547))) (node (node (lf 1695879) (lf 136347495333899) (lf 1044946176573243466) (lf 1695879)) (node (lf 12819226791) (lf 16643981364) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 76974068908044) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007723) (lf 1044946171204288520) (lf 1007723) (lf 1007723))) (node (node (lf 50031738724379) (lf 13690830859) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 1026922976736215098) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025179297) (lf 137999447277600) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277079) (lf 8560172032700990390284) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 102265050841116) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878649892996) (lf 119860458373196) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 16443375800) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 936838892513165334) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899020805) (lf 774704900767711243) (lf 8191327236412815376420) (lf 4899020805)) (node (lf 58827831877675) (lf 7113982004) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 137999850315814) (lf 14027448523) (lf 14027448523)) (node (lf 2007219) (lf 909809593067159560) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 126452897726518) (lf 972891881472720958) (lf 1543675923)) (node (lf 3691405331) (lf 1008918473160097846) (lf 3691405331) (lf 3691405331)) (node (lf 16711885001) (lf 1103489670777962516) (lf 16711885001) (lf 16711885001)) (node (lf 2007261) (lf 7231790286609372577804) (lf 2007261) (lf 2007261))) (node (node (lf 8043618171440365453450) (lf 136347495612427) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575609) (lf 9150593972437638709312) (lf 12953575609) (lf 12953575609)) (node (lf 6913040483) (lf 134701180829732) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 8559982885914686996500) (lf 3227943) (lf 3227943))) (node (node (lf 12953329823) (lf 9150593952646429409308) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 704596) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 1130531062570352702) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227993) (lf 7969876227838769135638) (lf 3227993) (lf 3227993)))) (node (node (node (lf 81000834017446539126980612) (lf 1116978478555529244) (lf 7969849215037097885734) (lf 81000834017446539126980612)) (node (lf 1351139264859291684) (lf 1026932871938015284) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 941365585509941392) (lf 12349038600) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958517) (lf 114360215437320) (lf 958517) (lf 958517))) (node (node (lf 46732801187861) (lf 12483354682) (lf 999917878491463768) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 126450683002934) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224362949183415074970) (lf 138001058545686) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260675) (lf 693631313126834188) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 1117018060974129252) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 109958277005384) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 134701315047462) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 936842190913880084) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 94565113970732) (lf 3422871587) (lf 3422871587)) (node (lf 50032947060803) (lf 16643981396) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742821) (lf 134705073340486) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 747682205236772890) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3506533) (lf 101165405093914) (lf 155659)) (node (lf 15235063971) (lf 900814489246040108) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 1026943867054456918) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 892973) (lf 138002669584458) (lf 892973) (lf 892973))) (node (node (lf 95118293049477) (lf 94561624227851) (lf 8560172046994641551398) (lf 95118293049477)) (node (lf 12684992683) (lf 5772050484) (lf 12684992683) (lf 12684992683)) (node (lf 5839167571) (lf 16442245128) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1071947978161569800) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312389) (lf 981890280943468608) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 1117012562409111606) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1130514567211335702) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 828750301761896460) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 126453166194790) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 1117002666804428872) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 1130522264866586662) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424567) (lf 882786895523250196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3506545) (lf 999900283084193824) (lf 1597579)) (node (lf 125905692565667) (lf 1008900880974135340) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082885) (lf 123159932829786) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 1130534363252768862) (lf 16040902830) (lf 16040902830))) (node (node (lf 81605370723245044590002182) (lf 105562176487476) (lf 909834889216999492) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1026943867054456884) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 909834881834975240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14564139157) (lf 13422878792) (lf 14564139157) (lf 14564139157)) (node (lf 12953559197) (lf 8486403096093294919738) (lf 12953559197) (lf 12953559197)) (node (lf 122610177917086) (lf 1130514567479771162) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244303) (lf 7453250294686092181516) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 85767544537116) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 1117004865827668044) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 1130534359763107882) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 5903651740395191353366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 999900283352629284) (lf 13221601413)) (node (lf 126455515504774) (lf 126455380754476) (lf 126455515504774) (lf 126455515504774)) (node (lf 8117504253868195217548) (lf 136354475212896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007715) (lf 909808493555515400) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 102263909990454) (lf 999917876880851032) (lf 1187857)) (node (lf 105564794618000) (lf 918839882200645686) (lf 105564794618000) (lf 105564794618000)) (node (lf 53332287332425) (lf 1130525561656688652) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007725) (lf 999917870841004040) (lf 1007725) (lf 1007725))) (node (node (lf 85232590957989897410068490) (lf 126452897726548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583390) (lf 136351925076026) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709890896033) (lf 1103503965234642976) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 1044949472155336716) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 900805694495195164) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 9150611993433217990732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032805) (lf 138003206307928) (lf 8121032805) (lf 8121032805)) (node (lf 3457357) (lf 7969741119849947774998) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 864776899422322716) (lf 855785095410728998) (lf 221195)) (node (lf 102816082665643) (lf 918844280247222324) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 137998104625160) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 720660604922314760) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 136348770959414) (lf 972891881875374148) (lf 10403094675)) (node (lf 1387172460461703188) (lf 13690830902) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909840411) (lf 114359142408212) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445858999802391134396) (lf 8191020978444014092300) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 15944730714125) (lf 14630469639) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559225) (lf 126456722931776) (lf 12953559225) (lf 12953559225)) (node (lf 15504023779) (lf 1103503965503078436) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 936836693355659284) (lf 3162411) (lf 3162411))) (node (node (lf 123705863938193) (lf 126454307012636) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101532535098123517960) (lf 1026943867054456916) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 61030211084363) (lf 114362363633732) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473755) (lf 936859783234404374) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 936856484967907354) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 918828887621337132) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 15033172054) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 134704671621208) (lf 15906676941) (lf 15906676941))) (node (node (lf 6346382602072256233604) (lf 94563637493771) (lf 936859784308146214) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 126450682986548) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 16846028808) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 12348604424) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777031044682629126) (lf 12885426187) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105016045559963) (lf 123152416636982) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938767) (lf 1130531059885998102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 7453205258689818394636) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 15436177510) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1008916274808094792) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1130531060959739942) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506491) (lf 8560172037099036901396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 8560172043696106668064) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 981879283881033772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849541) (lf 126458467762266) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407076245678) (lf 693631310173929480) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 5637570571) (lf 111063023042630) (lf 1433745)) (node (lf 1433771) (lf 1035953265466703924) (lf 1433771) (lf 1433771)) (node (lf 65427317907527) (lf 1130494775330652172) (lf 65427317907527) (lf 65427317907527)) (node (lf 136904835801273) (lf 13959217160) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 972878685320429716) (lf 1008918473160097803) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 35738356244535) (lf 12482936890) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315872) (lf 1130493677161185312) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178773) (lf 114361558466572) (lf 3178773) (lf 3178773))) (node (node (lf 12819112095) (lf 918820090991263772) (lf 12819112095) (lf 12819112095)) (node (lf 125907571875973) (lf 1026932871938097228) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805324288167) (lf 134703329247300) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211591) (lf 7010483406417541988374) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8560172045895129923620) (lf 1105927)) (node (lf 7046750217) (lf 109955995058228) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 1117018059967381604) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1044916484389896200) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 112155286749191) (lf 1071984267011932264) (lf 10805715085)) (node (lf 12886327440) (lf 12885426230) (lf 12886327440) (lf 12886327440)) (node (lf 12691792317210438565960) (lf 1130488178797658132) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056413) (lf 5682263784414951669772) (lf 2056413) (lf 2056413))) (node (node (lf 102814874558611) (lf 688139) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 9445746397716005191888) (lf 1130494776941264932) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 675621312663830548) (lf 3490077) (lf 3490077))) (node (node (lf 10625756967207516225564) (lf 1026906483659014172) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1646665) (lf 1117004865827848268) (lf 1646665) (lf 1646665)) (node (lf 8121032777) (lf 1130511271360757822) (lf 8121032777) (lf 8121032777)) (node (lf 3424597) (lf 114361558548502) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1269899) (lf 85770967351324) (lf 114361558679590) (lf 1269899)) (node (lf 783720904639398026) (lf 1026930672914726964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 137998775795720) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859763) (lf 972862187813158920) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 900822184887795723) (lf 118761215164486) (lf 12013723795)) (node (lf 34638307680279) (lf 126450682986550) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733439131) (lf 1130531059751780372) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303889002688) (lf 5903633720499123699724) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397525) (lf 1035951068658057312) (lf 88521223397525) (lf 88521223397525)) (node (lf 17248559289) (lf 8486421118188385828936) (lf 17248559289) (lf 17248559289)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 8191093040436098662420) (lf 3391789) (lf 3391789))) (node (node (lf 8265006124671624773776) (lf 94565113954348) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668971721) (lf 1035953265466703956) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076604459) (lf 1103509465208782916) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 6125039693076896153626) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 936838893184253984) (lf 1335429)) (node (lf 3557072931) (lf 8486421102795223040044) (lf 3557072931) (lf 3557072931)) (node (lf 981897982156300426) (lf 15301640278) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 127557308424296) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 94565113888779) (lf 1071971071664439334) (lf 7527046286980775231620)) (node (lf 12684992653) (lf 119852807929908) (lf 12684992653) (lf 12684992653)) (node (lf 48933972254741) (lf 138003608223752) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 122058139484168) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805764245) (lf 109960223178824) (lf 10805764245) (lf 10805764245)) (node (lf 9224227824150620029098) (lf 125351439925302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913148743045081579550) (lf 1130494776270176282) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178765) (lf 8560027917512914272268) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 868363) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 125357748158536) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 1130507971483648042) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277119) (lf 999880487445512212) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 1044949473497514016) (lf 2483101701)) (node (lf 3691372583) (lf 8486511174787770613804) (lf 3691372583) (lf 3691372583)) (node (lf 121510062301381) (lf 8486529217773582450784) (lf 121510062301381) (lf 121510062301381)) (node (lf 24696963176) (lf 114358604627976) (lf 24696963176) (lf 24696963176))) (node (node (lf 1695883) (lf 125351036878859) (lf 127555697705030) (lf 1695883)) (node (lf 11745452199) (lf 15435874356) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 1130507969470382092) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9187586568371679461560) (lf 130849266253832) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269787) (lf 112157300195339) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 119859250413626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212113) (lf 1130507970812559392) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162391) (lf 882782497476739084) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1035913683047727132) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 8486484170782192386124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108013067185963174) (lf 16845832262) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457353) (lf 8191075027137100775446) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 3383707) (lf 972891879727890468) (lf 581639)) (node (lf 1400875) (lf 119852807667764) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 136354877866086) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 101165136265224) (lf 2056437) (lf 2056437))) (node (node (lf 14027071633) (lf 5771804683) (lf 114361960546366) (lf 14027071633)) (node (lf 3959857203) (lf 109958276907062) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 134702523645972) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105565) (lf 6272559594774731063308) (lf 2105565) (lf 2105565))) (node (node (lf 6862900449933387776138) (lf 126452897726550) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475368992) (lf 12885606464) (lf 21475368992) (lf 21475368992)) (node (lf 9445746397715736690848) (lf 138001058660388) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244321) (lf 7010456383720266088468) (lf 3244321) (lf 3244321))) (node (node (lf 10805829789) (lf 119857237147676) (lf 10805829789) (lf 10805829789)) (node (lf 57730333745223) (lf 125351037157460) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835916005) (lf 138002669486142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359063) (lf 7969849206241004863510) (lf 3359063) (lf 3359063)))) (node (node (node (lf 42334217805837) (lf 1026906483658555403) (lf 1071957877524906022) (lf 42334217805837)) (node (lf 1417261) (lf 13422362676) (lf 1417261) (lf 1417261)) (node (lf 123709085524113) (lf 137999849668616) (lf 123709085524113) (lf 123709085524113)) (node (lf 991349) (lf 114359946969096) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 1008908580441292858) (lf 1044953867785797702) (lf 7748434236364146507923)) (node (lf 65425170161687) (lf 119852807929910) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029675210) (lf 1130493676490096662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 6125012663782550487052) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 15033524320) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 109956934828104) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 1130507971215212582) (lf 55531981545509) (lf 55531981545509)) (node (lf 3375413) (lf 7969741118750436147220) (lf 3375413) (lf 3375413))) (node (node (lf 3422855203) (lf 918828887084285996) (lf 3422855203) (lf 3422855203)) (node (lf 127557846040777) (lf 15435874388) (lf 127557846040777) (lf 127557846040777)) (node (lf 109412288167125515646877738) (lf 16846028870) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 7231862351899992031258) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 8560036935707285307424) (lf 1335431)) (node (lf 6778363941) (lf 981879282807242796) (lf 6778363941) (lf 6778363941)) (node (lf 42336231399437) (lf 868438) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 1130525566756962392) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 385035) (lf 9060139060) (lf 114361558712362) (lf 385035)) (node (lf 8707709974640019669132) (lf 704564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12544308434414017740820) (lf 1103463281961631756) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956300009) (lf 104458302767112) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14563942551) (lf 1035937874518523976) (lf 14563942551) (lf 14563942551)) (node (lf 12953559227) (lf 16643981366) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708908190) (lf 1130507970409906202) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293453) (lf 7453232280287582666764) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 16644137080) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 136352864600136) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 138002669322282) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 1044949472692207636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 882806693040783396) (lf 4630618117)) (node (lf 127005338427555) (lf 1026915280154820652) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 1035951066711900256) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 747678904554258440) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 136348770959412) (lf 118761215950936) (lf 1433759)) (node (lf 16040452263) (lf 1026922976333217846) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 137998105100300) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007707) (lf 118761215164424) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707987) (lf 9060401236) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 125356808634426) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490641) (lf 1130514567882424352) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293463) (lf 114358605103116) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843104918) (lf 8486367050803601473564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 47833655337027) (lf 1008918473831350348) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047274597) (lf 13960151163) (lf 7047274597) (lf 7047274597)) (node (lf 3260747) (lf 828753600967917590) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4899086345) (lf 85770967089180) (lf 828755801064947750) (lf 4899086345)) (node (lf 90067113590792198824411146) (lf 442420) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 138000118751274) (lf 14966989007) (lf 14966989007)) (node (lf 2056439) (lf 114359275798536) (lf 2056439) (lf 2056439))) (node (node (lf 1812111379) (lf 126453166161974) (lf 8191327250706466537534) (lf 1812111379)) (node (lf 12550824099) (lf 1026932871938015286) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007624) (lf 1130511268542185492) (lf 136354476007624) (lf 136354476007624)) (node (lf 2007229) (lf 666609715362562060) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539877081226) (lf 1106006) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197744825) (lf 123158187999296) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 137999715713060) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 6272613642368306118676) (lf 3260711) (lf 3260711))) (node (node (lf 10805813393) (lf 123155772080156) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 1008926169741606996) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080093924) (lf 1130534361105285182) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277145) (lf 8191237156723686408214) (lf 3277145) (lf 3277145)))) (node (node (node (lf 81000834017453136398098442) (lf 1116978477548142603) (lf 8560145025396877279270) (lf 81000834017453136398098442)) (node (lf 1351139264859291660) (lf 1035940071326974004) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1008921229322190992) (lf 16845832200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040053) (lf 101166210138120) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122309) (lf 12482723851) (lf 1044953874765250648) (lf 46732801122309)) (node (lf 16711688377) (lf 7114244150) (lf 16711688377) (lf 16711688377)) (node (lf 15101305051) (lf 1130507970141470742) (lf 15101305051) (lf 15101305051)) (node (lf 3293443) (lf 7453178237092054122508) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 1117018061242564708) (lf 88521223348365) (lf 88521223348365)) (node (lf 5570617411) (lf 1117002666804412488) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280612) (lf 137999849930790) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506485) (lf 101165002440724) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 11543167020) (lf 6644097059) (lf 6644097059)) (node (lf 58829040083011) (lf 1008926169741606998) (lf 58829040083011) (lf 58829040083011)) (node (lf 7315742797) (lf 138003608223814) (lf 7315742797) (lf 7315742797)) (node (lf 3539297) (lf 936839992293244954) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 286731) (lf 3539301) (lf 114361558581274) (lf 286731)) (node (lf 11476983971) (lf 8486403088396713525292) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 1035951066443415638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 1103500669518282826) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 837764092583575563) (lf 114360349933606) (lf 112710479093893)) (node (lf 11611234445) (lf 119852807913524) (lf 11611234445) (lf 11611234445)) (node (lf 6107603027) (lf 16844898312) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 101166478606344) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771907383428) (lf 1026926277217255488) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 14630469686) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832738461) (lf 134704134275094) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 1117019160754192486) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 13422477384) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 1103503965637296166) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359035) (lf 936856484565254164) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3539313) (lf 855771894828744736) (lf 1335443)) (node (lf 125905692565637) (lf 1026915279752052780) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301387) (lf 1026940568922259546) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407076245678) (lf 1103512766159634536) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 109960223064116) (lf 114362364133444) (lf 1187979)) (node (lf 4228243495) (lf 123152416636980) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 1130493675819008012) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956185305) (lf 114362363183112) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14564139169) (lf 13422362635) (lf 14564139169) (lf 14564139169)) (node (lf 12684992669) (lf 109963645616186) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 138002669191194) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8191120057635816423436) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 10469408796) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 13690896460) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 134702926594110) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178821) (lf 6125012669280108625942) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 1044936279626416164) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1116987273641803820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 1035953265735155812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1007699) (lf 114359141564424) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 105562176487478) (lf 1044953873154637912) (lf 1140957193)) (node (lf 12886327468) (lf 1008911876090232886) (lf 12886327468) (lf 12886327468)) (node (lf 66526963769429) (lf 1103509461450686476) (lf 66526963769429) (lf 66526963769429)) (node (lf 208915397509228) (lf 1044957166320730120) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 87421711769747) (lf 136348502523988) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144299262110) (lf 900825484228100160) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345441489) (lf 1130525562998865952) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277083) (lf 5682272796012252938260) (lf 3277083) (lf 3277083))) (node (node (lf 53330676293649) (lf 109961632350236) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 125358016593996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258185) (lf 138003608961118) (lf 7047258185) (lf 7047258185)) (node (lf 3490125) (lf 8560036930209727168534) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 900805696441352220) (lf 882806693175001126) (lf 352267)) (node (lf 102815948431523) (lf 109956800512052) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978771065200842) (lf 134700106678280) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056403) (lf 101165404733448) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1105974) (lf 999913479639646276) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 5772050486) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844703002698) (lf 138002669142036) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249018081) (lf 8559955859918876213260) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 14630838362) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 1116998268758081600) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 1130525563267301412) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 8560009907512451268628) (lf 3195179) (lf 3195179))) (node (node (lf 123708011454621) (lf 10469851164) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 123152416637012) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030211084331) (lf 1103500669115629636) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490139) (lf 972891878788366358) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 972862187813519386) (lf 1106053)) (node (lf 15235113123) (lf 8043699245025388494892) (lf 15235113123) (lf 15235113123)) (node (lf 120410416439491) (lf 1035953265466703958) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 118761215451224) (lf 15906676909) (lf 15906676909))) (node (node (lf 7526974222789667537028) (lf 981879282806915083) (lf 972891879862108198) (lf 7526974222789667537028)) (node (lf 12684992677) (lf 7114227764) (lf 12684992677) (lf 12684992677)) (node (lf 14698569923) (lf 134704670638088) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 111063023042568) (lf 16712130791) (lf 16712130791))) (node (node (lf 10256777044239291965446) (lf 918844284206678088) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911276715) (lf 1117015860944044086) (lf 105015911276715) (lf 105015911276715)) (node (lf 105784551419033653416149022) (lf 1130534358420930582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227913) (lf 8560009903114404757516) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 136348770959466) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336097181763) (lf 9150593976835685220424) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307497435301) (lf 1071947978631921702) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522875) (lf 909808493555925012) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3473779) (lf 114359947280416) (lf 1089541)) (node (lf 125355399856260) (lf 9150566939844758159404) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871749) (lf 1117012562409242714) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522370664) (lf 720652908340805640) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1695889) (lf 9060401204) (lf 13960151110) (lf 1695889)) (node (lf 1433767) (lf 125351439925300) (lf 1433767) (lf 1433767)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445854497302812360920) (lf 118753161953288) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 118759605059732) (lf 1026932874287022156) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356244527) (lf 102261695627322) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818464) (lf 1130494776672829472) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195157) (lf 999900281742016524) (lf 3195157) (lf 3195157))) (node (node (lf 14966595743) (lf 981870486713974812) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 1035940071327055948) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365787996386) (lf 107764488560708) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3227975) (lf 7231844335302459260950) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 3473789) (lf 114360215715876) (lf 73735)) (node (lf 7046733833) (lf 112155286749236) (lf 7046733833) (lf 7046733833)) (node (lf 5302214727) (lf 15301689444) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1071938082556772360) (lf 679987) (lf 679987))) (node (node (lf 1187981) (lf 112155286749195) (lf 882809985267433534) (lf 1187981)) (node (lf 12886311056) (lf 109956800512054) (lf 12886311056) (lf 12886311056)) (node (lf 12691900403601495457864) (lf 1130491477332590612) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2056381) (lf 5903624713299868942348) (lf 2056381) (lf 2056381))) (node (node (lf 120407060603027) (lf 119855827861590) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475369022) (lf 1116998268757901376) (lf 21475369022) (lf 21475369022)) (node (lf 8302034753247350751392) (lf 1130496975964553252) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522845) (lf 936831195797438484) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919820304) (lf 10469670940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964805) (lf 13691076684) (lf 48933166964805) (lf 48933166964805)) (node (lf 991337) (lf 138001460543550) (lf 991337) (lf 991337)) (node (lf 3473749) (lf 999900282413105174) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1400971) (lf 85770967367708) (lf 972878685722574886) (lf 1400971)) (node (lf 837765199746654346) (lf 1035937872303685684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085556937) (lf 137999044263944) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 101165807435784) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 102260219002891) (lf 122059750096966) (lf 14161207443)) (node (lf 30239992635415) (lf 7114227766) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 1130534358286712852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 7231799293808627335180) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1117015861950873696) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197695649) (lf 918844282260521032) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 828753600833699860) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 1116987273641361452) (lf 1335331) (lf 1335331)) (node (lf 1044953874766045380) (lf 125351439925332) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 58830516477995) (lf 1130531062973005892) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 6272613645666841002010) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 828753601639006240) (lf 1597573)) (node (lf 6778298403) (lf 918828889097732140) (lf 6778298403) (lf 6778298403)) (node (lf 981896882577490058) (lf 126450951569494) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960551) (lf 134705745363048) (lf 7449960551) (lf 7449960551))) (node (node (lf 253969) (lf 1116987274648551468) (lf 8191327237512327004198) (lf 253969)) (node (lf 15906218125) (lf 123151745466420) (lf 15906218125) (lf 15906218125)) (node (lf 12544308436063486623812) (lf 134705744510984) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1693419988264583272) (lf 127555697704968) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12416376981) (lf 1008916276754251848) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 15301640246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195727) (lf 1130496975293464602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195149) (lf 828753600296828940) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 1138794) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 1035937872572366920) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1130511270018580522) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309887) (lf 936859783100186644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 828753601907441700) (lf 4630585349)) (node (lf 6912663591) (lf 1008900881645305900) (lf 6912663591) (lf 6912663591)) (node (lf 130306155323589) (lf 1026943867457142880) (lf 130306155323589) (lf 130306155323589)) (node (lf 24696946792) (lf 972854491231649800) (lf 24696946792) (lf 24696946792))) (node (node (lf 1302663) (lf 126453166161972) (lf 130854232637510) (lf 1302663)) (node (lf 12819226795) (lf 136347495776308) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1130511268005314572) (lf 1777753) (lf 1777753)) (node (lf 9445854496202495295672) (lf 114362765885448) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 32437539397651) (lf 112159515033676) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732417495893935505438) (lf 1008908578226700346) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025179345) (lf 1103489671583268896) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 7453367388276404027404) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 85769020948508) (lf 12819095703) (lf 12819095703)) (node (lf 1026930679425286276) (lf 981896876067078220) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365787996326) (lf 138002266783818) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3162443) (lf 8560009908611962896406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 85770966892555) (lf 999913477492162596) (lf 1237127)) (node (lf 32438747504683) (lf 123151745204276) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 16643981418) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 882787994900283400) (lf 2007267) (lf 2007267))) (node (node (lf 1712273) (lf 123154362794038) (lf 972881979022819390) (lf 1712273)) (node (lf 3959873587) (lf 13422362678) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 138001058529300) (lf 15101272265) (lf 15101272265)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533))) (node (node (lf 8043492070650799079562) (lf 9329000534) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 119859653066816) (lf 106115691421881) (lf 106115691421881)) (node (lf 9445746396616225063072) (lf 1130507971080994852) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277089) (lf 693635711173345300) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 8412724189696705167388) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 7114244180) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608659657) (lf 1130522266477199422) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424599) (lf 8191210135125922136086) (lf 3424599) (lf 3424599)))) (node (node (node (lf 80999653353768227677749252) (lf 85769020735499) (lf 855775193363628070) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 112155823800372) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322191048) (lf 138000118136840) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958565) (lf 1044923081459761160) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 1026922976333217803) (lf 972891882278027338) (lf 1220629)) (node (lf 65424633159703) (lf 123151745466422) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675162) (lf 1130494776001740822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 6272586616372495335436) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 125351439925259) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 1008916274136907848) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1103489671985922086) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391797) (lf 8191102047635353419796) (lf 3391797) (lf 3391797))) (node (node (lf 6644080675) (lf 1026915279751790636) (lf 6644080675) (lf 6644080675)) (node (lf 1663051) (lf 136347495776340) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 134704670638150) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 738675005982015514) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 765699902281170976) (lf 1597575)) (node (lf 6778429477) (lf 1035922479140995116) (lf 6778429477) (lf 6778429477)) (node (lf 1495254455082893380) (lf 16643981398) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 61030076833839) (lf 1103509466550960216) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 385031) (lf 9328574516) (lf 1044936280029069354) (lf 385031)) (node (lf 1433647) (lf 119853881704500) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 1130484879725854732) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141303956299993) (lf 114361960480776) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14564139159) (lf 1035937874786959432) (lf 14564139159) (lf 14564139159)) (node (lf 12685107373) (lf 8486367067296275890234) (lf 12685107373) (lf 12685107373)) (node (lf 123160269373598) (lf 1130511268944838682) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326221) (lf 936839991353720844) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 774704901438930972) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1008918473160163404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616103) (lf 1130522265135022122) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 1071971070456479764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 101166076182564) (lf 4630683653)) (node (lf 95668720124038) (lf 9150611975841031946284) (lf 95668720124038) (lf 95668720124038)) (node (lf 121509793800333) (lf 126458870415456) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 101165002031112) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 425991) (lf 122059750834270) (lf 1695903)) (node (lf 16040583343) (lf 102261695397942) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 1130514566540247052) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007675) (lf 122059750096904) (lf 1007675) (lf 1007675))) (node (node (lf 85231410240267290920763402) (lf 5772050443) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 1035930175990972474) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025113761) (lf 134704134357024) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326231) (lf 972854491232124940) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 105563585773596) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 123158993305676) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274569) (lf 16846028984) (lf 7047274569) (lf 7047274569)) (node (lf 3375437) (lf 7010510428015306260502) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9740205138888510980100) (lf 85765396856843) (lf 936842192121839654) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 12482723892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 138002266234954) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 972859988789870600) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 9329000502) (lf 114362363199556) (lf 1812127763)) (node (lf 12550824083) (lf 1035940071326974006) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 134700107087892) (lf 1794139) (lf 1794139)) (node (lf 1941725) (lf 7453151215494289850380) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 704523) (lf 1286173) (lf 1286173)) (node (lf 12953575585) (lf 8486529200181396406336) (lf 12953575585) (lf 12953575585)) (node (lf 7181492323) (lf 1130514568150859812) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 7010483405318030360596) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 1026906484061798428) (lf 12953329821) (lf 12953329821)) (node (lf 57730333745161) (lf 119853881704532) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541542600) (lf 134703328313412) (lf 128108541542600) (lf 128108541542600)) (node (lf 3359067) (lf 8560172038198548529174) (lf 3359067) (lf 3359067)))) (node (node (node (lf 81000834017453136196747268) (lf 10470088732) (lf 8781505954281794551846) (lf 81000834017453136196747268)) (node (lf 11068532857727317475340) (lf 112157300195380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 138001460477960) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007269) (lf 91264163037192) (lf 2007269) (lf 2007269))) (node (node (lf 10182836931262867980292) (lf 12483387450) (lf 1044957173300133982) (lf 10182836931262867980292)) (node (lf 16644571321) (lf 136347495612470) (lf 16644571321) (lf 16644571321)) (node (lf 14832853197) (lf 1103489670912180246) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 15301640199) (lf 103914654638221) (lf 103914654638221)) (node (lf 6644359235) (lf 1008916274136924232) (lf 6644359235) (lf 6644359235)) (node (lf 107598678058756990325784612) (lf 1130514568285077542) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522869) (lf 114361558532116) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 837764095804915756) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 119853881704534) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 134705744511046) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 8560036932408750424090) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p33351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3940ad870902da06d470e41cf8d820ccc618850b0a1a469c0e74e1d8d9e491492386c906560dcc36686c105fa04942a88c3117f2315c60e8c43097a142c70e4c598e020cac922924718de496467880f71326346c17e8b1b18b244cc38082d705ea0bc455c8c571a2a0b94929877f1a261e941279222a4b31b3c3648117022a0dca92bc2b3247149563148d0e8e0f1c1c3e85253855e211a240c4810a591c0638091328fc31b3c36680bd015606a43f082c48e031c0458d525180da1b04361815d02b21b3c36680270026039411487e1852206423c3c84b0fc11c0616b86b90f0e315c33a86870e022ae23c3c78716d21b0c17e8da91a361e6e0d986f48f0f1ae43cd82d70f0d1e6e35c8a5b05aa1e1e183878710aa1e6c1a74839907620e2927c72901491f2e42587caa49b19ec16a82e4a49710646e8524984e63652922c34d248a44ca923c6c31642491658d832d16d1490e16a82e2a48301b4361827104de009c05e8708a47f06a48dc51958362465291dc06d0d821b0c91d523d80da1b043618031006632d466c923b81ca05cc0ad51cd819a473291cc45f0c511cbe39788450e1948de68b85ed1a4948d62439120a25b44b4637523388ca18a2918c45f018548be22a8d7ca45b06cc1a5522b857e18a2914c0e52341464605580b12321489e9139229193e0584651522982ce058c6665227999e34440b28ca4a2ff19ec8bf522586960afc05f8628a2ff0b548bf476590861d92911c8410d2d488605f80c10695487e0dd8524a43b1b0420a92090836486e0188078a43307e42d1823aa42f20cc3ad5215821633e2909c755242320cc387520f88ae35f2906c051014a4754088517f85c645fc183520b90aa1e1a904c6c100e2105465e842b1be9481e33d82e323161a5a902cd7f0b4637c2901c8450e2d48066c1875f195947fe68a85a31a45448632886c7224220a28fec617186147ee021808ca3f321143b351f7832a058c052807923eb1c844218714a3e71b0c5a0475f88b61d7a8f8c45308ae37c28f7c725014947b641987ae8ebf01ac360875ea3d70dec8f4c4af0795479e3608524a3cb009c13951e38bda0dec2728408a32b01b48ca51e18e72042a8efc6c3035a0d2a8eec07123b7116c06151d9a3aa02928e9d1d30149475e4198738a3ab1ce44198724a3a71c9c8ac810aa3a301940338d16a39f010c11451cd80d605f48c851cb90861cd28c9d1930e15472602c823e8e8f206c3a34d599ab231cc1e98d5ca38f1b0c1038272a38b166c1e551c3869a07228e0d1b10ea146fe361835b068546f615891a2a3770d341a142bb85760d2a8dcc16f234946de4228742a36b10ac70d51b388c214928d8c8430f5546be4228722a35b06b436182b106be0d1a8d5c74710361ef28d4c75103951bc606f80510de1469e05291930ea1469636186c119df01b40ac46f999de058c0358cc88deb0ac41a546f18e421c8c39286f10dea1be43a887430e72072c0a0850b0219468e361834aa34306cc384519f8e76206c3ae519d8e6a210c385519b8ea64666422872e84631b0c03782308ebf10ac20a46ff8dfe1d7a408c84b1021465636186c1232908c615b826e845708ac00a8230a32f01b48cac0eb02b9464e421872099df057c0b0816319de33248c8c0410119463e22a8e029b971b0c1a1835b1b95211e0ff823e904318c4382c70510411e0e42386c68e131b0c360834580da05721a1c345017a0d0a380c3070f0e1e2438487010eea20d43c182e30d2e092c17c517fa2fe1e1a8c6c209041619c28b9c3250a0e45ca7e2c2371f891c1e383883ea31720dc3bbc84b0eed1c0e41c87030f3e0d3a8c4c689078612c28c1c0c10a4514be363852f230621228c3c79b0f0321543c051858a561f2c8c1c84b0fe946060e28350a2ff21543ba514f85ca1de6363914f0ef11a6633a8698905b20b4328517d8e961f3641d87cc8f931f243efc8550fbd45ee0f385568fab21543ea51798d860c5c18c82dd04d945de41d8778a2eb141c04181e5031945ce0f18083031945c619286e4a2df0adc135516d856a09b28b5c52b090320e441d87f688ef11dc0578480a2d319e425d8485092d459e009802907654596101820122bd458e18b915f00de080415b826ca2c3458475e46b78dce1ada8b0cec107aa3ab218dc6c3063e0c6a8afc6c306351e464218790a2bb0c8c372515b8f62456640d873aa2af06e40895155816a02ec01651538c0219dc2c191518d8e20048a7c83b1099453610182050ce1452e2818446a29306bc28e51478dd21ada8a2c68f0d69450e0148106a283140c225513f815202dc0f6513d8cfa1ada89dc53f2273117423f5137859a44d605e81eca2671b0c5a1513181a60dac166454b856618aa2a2c54b0a8a1b9229ec53d0a6a1b92896cc8909ca325228fc071070244b228dc51f017e146a897c1af0a7e1174290512d884a116c208512b8d8e0d3c424884b0f3944a628383270dc9449e28386e4a24b1af41ff85fd09ce448e36387df22432154423511f840e09aa88ec6750d2e15f488dc8370fff212c3ff511984f6445e36387711046213a88ac6670cb2184428186e4a2271af41ff84eaa22311b423a80c2a21f19d43438698a21b19d434c864305c5442e3028636a2131af4285848d09cd441e301841ea20b181413d5103846e094234ac6750d29) (ReplayFast.packedGroup 6 0x2fc05e80b70162013c36086c3047e009c015815b0832057c69e8dd11b36032c03382a3014a1c844218751039237c41969297895e2cc2945d2730c3a04d40a380bd016e013c94585ed048a166c8f58d98a52b02f405b8846a517187405e80b7009e08fc12281ff0b3647ac7018e018fc235741278e00a3d30f4c1e34d0d8b3609023f0c0bf017a16ac316461da32a0ff467b927319f204d40a380bf017a02dc05886c124a626441228cf50056093c20c8d0d1a0a16ac2f68d0e87fb04d40a381a9036a06cc8ca8193017a02c402786c10d8647a430e8cf319fa342c06582a725124a2c3f080a519421c8439180311086211438a86f3049233d49388cf903f20ff40ad815f00ee096c560529188b2463a947c6c1160d1ca63ab873b032602c402786c10d86042c08780d90a16056c0af81ca8c3b02f405582cd0352092494891e9036a064c05f80bd0162013c361834d251e0a9c30e92951a9e359c93d8273194e07bc0318728a52b06d49388da124e2064c05f80ab017a0b2431482911b4a32bc22c8063014a0ce4393881b0f294a4e69892711a594a4605580bd0196031c69692511949187615391e9026a051c0da8193017e02f4027861d10361e5419c5287832602c402786c10d864a1a947d1e9026a051c0d481b50366064c05f80bd0162013c36086c31a6a355c06592711b2a187440d873b0eae4a1e08581c901b24a1a8f4c135028e06a40da81b3032602fc05e80b1009e1b0494782f11a6a37641248235046e032c6ab92711b2a019c3148ddd08b217b40528dd10e4a10644198dcf06ea1ebc8f4528fa32a1f846508031036a342c94481b319fa0a9c0d48cf30196064c02780bd2516029439188450de61c8442187510e2a04d40a380ab01621b04361823307fa056c0af81c900ee0d34946c27505890ff68ca81a919e602fc05886c1005203640728419001a332c68283fd02ce01e23f0d195036a342c94481b319fa0a9c0d48cf30196064c02780bd2516029439088430ea248ec1248cf50fc21bf2945c06700c633e493d8ca0a5131154681528782be056a8e1c1b3036a37640c9804f2386336406d810d095e373a8e1c1b3035234d406581b51bb2064c05f80b1009e1b04361923b01ca32d40ad806302be02942288455243a37423f0c15f035246540c98cf519e6470c3f05283832602ac05e86cf0d960a7469691c30589187615081f900ce1c9c3ae80a50476166c30e862d25054a1606280cb018e3444651836b05220b3a941d18f1c491e6e361879aa503475c3a24b21a48a2c828d7c00d014a46bc379476b8fde1daa3adc1f90e530ce43c9879710661fbc3ad8729047602942cd84590a96463a938c20124e149fe1568d6c8f671e643d9527d86b60b3293dc06b0d860a1c1375279856618a28fad1f5014949de39180a4a4eb032c0638d2f247e32b2939c06f06650fe61fc83549967057c0b186fd196549c6361806f050609c2937c305027d49b602780c700ee017c935d2110e3149a606f810aa4cf0c1412e5265891a142c27452638a1630ea930c05924a5497e1588346a32702f48c9525d80ce097292dc70901ca064292cc06d0d9e1b3436086c30026011c021815b02ba06a40c85247855a09ca199c6c3066547ee3148d4a8f13212c3c451c7809e032c0cb81c90216475c3aa519381560b32899c0d305993336067829105891c0615782cc8dfb01ac067829123f518860ef818a8a1b07ac2ab43f990721e7a199c207056a09ca0a3c6cf07f206fc366850d028e062c4f391931999073e293851a828f1c04899850d07f2051c58d41598ed600343f786fc828f465403689930d820ccc4ca8159248e02f405f81b51a16051c67b8245238e494c11f859b19f233d401581ef1572086c20c825f1a0a1d9c2288629108a18846874147a32a056492380ab017a01b436781bf0d9a1b04361814702b606440e7925185220b220a3c0ab232a332c0368013028e073c4f3816719420a440465247a32a05640df89930e12009c4c88cf724a2073e67a824918d9056636486cf248a491c19581bf06e6264c17882f5039e1c24013815913230abc11f4159837e1b3c366806d0d821b0c0ac81910caa199435c86cb18b60bf455c925118ae353410d821f1492313c0458593179e16ec30188198d2e1d8e3638837109621220e7c2f100da06fc4c986cf0d9a1b0436180bd039e06444f3815b004e08fc66881671959073e0da80bf015602f4178806d13261b0436181cf13ce056c013823f232633420e7c2f113222654922819902be1d8c6688d8901b631d406581c9039e1d548eb810c8ec70bc416b86c90d9e4914923832b037e0dcc4c986550cca1b2c1229253157219ec40c8a4904360b8c3bd82fd18ae208c3b182510b76172c2c98c4e903319ec4c9925305e20b5c0458819189e087c2e482e304a2488e3bd91a790461d8a40cc6550cca1b2c2c985d708f6307470984af1be90fe628687012266264c36786cd0d821b0c58d83331862265c4ca91a71a22465467982f11a5e0abc12291c724a608fc2cd8d311a5a009c01581ef1572086c0ad815d1492097c0c880bf01161d9c20c8629179e211469e8d4b07f2188640c8620a34f14343809245248e469c1b58cd6a34f1c04922924703be279c8c9cab91c3b03ec5fc4c59814a464c02f450d8e021b043618c5900da)) (q (ReplayFast.packedGroup 6 0x353494983051581353612482f10e6a0c146a6836b159935366c992711aa9334630c8cd11a6a36a41b5919299a302f430c91df015602f493e8d32996706bc0dd8d349057212c4158650964709d412e47e19a5206bc68847358d862b02378c61904b202fc05e80b10d821b0c68a8d2f23be06bc6ba8d890de21c6c2728d7f083235f401584af04e635b41828b308e371b04361928f065a2cd2387c6c116ad1bc630c8d2f017a477c6ba82591a2a1b0c3788d6d060a076c59146f18c3234bc0d78d89017a096468a80bf01621b043618273005610646bf84e516ae0dac6b946198e52186437891bf1ae51bc60dd91bf1b8e1bc41248d548de3096468d80650196064c05f80b1009e49c46598d9303921bc41508757014a206c22884550e3648746db46198e52032c12c8193009e1c3c30c8d1d01be49a48e3873502be058c42187e1196a1c2c02f86fd006a355a30cccd10e1e19743948259017e02f433286190c5234ac8ff85b9163118660c980cb054e092405f80bd009e1b0403280df24d2471c39d8739103620cc3938793014a0cd4314830502760ff430c8b0299a31c3c0df810904b206f43948193017a013c68a8d7524d2353439c8cad10661e4c93d8d6d05460c1419a470f837e042412c81bd0e52032c027870f1a2a35d46a68cad1bb6057c66851c5817e02f43144ddb9a9a32b412c8d150196064c05e8da3060a49ec6b64d4d84b2345403287290196064c05e80b10d86058c0e48da30eae0c1440d8d6d0e3609bc13a803100ed33460328193017e02f493d86fd1ada3534151830503e6368c0b08cd1232209d412e86290ece3644422920f24ed368e06f80650f5604fa387c1bf04b2032c0c980bd009e1b3c36682f11a3a019406f8da302be06340e487550eae49ec419881b1b2a1c3c39c8727054204340528ddb00be0efc6e74ddb815602f401a92511aad368e17887e11b46376c0188035196a1bf46ab4ddb84b2347406f8065019602fc058804f0d82017c38588430dde00341ba84191ba20dec6e74da3817a02c436181ef03f249223f0c1bf021209640de86c1079a37543f08dcd07b6375c29b851a8fc3096468e80df00ca06fc08481bd0196064c05f80ab009e1f84086873510861c543a88da30396149c23c841b0872486c65a4da3815602c40b0816319b232d40208ccf8872023a3f0c6c10a3614dc6eb84a51b9d1eae3608743108a1d4c0e7c1cf03951ca61a691928c3b00c40b1807687fb36949388d6a84b302fc05e80b10d821b0c0da81a907fa18743d5825924ea362469791c51bb635b4920827304ea009c015815b0832057c6bf8069251e1ca493d881b195a1c6c03b4259817e02f493987e10e2e368c12c471780ce018c0348caf1b361d7c6ce4259a4e61eac30e81a90366064c02782591b2a34c40658ccf014a1c9438b883300024782667d273017e02f415586291b491c5e30e81a924e634c406587e10f56064c05580bd0162013c36086c30e421c9442188330e2a1d4439c810b250e03641a6815b02be0b14667827500ed096638b87ab0c3a06cc0c9804f04b2000491e810b0546476212cc7170fc21eac30e81b3032602fc05e80b70162013c36086c304b2056c013802901b21064085873b10361c9c3d880a5054609046e8859b23d6373a38bc0c70e2d09663f081b3032602fc05e804f04b21c5c66780a505460a943148ddc999f1eac30e81a90326013c36087250e4e20cc40d87390216036c6678729160d333e652923b199d1c5e09a8147035202fc05e80cb1a8232943af91fb1a7909660af9273026a051c0d48193009e01cc063871704ea096413b80a50e42210c3a8928303fe49641144717818e1f843d5861d0366064c02780770e321c5c41988450e721c8c08780a5095e388e1518dce8fc349cc3d5861d035206d40d98193015602f4058804f0d821b0c6ec8d471b42032c03382a30fc202943908725108620cc38a87510e724a1c085834d01b2000406d815b19d20b140af923b04ea01dc66247e1836a02fc05e8dfd08ae18a471247ab8f5606d41fe8d89252a359c9398da1026a051c05f80bd016e02c4360824f047e388c01587e1083238942f68e088f570ff40d481b3032602fc05e80b1009e1b0436187ab24ea35d4697922f238a376c6b6924104e609d4013802b02b610640af8d7f00d24a2c422871700ee49ec656528b8e461d4c05283310391376e1fe922f036635d493a8135028e064c05f80bd009e019c15180a50e4a20cc3d78ddb1afe17b43148d90a38b00c40198cad247633428e1c04f006e0f7402f4ddb87fa48bc30e80bf0162013c36084191afa0dd41c084af078a0f4c6bc47ab817e02f43d58da388b218a48c747aba4e618740d991c50f561ebc3d888431066206c38a87250e764a2c6d18d9523860a946ee824f0fc2376a6d1d28b238a1ebc419872524e606a40c9804f253634c4065824f2532368c03487e1014a4a761558da4a53747143d788330e4a04d40a381a9032602fc05e804f00ce0a8c05280cb253247ee2f691faa51747143d788330e4a06a40d98193009e4a549458d571a5a019c15180cb0149356605f80b1009e1b046af84191aba0dd41c084af1ab20f12945d273252a353a8e2d28b2531091e05f80bd016e02c43608dd10832373c0158375095e47141235299a4e618740d481b30326) (ReplayFast.packedGroup 6 0x49260b091df199548f612c805b24e647440c991df245f33e46508cf523222c8e0f98b22a3bf013c0864d0182c634c469681f304ee0972673c25901c2057c19581bd1a0205840b18ce71a9e463e07181069b5302fc05580b10d8210540478cbf09ca33126a7c05b24e647146bc8d5504b247440c980bd016e0124020921b196d340602d9273238a35e41958d5504b247440c980bf017a02dc05886c11a9634c46a3921b0de234e4667c3810831085e94a805a81c3096402d927323a235540c9804f238a35e4052872710361fb439288330e721c8c42287b90e861c8442187510d821ae43618d0123e248bc6d28c5d1b360dec6d48d3123be085c8c78da109ca102459a81410a2a17a42f2830301c212b4890421786f61c8c42287b90de61c8442187a71aaa096402d927323a202ac058804f02be058437e8cd31a9e010401a8ccf011e365c20d83d3080a0e8409c8217001948be8e28d0123e2096402d927323a235540c9804f1af2029439188450ece0c14917825d04ea4872917c05b017a02dc0f7823ea43b02ac05e82c8a437013c052872510661ebc1e98377078e166c122520f869a0b12674cd0b19d2331406f8165027d47ee36086c3166a2cc427284af1a0947c602d927304b247a60a392371a5547862f68408999f02ac0588ccea31f096402d92731a2e064c027918ea3bf016c9398d3104b2345c0c9804f0d9e1b34657818d02c6376c6d0918f837233e49348da3065a07226edc6c109ca27526d4c193035606bc67c8da1095e139428a4d7985464a72680c0bf01621b0420c802b1a01343639288330f5e0dd4015804f07a634341e34d55a38a016c93982590326115c22a8c5b1a5636946e58e251c361d7c6ee81af037233241828d4b1a1e058c6d14d4d996637640d68d469a3746fc6e34d13a37e33ea3f0c5ed1685186620c802b047d0bd63f084590c310bb617a82ed2241186622b81af1bf9091e0c98619014a1c9441987af048d344602d92731b2a09648e880bf0162013c360803503e6003412f83750bda492a680c05b19ef02f405b823e98b747c4701844f1c1523266ec81b919f91ca639080a48df31d7c6e8405b817e02f4314805a8c3311546e7405b8c3206dc02d814382860aa41558d74828736441538ddc80b7232430c81ab036e1ca405e80b10d86016c6c88d4b1bba38940a18da504e608041248d6a8287096469580650326013c8c780a50e4621143b38743017e02ac05886c1060a07e412e82750df204fc0a1800109ca382c20a841b23ee1d6e664875f1c35016e4648619036e1ca412c805b1b123764694875b1b420c1462d84571bf9316e3ad8da103f209646948065032602fc058804f0d8202943918725108a20cc3b387af04c617b470484191bfa0dd41c085a323d237aa3adc0bd01621b0c139861d840209246b3405b88b2232412c8193017e02c402786c100b6051c68a861d23a248dc05284190e4a47fc6918375070220cc68f87af23d1187612c82f3a4e20924689405b8c3206ac02d82f31a5e092494942f388b223240c9804f00ca029439288330f5e016c179872110861c5430c81ab04b202f405886c30eb6316c67b84e51b3609bc93d82750c3a32fa67bc6190356366412c80bd0d9e1b34360927b24e206344ea816319e309246534c5b8d9e1b343608d7f1ada139493d818d195a058c4ea475b88b223240c9804f00ca029439288330f5e016c179872710361fb439188450f7218640db86c10cca197435c86c30b721d6c62d8d751afe13941bd8409166a1454616855f0bca0c0c25684a722411d6e22c8193009e0194052872110861c5405e80b10d86168c3ad826f24f649c413a82490c3a329a3adc6c11b36139461642f3817e02f4058804f0d821b0c20c802b06ea0e041398d971ada33446cc405b88b223240c9804f00ca0294393881b0f2a1c9441987af0e42210c38a8619035606dc05f80b10d82199432e82f3082a10642dc841b06ea1d6c1c0875f19e233dc02d8cbd02c6487267bc0651af232b401b816300f1016e032804f0b460f1c02d83d323ee32da678c04f1a5e34ec69c8cd18b4647a23adc61903563504394861903561b243668553016202fc0db84590326013c03280a50e4e206c3ca82f30e42210c38a86c31baa0c1419b8b411672071490e85a31b050bce0c986c105e61d6c6e842f38d821ae43618305166a0cec5a184e509c617ac2f38d7f18be0bae17982eb22411bc636086c30de234d2464c619035606dc3948259017a1b0436180cb018e344469a8d471a9632946a0927b0ebe34c4378cd3d060a17b42728b328c33186405e80b10d8633dc3788cf904e608041248cf48de3186405f80bd24aa186467b82a10e52342c944825919e21b043788d050eb713942f68c308de31bc412c8cf100ca064c05f80b1009e1b0420c8d0306ea0e042d18d01006e0f4c1e387ad0f5e211441986f30e4a003405280dd0196332c679812119f51ca630c82590d8606ec0dc8cfd19e233dc1248cf524e233e41828729046e2b02394c619037233dc8e2825919e206ec67e824919ea49c467c83050d862d04332865d0b711bc605e80b10d8607bc0fc827319f1186630c86f10e521d6c66847e188ae34ea3adc2f1054e09640c980bf009e09246a68d110fc2346c689836b24e24a14464875b1a2d353612482f10d86))) (q (q (ReplayFast.packedGroup 6 0x13c01a81f302b2098a049c2590126348c049825900b649cc8e88193009e06f409b81ab035a06bc464813d014a1c8c42287431a0636646e780df060a051209bc13705ea471404980bf039e085e1238d3a839f073c02d8093026e06ec464825924e647440c9804f014a1c8c4228767042d332e001805e842f373c1828216996f373c659c6c10d861cae1828b348c331cac05241bd8126016c05f80bd016e02c40de81af0c312c8e18286c30fc11eae68584e51a0918663608dfd09ca18646f841bd826e06f417ac1b90376024c12c805b24e647440c98d3b0f560bd2464ce2324e6366217acd031b32373c06f926e837b06f48e288c905ea352a464c093017e091e0b18e0308a648246f841bd826e06ec02d9273037a091c12ecd7919b1091e09d809304b2016c93991d10326013c0528723108a1d9c0e7821782be34ec0b0816319c232f437e9191164635720e7c05b24e6024c6cc41bd82be024c02d8d3b02c632f437e8e00826f04dc12c81bd237e024c6da413780b6024c09e92731b3209648e88193009e06dc6e783050546029409b8723108a1d0c3b3813f0012097413a825900b649cc8e88193009e0294393881b0f2a02ac05e920f066d04f605f80bd0c524a446fe413780b649cc0498d99036e373c151825923a2064c02780a50e4e206c3ca8dcf05460c1419b8d3b0d9a1b243618161038a2ce42a8811f0232335a049c25900b649cc8e88193009e47146aa80931a56345c66982a5014903862f68dd081271b0409e81370d862cd409e81371192024c0c980e1039e06ec6598da319f9073e09e88c91aaa471412c805b24e647440c9804f037a372c0e780a5054a333c06f8cf8839f038409e8cca81c304f44648d55238a04e407081bb199e085a09ec8c90126471402d92730d8206fc0d68d4d1b2a37741238cfd095e37442f684e517fd04de09b88c9012635548e2825900b649cc8e88193009e04f40e780a519ba1b040de8cb71b95073e464809304b2016c93991d103261c8c42287430282037c6898cfc827b04dc46480931aaa471412c805b24e647440c9804f027a073c0528ccf19bb06ec66ccd95054a3772667c05b24e609640c980bf0162013c36081bd1b960a9467c8da1095e13948ef8d9b0e76106440d837507021ec41e283d31b2d073e04981930d821c8442187511996073c6594ccb8e42210c3a888c904b2064c36181bd237e34cc8dd81c89193024c6aa91c504b2016c93991d10326013c08481b7119236546ee82a5014a1c8c42287b9048e478c6e8424784b2016c93991d11aaa064c0278093238a37746ca82a5014a02fc05e80b701621b0420c8d0d0702373209bc093238a096402d927323a2013c360813b026e332c0df81ab035a353467e8d951bba12bc1528bff0bda091a665c0e1037647140708dcb036e016c93986c1042e32de1528c5999f23684130c4af1805085e07081b700b646fc6aa825924e647440c9804f014a1c94419873919f6477c2578dc681c3057c0498d55238a096402d927323a2064c0278d951bba34d4152816102c6029466c8cb50e461bf48c888451aae09d437987671a21024e6aa91c504b2016c93991d1032602dc0278d79014a1c8c393884510361d0c3b387ed01c2334c10b81ab035e09840498c59027e337400480dd01be0974665827524a6473467a82771941316602d9273060a3672130c6c10d862cd41828cf91b4212bc28a409382be096402d927323a235540c9804f238a35e40528cd3042e06bc0d580e10e4a20cc3d78723108a1d9c3a180b70276337462c8cb724a6333c049827504ba09840f98cf4812702fc05580b10d9a1b04365808d0126005c02284190885333e3618ce9252e328265bc6c300e6059467492971995316605b80bd0326016c12c927323a235548e28d79009e02946698217035606bc66e921b01c21c9441987af0e4621143b380bf01621b3436086cb24a631646a7922f1b52098413a9191196e333c223426184b2016c93991d104ba09840f98d6b1ace17b46ac4c5980b6471412c927323a235540c9804f1af2029466982170062038462c83d70246384262cc25900b649cc8e88d550326013c8e28d7918b133763618cf9252e3682669cd55238a016c12c80bf017a02dc05886c123e2106468683811a3d085e070805b24e6367410b825900b649cc8e88d550326013c8e28d79014a1c8c42287670e8602ac05e8305027e002412e827505910bb620d8414842f096402d927323a235540c9804f238a35e40528723108a1d9c3a180ab017a02dc058815f05da085c9138c61060a486c0a2800901ba097466e8275008a0232630cd3102c2334a10bc2ed02be038412c805b24e647446aa8193009e47146bc80a50e4621143b38743015602c46308305042e051468080091a9e097413a808d19813186070805b095749cc6ce42ed81c21b343648ce70a4e154c0dc84ab1a8204e412c805b24e647446aa8193009e47146bc80a50e4a20cc39c81612492332c24682ec8957038436486cd19ce154c0dc852700b649cc12c91d1238a35e46aa8193009e029439188450ece04ec3928833042e340409c815f0e7248bc91e84ab1a820bb6070825900b649cc8e88d550326013c8e28d79014a1c9441987390e42210c3a886b924d207449228e1b1b3a31842f385eb05d9339e360851b19cd) (ReplayFast.packedGroup 6 0xd41248d7f195a0dec04943c98e462114379872110861c54032804f1abe329c1bd80310127024c03b433380b61b046ce845d0a49076e03e813b027b369403783331b2209241fe413b8d82016c232852480fb04f403e813b03b60f2415dc61d00ca067c15d461d818e1bc215dc2bb1c4a37f422b82a5009e029439088430e161c9441987af0c3a016c15782591c2518767128dfd08ae013c6c485a319960f1a0edc07d0276076c6d042bb8d8237f41e98deb0a3e384a0edc071055a076a09dc13d00fa3894704813b0196031c6a38cc5235a37641fd82ba8bcf16e4271c5a3167d0fee156927a827701f4704813b0793346c6ec413b827a01f4712813b24e60aee5918da0827704f403e8e2508a601940cf804f0556029439188450ece362409d8da10bda0c140fc8262827701f409e8e2508a601940cf804f055604ec05241cf8d1a448209dc06f0e462114379872110861c5403e8065009e1b0c156927b04de09cc662827503de00c409cc5eb00ee0fec049c139001901f609e807d012604ec0e7805b055e09646ea91bf1b7d073e0d08065060a0abc151805904aa01c402d82bb018a032c061845b1bea350427183c90f5e20cc3c981ce89c7031c02d807100b20314061845b1982032c6a086c10d86166c120802b00ba105c593843107e2049c6df43c9818a4a4402786c300ba0f2428582cd03d62ce215dc2a304aa4a4402780a50e4e206c3ca81cf866e0d3402c86cf0d960b340679253053a0b1a09dc07d012604f415d813b09c6031c15881ce89c704f4049807d057604ec03886c1018210641c08375053e4a440d08065009e029439288330f5e0ac409e82ed009e373c6ba8cd11b9904ee060829f0cba19942dc92910342019402786c3060a04ec05280c724121d6c5a085a3240104ee14f865d0cca16e40d086c30c3a1c9c40d87950cba19942dc813b1b210aee15d809300b6138c12cc0710d820962271c05b0d860bae1a58dd4857704f432e80930cca16e403e81a100ca1b0c182861d0576031c3ad42bb9b220a8c32e86650b724a4402780a50e4e206c3ca813a84b3116c06b815984b2106209dc6c3168208dc19d407d80b61b0c03e813b24e60aec6ca413b82b20ab40ac813d00fa0bb4049805b0d860bac09d814305520d1c1ad8d7282771b0403886c304e600ac20b841b0832116c100826f04ea197433285b925220684032804f014a1c8442187150bd6138c218813a85db372c6ee415980fa3654590807d0562365203ec07d055e01f4156815882771b3436586c30896022c09d85e682b304f46d282ed018e056203ec09300e204f494881a100ca013c36082eb00fa01649398d991af20294255851f08b6365c6868418848b016412242eb80e2016c36180c5018e0564139801d0186116c93d8cc080fb04f419581430cba1b0404986650b7201c494881a100ca013c36180a50e42210c38a82eb05da09bc139802b0402105c03e813b827618765a18617168117ae018807a80fb106c13a804f014a1c8442187150cba19942dc807d09c6022c2f3c9e70c2e2792271ccf119590bb609e929100ca06841958143009e029439088430e2a197436080930cca16e403886c31b3235b42d18b41027636740ac845b00620bb403c42eb80e2019436086c31b4a09bc13982750056080420b8d6b083646d401a807b1991024e272809318b2024c157813d09ca382c30e8d9b060a024c14f9291034201940278d7f05d602940658d3d0e6a0bc466687aa85d713946bf86c3060a2d0c2f585e718be138c0d086b90e4e206c3ca82eb0675187615680938c3a139402d86c30126333c37c8d9b0d860c1447f88fb01ae030a667c13d09ca382c0498d9b054a4a440d08065009e02bc66780a5019634f4166836b1b6d333e09e84e50126366c02d86c30df21c9c40d87951c160a940d08305066e0d346504ccd823636da650c0af0599024e272809298b30ac46e840938d86024a599d2110ed104f61599239027a384a590c05b234523262cd862483b71b0c19981da827b0acc09e46f98696374209ed239027a18762728e04812701bc199809284b3007c06141db84e618746c4413d88c618a209bc6c300de0ae4139802b0d82118c20c409384e635fc10082491abd016e05e80bf04b2024c063805b1946349c3af862923e1016e09b80bf0126031c9048df1026e04f405e80bf00b618a470192731b3206b46e783050d8617b40ed8b2085eb152423f4137827a06bc0d681ab0126031c02d92730d821b0c8e28137037a1cac07042479c4a12bc68740e18d82376467e8ddd1baa32d4257875f01c22ffa0dec6c118b104de09e81af035606b404980c700b649cc0ac81bd039e0c1417a8137048d0bd617a86f1998a1d7c70942f58d864a5a123d1fb1c1104de02d92730126031c09e81af02b206b40e78305035606f406f91c5013209648e880bd06f613947128cc50bda04dc6b386fd03ae33320e7cdd91baa32d427286f8837b1eac650875f1a1105666d08caf1b3a13943af8d9a827b024c065813d237e34ca09ec0930196031c6528d410ebe34f402d92731a6247146a585ed0d821b0c69a813d060a0de45998d3907f610e4594413d8126032c0638ca51a821d7c69e805b24e634c48e28d4b0bda026412c91d11a6a1bc41828d47037233cc06f81371a5a07fc14891ce826f)) (q (ReplayFast.packedGroup 6 0x6f431442bb80ba016c06580c71a8233048dc8d26837b0174232807d089a02ec05a81bd0546019c92b805b009e1b0436180a50e4a20cc39c82bb0bd2349c256919502ba100c68445e980ba016c36086c31a4612ae0ae80271321100e06c84af02190aee0de806705460174232807d089a013c0528723108a1bcc23180b524ae100c15d8e048807019c02e814700b6013c36086c31a4635f46f8815d03f2100c06c80e5001a00cc67041bda4ae12ac0de45e5819e034c0c844a7a3621c2a070c05d00b61b043618d1d1b2a01b407041bda4f2129c159805d016a118c23281bd042e04e403e82a70575129e0638720857701a422682b300ba013c052872510661ebc69384ad119246548f58d08842f017402d86c10d86348c0708d98837b017402d86c10d8634540708d6c8273017402d86c10d8634946cd80e1a3ca057203ec1a3034e342c8ca8d2880bb017409c80cb0e850176032807d0272026c0de82bb042e0bb402d85e5055e373c06384a704b237444e087bb10661ebc065879501c20dec6ec8d35009e01741e2811d0942375a2f2c1bd00fa04e406382bb094e085c65a82ed0ebe37442f68d7505da1b04332865d0b72373c2d18c2a84bb209c3d287a306a9085e10b81bd80fa04e406380cb0e6a17949398d3104ba06f46d086c1023a300c2508d9e8bcb04e40638b3f05761be403e861d18bd129e36086c31baa1cac39042bba4ae0aea181d1b70f590aee09c80c71baa085c390426f8e361c3a10bc6c30d8201f4395413d883611ea09cc05b02720abc09e844d04de18a494882171bf909be22682af089e1154137825924f2316a137c6c11c2638141378520827b04e4157805b027a067c3b391ad0eb61eaa09ec139055e016c361834b027a04e4939807d04bb32dc6cc41db9c06117c6fa413d82720abc02d86c3069604e4157927300fa019402d804f03b618a412e80a50e4621143dc84a716420194027813924e60abc0ed862904ba04f20edc13924e601940278303095a097405281db1baa11746ec41db8e4621143dc84ad027249cc03e806503b60aec22e84610276270470244ad88ca117c709430382720abc939807d00ca016c0278b3904ba029439188450f720c0c253cd951baa0bb412c89c11ba10c0e032804f027b029403e86c10d861cac393881b0fda04e4157927300fa016c36086b90d8604f46ce8c5d0a2a096459a8c31095a129c6cd83030bd217948904b398d821b0c22f8dd50e563672590c723108a1ee409c927300b61b0429282bb80fa01947128da1057638244e0c37b23c125ae36086c31669076e93981db1b411eae0cf81a11bb11d0e02d82b10d860d1c1ad91ad1a6504e609c841580b646f209cc13900fa105493c8dcf05da35d430ec6c10cca19745904415827237546ba807d0d82199432e845f1672373a09cc07d00b61b0409c844d0a4a187210bc6c1089a016c290807d026a1b3c3668c5b1bea01c420a875f0a3e44bc29b846f031a378410b8df907b6270230ec61d2522389422b8c5e8c3b113493c41398e8604e403e86c10cca197422e8465027618745908d828e8701f402d86c10d861d0c3d58d8301ae2cd44b3896b01860c1493f47ab8e8649e43d54cbd81ae329262cc1631bb51eae03e86c10cca19742dc87ab18bd1d0e3a1814318b2067c032804f014a1c9c40d87ed00fa1b04332865d0b7232f46c48d831b22145461684a1078616746c28b8907da363265ec07d0d821eae3f0807d0d821b0c395813c8e8703040cf807d00ca016c027846308be38147098d831bea0dec15380a50e461c9442288330e861ebc46491eb078e34241eb8e11023a1eaa656c7ad194f21143dc4ca580de0ab40614c6180e2105262fc6c10cca197470185b923fa30b262cc07d0d821b0c6be8b35060a366412492711ab92cfe6b683fb19592ce61768b218b721f862d18c2c8f5702ec089819f018202d403286c3004e03640718273028a05041828c60812702948ea810c80fb01f4360805b012614923cac6c11baa44bc69a47678d8606541a58d348eb71b0489791ad1ba9179e36082eb80e21062049c05b01821b0c049807d08ba0baa049c07d0d82024c06585e71bea44bc69d46f185e217b455f461d88ba37d22f3c07d0126032c063876700d61cd418280c500b61b04332865d0d861bc4290879324f2179c3ad85b90ebe10546a08d83086214ec2d1861d07e22c923c9c059055e030a378c07d08c21bc23b3c6c1198244bc65245e78d82199432e86c324f216e42f3912f1a7a352c69785ed09c5179e7028e1b0bda179a39ac6c10e4244bc69883fb19491c8666083fb1b391be66d283fb19911bc604980c700fa1b0c22e813b1c0a33041fd8d9d060a1f822f3c6650cba1b0c2f38d828c3b0f5c1e98de881271b0403e805b2366024a137c0710d8210641c0801f082a1b2c15782590186033c8a0409380fa016c3608525012609bc591807d08ba38121fec0af07930304164433388ca0af4314426f80fa016c3608525027711742328e1a812701f404986c100b646ca049c07d0276316c03e809303b749cc199413980b6479a049c1db0556067c03e833300de019402780a50d860ab493883fb04de09cc13a81ef012637c439188450de61c84421871500ca013c6ae8cbd006a04e2049c065009e029439188450de61c8442187150792) (q (ReplayFast.packedGroup 6 0x1bc88f427180de09c218bc6c3062d1abe33e86ae89ef1b0427b44f98d8213e227dc6c109f513d636084f48227015c089408f80d6023a046c06b0119164633f85908b3319fc2cc45958cfe16522cbc67f0b2d1ac633e86b08d6b19f435a46b38cfa1aca18cc6c306310c56361831482af01b40ab415580da05520adc06d02b500ee1fb803a8e87016c64a474180b6324239dc05b190d1ce602d8c828e6b016c63a473380b631c2395c05b18d91c9e02d8c688e4b016c632472380b63262390c2bf24611c6e30686e48e1f09d411446f980ca03740b0813e8de310e423d462d8ef606264118770830f062437181868c3b18740b181611dbd187678681651ec517a60cf805305e249a21dac58d07690fee29d8231835e148a070c7ef0f2d00ee03d879b00f60ac4361834b01c208c403491ad032606dc0dd927107f609d402d803b18d903862f4814700f60ac48df86c1186201ec361834b037603822f4c07b237e0ac4361834b017e364c2f686291b9500ee02d8c6f18e244b46398c6501be00ec0b180c900ee050438a85e590861d0211fc059004e08fa255c0db0215091e14e807d819e0b3203dc07d026a051c03d927300b6322463b82470bda326a137c0290771057603681b5057501ee03e806d0d821b0c03d81a902ba009c13786c3248d09be03e807b00b631fc0d491b9026a051c8ca826f057b016c63e426f86d609bc02d86cd0d9631d46448c6d18ee0bc41ff85ed15ca326c92b844680f70bcc03e8135028e465402d86c118ea32246388c6d00a60a9c034819905e2091c64d84530bda31dc920927107f609d46398c65019200ec03d83ff160d050e02c884680fb12b417984ab028649cc03e421783fe0af203ec6c1042e01f215ec2bd2391138e0ff822e8957016c63f805b191212ac0a1927300b6326c5918c76895712ac19981428957016c63f84ab037912b602d8c6e88330ae43164217a25e04ea0dec05b191101f602d807d18ed029639380a48287016c637805b18fe016c6448419028606f436786cd095a138c0d7821724e20fec0c6806500b61b0463a8c6d193631c46398c6500a60bc4229803b02c603244db91f707fe26ba10bc4ad0832085a271c4ad00b61b0463a8c6d225a0bc458344ad837a06ac0dc84ab80b61b3c366912d192a31c46598c7707f6063462c8c64883347140de441589ae155a179c05b18fd085e02d821718ed0bb602d8c9a84b3185c58d41bd8d8606f403782ad04e60074123813b04b20aee06b826188ba030a12cc65d0cca16e402d86c118ea326c643912d0fc1091e92b813a80f747d403d4217860a016c3618c7518da1bc464d41bd827206f48f4805b0cca19743618c7518fe322464d83050bda16e42718c86837b495c693927924ae04e46ea8e05095a0c14272896a8277016c646413980b631da070c4e51b8d01f6182912d12d5017640d873280b7105402e814700b61b0436181bd00fa3474176806d02ba00a407085ed1ba2106422d8dd481c301f407082ad1b2901f60de805b027201f493982af095604ea03ec13900ba016c36086c3042e01f403884191a4600a40ae407d842e06f40a1813900b61b0417984ab0a4a0ab436086c300da016c0ae80d9232a01740a3804f00fa091c12c8d991afe34140fc82f102161cec40d875d0c2e08ea12cc6c10d8601b402d815d01b2465402e8147009e01a422985ed1ada33e4178810b0e76206c39380a50196031c69891b9195d091e02e807d0d821b0c036805b02ba03648ca804f1b4a389437c806725221cec40d87270bca029210bc13900b61b04292865d037a19942dc81430272017402d804f0d8201f410b8071083200a41ba83810e12347c69591ff07a6115c1e3898b0f5e20cc39280a5018e0aec3af8ca2842f19740de86650b72050c09c805d028e016c62d8259232a12ac156821700ce091c2f692051c12098468242478d821b0c036805b02ba03648ca805d00fa343c1238d9105e248342f2c0cb018e17a212cc65d0cca16e402e805b1a4e34ac68a825901ae168c03782ad1312030a255c6cf0d9a1b0436185e484b301748f441398272030405d81bd24e612ac09d41db80ce483209dc05d028e016c6938d2b04b248da09cc05d0276030405a814700b61b04361813903b6348c0ae802704e636642f68df104b237d209dc0c1016a01740a3805b0d821b0c22e813b08c2349c702815d0bda009c1398d9c827319740de86650b72030402e805b0272096470d8d271b06384c2d191951a1209862578c188273017403e81bd0286030405a814700b61b0436182f3232a057401380d904e604e406580c7042e17a42f68d3d237232fa10bc65d0cca16e4130821685e701740a38d2b1a2a0bcc91b4139889a01740a3804f0272019c052872510661ce437c85ed1afe187468246f9809e343c30e8d908273113406080b5009e04e46b68cf900d20bc405291d5242912ae36086c3016a016c255461d85e2042a2f4cd4b23723322130cda50b4635b210bcd6d19f20bc458c41bda4ae37541598629037a495c02e86c1042e349c256919504c2342210bc05d08ca01f422680bb016a495c15d82b300b6013c36086c3042e348c03382a3232a05740528d0301b21c944198739021617a41788d7c837b495c0de8dd48bcb01b48d2815d00360394201c5e5018506f615992570576) (ReplayFast.packedGroup 6 0x34c0d680c29ec70dac1634f0d855a0b226eac6011ba9389624384e88b0315742c0492f9c4a243c1cc892e9c4b0e6c1ca891a9c471d8c8874e1b8c62384e382883c9c2313942024e0b833a037c09f4e09a4d601da702c7f91051317e01f8c5e9c0701bc15b80c28e5f0f6c24a805f0e5e0402700c0f10689024e02880929bfb036c0b28df9833a04fc940810c9beb02bc0568628812b165c306860f012937c60d88deb81d6044a6f4c19723b2043a6aec1b3062235726f0c297059f033c04842c7859e02b4163479fa2ee1e7a6eec507011606426edc5510aa6135c23d4dd989b21ada6ebcc8d0aad37562ad857c9ba3121425c84989b9f136428285509b9b1ba43724dc7856e0d226dfc0d108f936de3748db585fa1aca6d4c57b0ff6204a1ddc67b0fdd0ec61d88017077536963f787050c6d368e06880909b4301142188d9f87020eca6cec6af0cbe164a6ccc2d30efe0b8a6cbc66d0b2d36563e888289b2717ec6964d918f961ffc2bd864b092d363624287cb092d34be3018d2e9b1305440c74d858f9a125a6c1c7ef101e17d26bfc4bd1ace12626bec1e706e535e62808d6c9aeb1fd42954d6d82a213da6b5c5690059359e3e8883f0d31357e3e684989abb0adc1a34d59906e1a626abc8390932190434c4d558c0610826a7c5690ace00b26a6c4c7093203dc0c881bf0a61352e031806704f9351e18f86e49a8307940ec80c282d703ec0b54d3d897a34a269dc6c70c7a1a6269cc78305aa482c1844d358ec61a52699c7c50fc934c616a83089a5f01a403184209a5b01a40338d269a531d8c34c416980ca018c0e281689a4f15742fa4d1f890e13aa68ec2b7062248b268dc0130451344e2839173064a030c035818c9a2313fc27d47b98b4a20343dc4c7f839231fc03b4d0f808a023a686c047045d09860d780d504c1342e02884af1086456c0884d09a3961c52682c67f045d340e28281909a0300dc1e983c7094e017a67ec2b319f7117c3134cf9836203ac0aa4cf58c2211222aac4d70a9f155436a854e99e70ac41644cf180ee31fc0e54ce983460bc40854ce782aa33bc07984f499c30b24060847a99bb02ac164484f87da213a66cc0d70591334e26f851c99a311742914ccf8a9211da666c2b106b63322665c38307650dc60c08ccb06d30dc41b486e4999705fc2a282cd059e0304045847c96730a5c59c4cc981ae0b3264cc0d319312c860238b21103533161b286e49983017c65bd26b00f132d68c3834e9967472c8d44ca385660b1264dc0d708f532661af82cc992b0ac41664c91867e030a646c2b103760aea644c3770789321e07181128e4306dc02b87209907072c03c8c7fa4061d4a4b5c383076d1cc6908873123ae25ac02f4c7d805608ba63bc2e318eb1ddc3ce834e98e70434638d15900190a6e14d82990dc931be2cd85e098db12bc0884c698e5246a2632c53708fd317e24a810098bb45941144c5b821a4a040a0405d80ba003262cc01d045130ae1808340967f1bec3ba4b39887a0242591c58d076d2c8601381069383034421c809093231dac12f496b820212ec08643858d8e1e8c1a84383870a0e0c33848c980860a6c220809090ab20a43fc852a90a7035423c48518f8e20a2427c6ad0bc1213600b9142909703248fb484980ce499a423c0691381145622c8514908b015490c484388a247aa41dc06324d920ce2dd916090631b0c8b1482f81a644da255c197095520b60cb91de8bd7018c2f548278d7e45fa411c05b2259206e0238228902b015c8ab405f809e017a2fac6bb0be917ce35d85f28be31aec2f844e78d7a139a2bfc6770afd160633b8580827f019409f407f80c601fa12fc06704bd05060328140828b01940a243c780aa0f1a03bc06300ed101e0348406878b01541e243cb80aa0f2a11dc053047504460288110821b0144086410f80a2043a085c05102151016034840480f3018c03c42e78cf60b9a172c67b05c90ba633d82e8893719e424d449f8cf2127a24ec6790939126633c849885c719ec171426380ce098a204c06908111a5e33a869689d71af427544e98d7a13a2184c6bf06110c1e35f83068d3719d434d44978cf2125a2c1c6770b0515ee33b857a8afb19dc2be4801907620b23ebc83b0fad1e1641d87848ff720ec40047db9096209a3e0c84b0f811db6425876c8e93212c3a446f790661bda3dbc8330fb51cc641987308e53210c39446ef90861bba3d2c8430f6d1e8e3d287a28f1f1e943c7477f8f4a1dfa3b9c7a50ee51d3e3d2874e8ff31fec3fc47e78ff61f9a3e8c7fb0fa11f1e3fd87c68e9b1fec3a6480f90462052406c82310191f1641187c48f6b208c3da48039046200a37dc8550df5202642a880e8fe3215440447998f321fc23f6c81b0fd91f7640d87dc8eaf206c3ab46f3908a1bca3d4c8450f511b1e42986c690532144363482790921b1a3f7c84f0d8d1f8642686c68ca320c432847b9905e194237dc8290ca1003637d800c8def1bdc00646f38de60032377c6ef00191be60ca86f88f5f01644c847ab8cf6490a3cdc6bd24c91e5e037916c8f2b01bc8b746b78cfa1ada3b8c67d22891d9e33e91468ebb035489d441180e2104204ac06b0129024603580908b2719fc2c9441380e2104a20bc071082d090e02c824284830164120427380de09ca135c06f04d509b6037826c8eb7))))) (q (q (q (ReplayFast.packedGroup 6 0x236e280815103151fde2fd86bb22411e1605c80a90599170e28086e4878301641e085c32072093473d45c380b2092c1278e808783016476081c7a126092482c41c180b2070448e896d128a255446d84850d1a14ac3fa87f70f961f5c24b84b107a20f4c74141c180b2015c484891512a221644698903115e170c34582d3203a3f1c8458f790a56071c0e080db07821fdc049878506620be2484c909122e244c449c8930a55242602c85c30786422a449c4850fea1fdc3bb87cb0fae125c8c4838d1196229c16982e30426087c10d891b1126183c2cc44b392da251446d89090a561fdc3fe87d70f460d3c4aa84850d1a0bc425951f780b247662b285b4a3ab3a34124903ea377003c00e822e91bf237c6ba47f38a561f543f951a5a17e457605d80a908fd449e36e91d4a1770c7c18b509f8a02064283fc377079e0f12277c4ef068941f6046809120f70c84893507789ca0512831c19d01be0442830c3890ce13ffe150823a9fdb01241dc4c5b833a037c0b08c5a9f7f35044904fa7901e1f9277cc135060d15c633b87750efe1bec42085710d29224e44991891115363e02b899783d604aa4c7c6c3063a1b924c6c6eb22b9261e1cc897d8aba15ea4b0c6410c86478a490c5050aa5247e2e2891f100615f431f864d0d2e462c173491f8ef620f417386430d2d06b60d68e0291ff180410f82e70ef61df440187d10afa192c24c48df8c0213142e383991b21237640f8636917b1b8436f818d0316010404848b78aca3be2428c851220d17c630b855f0be11ee61d283ad005909be009826e8b0f22f42c387b8913f1ffc40f86308f7323744be88ff0d7e237c44f85f90cf620823bcc67b0ef1161e4c688ff05ae18748d488bd116e19f4059802323921afc19191f7016a01ac010806f0d1608dc48f860f0c4e258414e82e11e8e16342ed85870ce2120c49086170abe363c3dc49219242261673e906707a641a248fc2370c3a22dc48f8961816a02cc313861d11fe22f445b802323923fb4058806f069626143508987132e258430b9062930f3efc83f907720f6185c252895692c301b4182906f12c23e9c2528ffa930b01bc03690611ffe0c1483e491f8dd23d1c35984db0bbd22de45e80b311fe46a4191861d016a01ac037891f0bba183c313829d042622da472d05d20d617b483a48b78166008c8e488b7130e23944c782370c2e41d245bd2010d2e20dc41e8777234e1eac44f9103116d247e45e861d016a02cc038806f123e427c85d8627130a17b4866491f917a02cc30e80b50c4e02cc01191c9123e43344bec61711bd247e11b9072917b173c45e85bb0c3a17442e08987123e136c3b348bd917a1a3c2e7899c917b173c30e85bb1e8e23fc35f91a9064601ac03788e505ae17244be860f131e0a7445e85f9042619ec7834f518d1e3d1e37486b09e0f1f848bb82e29e071f6c32384989df3175c2c84eed8d16157c8904d8580e201b428084f89aaf0e346c248f98046472247ace050a5923a623785568ca31944462c7d1092d21e628384468c3b3fb417e899d10f21872451c2e50efe210434c488981ee355a43cc8e90d0e02cc01191c906d60d6c035806d1146061c44488789147228c8dd48798d7e21e42fc91f491471a1c35f80b5016602c400c806d1a263c1c8fa48899e063be41828f5090c7200c3bd461da34a222447a8fed05fa267446288a310c61a1c059806b004601b48e485cf23e220f48d387050c3a084c1ad836b04a23be47a882f11e8e05840b28eec8c3b228c431832300e201ac037829d06b60dac2fb8f031ea223e430e85cf0bda18c247ac2fd133a23148d28889114646ea479c2d305c9228e8f591d911ea084c90480f711460b4c173877f108223ca904c06b00da0dac0c351eb864a01ac03691eaa40b03dc0c748f3a21e130447951fd84360b4c8fe82e2a34b02cc13a91a49ea301ac0368f511df14806343868311b91de63bc87aaa3ff20dc3bb87aaa3fb1dfc42091f0a3f71a1c8fa4f5d907247c27a9c55d0af93c0e0378f531e06058c0b28f5c9e073d4c035806f1daa058478151f7816602c4038834b00f547d633a876323e3173c34b51eb8a0a079c0c64d578cea131c41487e10fa2355a8f4c5c90af947961ff84e69e93121c24c4f479e8e3b2c0b18f48a3c712648f0c2e523bf1dfc3e951d9864a01ac037806d053a0dac36f818c9ea33d441788f471f4a059c7754fed8162008408945a78b4e19c27a8c06b00da3fb47a881671de94756682829c904320843f74fef8fde200c2bd4f5380d601bc0368ef71fde059c7a9517f8166029c1664ff18022008c1174f5f8fde1c143194f078bf2180c49b4ef980d601b477c917f1ebe05947834ef99df23fc28e8c6031051473e14982c89eab1dfc7aa51cd907e443a8dec47f088d46ee0108011020d46e6018805f24d617aa8dac1df06e546ce035806d0a0a46b60f0818c8e0f1c1c24c51a98166469605382c89abf357c3f051919b2a125a8c3c7ff0fb619142be4f5590821a5a77ccf5502ce3be28bfc16102c63b62120c2af048145be0228090841b08341078670a2db19c4107915e848307fc12051639b460c9c0475157815611f28a3c44f06f60f2c6568408a28b014c0f886eea287114c1bd85a30795450603484510e5144ee2948ebea26f033c1438090a25b06cc1888154a23f) (ReplayFast.packedGroup 6 0x40246fb8059211242c429a927100b602e400e824920a2206c686860f248b49a437250ef8b6e0dfc17b8955201214fc02b90ef026124be05d80a9125d43be4aa83db0b6e0dfc17b90090a6a49c402d83cd017602e4054847b21de377c664836586ca4912877c0a9079a02ec23d85b706fe0bdc4aa90090a6a49c4869843721dd49be26184bb128d43ce00d800f020d43be02d86e521c30d943c25009a4e20f3487990b307b6438487790b92011255617b85b706fe25547568ebd1d220f341e78ea724de49c63758784a4df3aa409085569d53007c0078503076525561bf85b705ee3aa402b853f02620f3405d80a912aa11ea936ce6b23cf0c7c0aa49558b6e0dfc17b8ea912aa479c935cc8f190a0f3c6405255817249a28f3d1e70172495429e926986ca332292ac0b90152490a922c6e5248718441645227817202a417e82cca3cf02ec05b91e692ab0f3486984370b6e0dfc17b8ea912aa06f41b2853ca1a7007c007867f076d3aa61e680b91d8a3a5475883cf1d7e3aa485c90090dd6332285cc01f001e425e21a83b2a01304842a8492f886e11ea17bc5b706fe0bdc4978537024a3a524a1c0b901520b220dec0bb003e179c01dc03b037924be17b900906fd24a64978929072e250a804c1251d210bde2db837f05ee0f4c1c690970a6e402284bc125241d0bde2db837f079a016417b8537024a429c8579057a0da0f648608b232431409600f800f076e18341d942f785ee0494091902485ef0bdc804c12521650bde1e683d920ae150c2a382f69f9f333486942f785ee04948554f2f88f618342f142f78196016c02c8057009a007c00783b7076619fc306841b084a10e43728125240240248388fcf21723cbc06f819d05ed415e02c90e7212243fc591824920ad16de84b85b6a4370f3426e5219849241022dbc5b7038225bc1e680bb0152250426492550b6e07044b78941099248641e680bb01520f6490d9227017602a402c8b2308fe4154847521b87a60f3405d80a908fe439290cc5b7038225bc1e680bb015225042649097248547de32182e4a20320dc3bb88f2a09f0bc486a4fa3a48a3e86124904e9a03016484343dfa1da0f7c878437f86fe34047c84f95906e1f2c24f4e39803e003c1d94d0186fe3e5402b8c650a6e14fc0954c65879a45721bfc3cd017602a471c83d907ae0dfc7d08f9d18ca3e8a1bfce39079a486c1e68e3907a60f5c02c837f1a023dcc90c8f869a0314dc7c48059164634021bfc0591eee3e2c59182491ed90df605d80a908f50bde22781fd82c647da0fdc1fd03f61bea177c5a3055247bc8f683cb00160dfc1be920d05ee0bbc34a86fb106938e672580571c7238fc2db91011c76049c72484a51c8e14fc4a851019c96015c0df812b212e14dc72345b7879a02ec05485270b6e4404932c47f1c8d440629381c122024992933c3d11d4d49962db83cd017602a4932847f1d21499609285b7017602a41e6925588fe3af2929c55d0bf615f2928c5650b25492e00d800f0a0e041a924c5e30bc215942cb5237817202a42f192158c1e0b22425c065109516de2db9237024a485291ecca70eb148de91e83d707a648dc2db83cd017602a402c801d08fe491e84790e5248a41561249054a48b1634686523d838244041e680bb0152490a91bc5b7242a0f3405d80a9246e48f41ef8125248711fc876523d8382440409290f4a46f0f5c1ec85b7242a0f3405d80a9024a489e23f90fc8b6f0f3405d80a9244e16dc1ec922f88fe3e72916c77705d116de1e680bb015248b22d9c5b70cbe16ca913c3cd017602a4913922d88fe3e42913c3cd24370f4c8ae8f8700b23dcc90ccb2304923da266dc01f001e19fc1db8cdaa42b0f3405d80a9242a11fc7bf5215a432048c1e680bb015248540e09100a433015c84b8130a42b11fc85e520fa15e48261e990a69647007c0078b22a403006c0078175020d46ee2c691baa3ef018c01880790e321c548eb8729046a042a7f9d1f71fe6059478551f782ce058477d51a5852a0b126f4c2f1054e37a2880c4cb097e256287dc6110116112a84bc3cd20b7070426e505986f610127f4c0b70036055c83d83449ccb20dc717c77705c538b67168e2f02ca3992716c16702c238b27e3c2230c12160a7bac32111b53dae01b805f07421ea43864e7b890a46224a2c945122537762e88eb29bab183c3724d019eea09247b54c77890a125a4c9c2d318ed25b63ce8354923b0ddc68041c18fee070248bc91d122e12ec4a8491d8972131448a48d79baa224e43182e28383070402c800f003a257448e8893212e0934124910120b608bc2ed88d69127015c4b68fe912aa0bf4449496d91260bf44ae84a521de255605c8cc8923b015c7628e61094a3ac2449c1c10fee224a46bc057017602a423f90fb1fd243bc1eb84a51229224e02b8059218a42fc8598fcf20e21294449868f12aa08dc469489381721acc3748cc88fef02ec05b8522896708ec8cf81108383070435680bb016e136c29191a4838312dc26d891d05fa1a9409281271126239c0e087f712b9070625981c08fef1a3402c91f70b6a15644a588c11302264c33c848505a61fda449c59b038208dc46b88d11126234a48ec96d016e02ec29184db123a42ca4b6c0bb0172016434786290b6d251643380fb114d2476492898907862572484c3271bb9)) (q (ReplayFast.packedGroup 6 0x3d3472083d11c9a13646734dab8a8636c2633c0571cb924a61e68928929f07f4177836918ce0bdc4a78dab0dca151c6d8c1251c8d253e28480bb016e015c00f801b0d821cac2f38709095e208c4a74c67824a319a673c6d30dbe339c2a94cdf879a015c3958c6b1cae0f4472e8e630a86151c3568cde9b5736ac1e881251c8136ae6d58db10dc61b7436786e1001e00743568229131a0bfa6d5c6e1079a36ac6d8c1251c9936be6628cc886ff0bbc1b480591cfa049471e42ef86d20164177837f20d204947b84cdf99ce1b921bfc2ef00b60da41bf8daf1bd2150c2a38cdf1efa36c437290f3001e0074193822923a9337e2a180b9024a332466f805b198937a66328daf85de0da485781251f2136ae356924886ff0dfc0fe83cd017602e4054920f248611ea1bfc37f07ba0bbc6d580b9015209248e790529b570da41e686ad246d339e05d80a91e5d336e2a4915c90b315942c8437f83fa0bbc1b490a3024a3e12177c3d907a60bdc0fe8369079a02ec0548ce706fe483c23f805920ce36bc6d584af034a115425b804d0a92408426c80cb10b22564177869b1c2618d21bfc3cd06d207f41e983d906fe049466d8f8d1f1e45747c34ce780ae3f240928f4a86ff0f341b481fd07a60dfc09281fd079a02ec054847b241d0dfe05d80a908f63e1a0fec3cd003e003c1d9837f06d204940fe472780ae066c0d28e5283fb106c17b8e4908aa0dfc1e690d306d2142405c80b70152016402687271eb2140c7a781a5095e3e4c72283d91f3a3de44978425087215242a38f991dce3d9c3728069018e07f46f48f5b1f060c3466282cb1212339a722c1a508aa02ec05c8059009a391c71e8f571c9a109421c85490b4239147148e3b108603248f691ef055218a47274f9386d20dfc7ac83cd21a63e3e28186ad0e4e3d8691b8f649e9f140c39383cd21a602e402b8f4f125e151c9224f598e4e0bdc724845506fe0f34869836900ae3d841ec8f8f22ba3d3c0d28f591dc210fc220c4411ec93d6639383cd21a6457435692371eb23d963c28cc586da33127acc0591ee6015c7a7841b016e013400d850709fe049c0ab8f6503fa3d627c7c0bb015248ba7b0c0bb015249927abc06300d238a42188e449c9339247c8837f1e9b04941b44e4986fe0da417b83cd18ca04942a1873b21a624bc2a386e50a92007c0078f610766390c02b8f4d0196069402c8f710a4e142405b804d0836109421c8f8f1dba114401881fd1eae3924673815f1905392605c80a910370c7429ac31f059507f606581fc86ff0f34869836905ee02ec0548057003e003c1bf8535125e0ecc20d84250872206c7be8fcb215a3cac0d284511c9211fa7c4c77f05d1392674680c700b241a402b8fcb057a01342a4854720461b9490081fd2009206e29a83cd003e003c1d98425125e0dfc15e90d306d20bdc2848057103638fc72a8e8f095e45742a386e52402399c27c84e5129d206e17b8535079a0da405d80a900ae0f647248fd1095e206c23f4e4987b214d41e6836905ee016402b8b2322ba206c2578fbd04923ee240dc38d096e136449e89591f2a1a6a29ac3cd00b242bc82b8e9086ff0f3400f800f0766141c21a801b020e3dfa1b4c3cd003e003c1b4837f0a6a206c84b895592aa3a341ed90a292ab0f5c1e78e8a903714d41bf8369079a3a4c85890b907a642a229ac369079a007c00d800f0a6a140c28283b31036041c4aa4d018d0a1a6240dc01b001e041c40d8e4307b63e1240dc3d7079e390229ac37f06d20f3405d80a900ae11e421a85071036255429a812b05fa44fa4aace491f260f4c7c4481b86d20f341bf80bb0152492c23c4535879a245c937893c83fb037c0fe437f85ee142429a837f1036255487683cd00ae245c7f084a312792556284881b079a255448b84a1127925561ea8059003a3af41e99246903704842a745b78d2e462c1724369879a02ec05c80a9037a0da41bf85b71c86319c72483cf1c823324497881b08fd16de1b4837f037a0f3405c80a90b6e0f4c1eb8cdb1f124574664892f1037263416445b786fe02e402b8f7d02560dac664437f9c8e3e441eb8f9a86d30bdc1bf836921c214d21b4c6dd0dae1b840de8509079a02ec05c80a908fe15441b48cc886ff06f41e680bb0152015c1bf853510363a347498c79079e3a2c2db847e903714d40de83cd017602a402b847f103642c46d883db0b6e428a40dc535079a015c1e983d71a0242a42dbc92f0a8a04c229ace91215e0f5c85e43d586ca45821bfc2f706fe0db43c2437f8a120f3405d80a906fe434c090926b0aa211fc6f983d307ae43921bfc1bd0a121b94090855106fe1e121b2c3d706c90dfe1e6915d06b60f5429a8ebd05fa48dc1bf453588aa016402b804d07ae40cc8478fe721b6032c25788591bd10f561e6915d07aa0f7c17e923687ab142402b8e731d5e44ec72c84a312a10dfe1ea83d71d810d961ec90fc85ef0f3405c837f0b6e0bdc4aa927110360f4c1eb853506ca42f4828d1310aad0d961e683d307ae14d4680927100b6015c1b2892f0dca414492a813086cb340405d80b9015242a4664836508f514d675490eb0a6a4392828c53f02424312804c60904460ba47d1c8630b050df61e6837c9a03434c6f3481b86fe0bdc4aa801d10360f7c68090ed07b63e8c86f481b92aa0bdc87785b706fe) (q (ReplayFast.packedGroup 6 0x423c1ea83cd16464152177c07f072212941778951099608e4913895885df01fc1c883cf05de3a9c2528239079a02e475485d312b21b9c82845d380fe0e4425286f085df07f41c8807f094a0bbc63281e10ba621ba378c4c91279174e25288af01f624f2177c0f705dd0e460fe80f700ae04ac75e807f03fa0f3405d80a9072211fa1eec3550a621fe43d0439181b602dc054801b001e149c29f8ec5034a115425782c50e7e07843cc886f0a1e137c0ab8e6d02ca139471b8eb90856023a11cc3dd1d220f3405d80a9072211fa085c03900c6036c0cb836701921c6438a91d70dee1ca411c810a87230e440fe80f700ae152409744b5817602a4378443f803e003c21f83b287bb01fc1ec805907ba483c83690c1049246ec82043dd80fe0f4c1eb82bd079a02ec05c80a900b20f748548dad20ce092481e82c919920a4c23f854313190f7615e83cd076b24bc86980bb017202a4664847b08fe0b2421a898c871f109423d42c5834a12bc086407f871e0b1403f83cd017602a417a90ae871f07f402b82c501ee04ba162c2c500fd0cd686f83dd21e10b161b5878482ff05fc37241fb87ba377a03fc07f03fa01640fd902320320b144a18291071d0b1602c901900663c2c06382c5066a1c6403b82750e3e0e3e1249012866b015c7d880db00b240648eb8ce9204e333481742c59e16015c7d880db00b2406401980b9016e02a400d815f1fe6055418083b5204e068c15382f119d21cf412480e120260cd41a682c504ea0a0c1c7901e876b006c05b8155060202e4054835b225a407c946838f80b240640fc82a1018e018c1e6804d003e003c92e87690ed61bdc38e82490bd60934809841b071e40c41da902883f712d40fd807f03fa016402b90af210e3f8406d8785069a0d6c82791c68a6b1ab47b044b583f601fc0fe805902be059c8438f3d0dfa3e821f0c01f001e13fc1d94299998a0a621c8c1fd01ee015c09442f7816e02a400d800f02f2479c04641fb83f6065c02b819b1fc607f407b8c650a6e04aa0fdc3cd017602a40fd847e853302e405491a483f701fc0fe80f70152003c17b875503f60a648b18391052a02321c8c0b90152242416442ef80ae04aa14cc299019600cc39d83cd00b2015c1778fc11af6036c398832921110bbe39d80f7079a015c12482ef02560ca62a18de885df003c00e8d051ab507ee03f81fd00661d4c90180f700b2015c02683291a060bbc42b812b096e1364436886f10f619e424286850ba61a5441e88350f6a1f541f084b5072a0e4406d83670de63c6c65d81fa865301fc0fe80cb00661d4c90183cd017602a41948535027a01e238fc00f18b1186605c80a9198a0b1229ac6e30dba1b8439d80b91b5e3caa194c0b9016e02a400d815f1fe6206c0aa42f78a4e01fc0fe80cb017202dc054801b039607440af834d05323fcc0aa853505df02dc0af801b03fa01fc14c8ff302ae13f40b38f2b01ee0f34177892f1e6a0f6c1ee8f3f1e8214dc3568ce685df015c65c873b0dca151c095429982c2057c39d80f7079a02dc05480570036003c047850308720a6417781570652377c17b43298152003c047842b0a061cec1ed83290cb237dc29b84f4865302a4007808f0a0603dc1e6805705ef37a409542ef8e760f34690900b1bd20f6c80742998152057c007808d02c202dc02c801b05320c7c0aa8ff704923fea03fc73b03fa0f3405c80a900ae32147468e5901b60bdc03f8eaf065239cc0cb810d23ae1d541778ead0a8618640648e331bd236ac66291a48c33150c29380571cb2065c642873b039618640b38de91c650d9e0b383668c57019c0fc86f286cf032403c432980fe049c757407f879a02dc054801f001e24f4262849509923a8c1d98917065201fc28181ed05fa25ba194c057096e03dc095407fa04a321439d807f0dca0dbc89f86e712b101fe02b8e5901b6016473f80b700360d9c38f810d0e7a038403f8e6b02aa18ac1808e9d054e0bc419d407f80ae396406d810d0e6e480c00f800f0766106c03f894f1c6501fe01c8dfd02ca01fc18082750651245e1e6893d003e003c24a8ea3076613142838c83122e38cc07b8e730322032430c491783c2245a641c3cd003e003c1d9894f88723ab217bc2f71d5918ae05b801b0c551c7e02b8e59016e006c0d1819d1d3a39ac315c171061a055230cc0571cb2065c06d80591cfe02e405b861903961d543a991d7236e33a474e835706820c0418686f91cd518660b38e33016e02a400d800f02be0584936808c86ff059c64142f79bba07f402b82ef05ee03dc09585bb1d1a12dc1f187b5107a1a6c35680571cb2016473f88e105e2333474e42f780ae396429f85491d62128c75742ef879a02ec054847f1d5907f61e680bb015207f423f82ef1d220bbc17b43699d5a499c76042f79e9a391a0fec2ef06d207f417b8db10a92049471d42f783fa0bbc1b48e6f0a923a420fec37f05de07f41b482f7079a066c4a782bd18f238fc7468e8b08aa0ddc74885430c5618647188de9030643ca30cc71f017602a4026801b00c6032401e8619054e0a8423d8e891d0e106c03c815f02c644b4733462b9d1a015c72a84af08aa02ec05c87b30796166c2d1862b1d31253e1778369129e04947214de98a8e1b946d5c0bb015210f423d494f85ee14240df836903fa0bbc6d5894f079a) (ReplayFast.packedGroup 6 0xe0c186c56d00590bbe1a58349063a457a11cc2070f2d08d607984f3068907f623084f10a41071e31180c10c4904f6303857a8147028c4a084c11279028e26384bd12a101fe1699120809b015c051804d00fe04f41eb83cd0e563f9c1e983b51fb504f602b872b079a397c1e78e5d076a395a051c057009a08e403f80a3027a071c0938e52838f0f3405d80a9003e003c18683cd07a6071c02b81fd024e3eca0fec05719b610d47d741c7879a02ec054847f079a0f4c0e383d900ae1cac177413d8146015c026872b047201fc0fe83cd027a00cc1e983d9038e0ca41a3823522ba0bbe29a8fea846b0f340e380570e561b7c36a84ff1fd208d421a83be846b106c1e6805900ae0bbc7e18feb1de23ea42168b2300c60d9c06e8fe5046a3eea1a3c329079a0d1c21f843b05dd0d1e1e680bb015211fc1e683d3038e015c395844105dd0ca61e680bb0152007c007830d88f20ecc17742f78a0e064209ec04d00ae028c6328e5c8147013411c807f03fa0f341a382f707a6028c0e380330a8614dc2a385490a4e015c39580bb01521b94194892f1f5e3f7477780cb033604f41bf41c780ae434c67f40a38a6e152405c80b700ae071c18681950332066c7d580a31fad0c3602b80b9016e3ed40d081a71f4a3eb4051c30d0145071e1ec854900ae0f341ab81c71f6d0d5e1ec83d3079a015c1ab837d077f071c7ef437d80ae12d40e38ef286af032c019852706fe106c1be42f7868e14dc2a48057009a1cac11c807f03fa0f346358e531cc21c9c1ab829505ee0efc71542f788aa015c054800f096a458c17b8e57083610ac72883771cb603740b084e5080a46ac0a043bf80ae01341a3807f04720d5c2a485371cc21c9c72985430a4e07f401c80c902ce0efc13a8cf0877f013402b8c6b0e56186411c4357879a1b844978cde868f015c0268e5d079a01fc02682ef00ae01641ec8feb1f862c8c1248fba85df015c63383d31fb107de243849682171f2c3fa8530811b00e41bf404d85de07f411c807f011a07dc085804c846b1c541bd914483eb007c00783b3204a111a051c357068d013609383cd00b2013400f800f046a07d47408e750146106c1d943bd9c0a14c2051c03900c6036c0cb80c901460d9a11ac1f504690a6629b8cd283eb0f3486981f4846b0efc1e690d3024e036c02c8eb71d0239d471a844f06f6065c21f8235021a1cfc3d983cb0b4214d47604235877e12bc75f905b087e434c29c902505321b92085c1f7079a007c00783b3079a07dc00f80bb0bce434c11c842d085e3d92051c7192406475c11a810d01460ef408543d589e2055a14ac54305290f061148596877f02e405b91a300f50a562a386e4846b1cdc93b83bf021907de04682ef0472049c03f81fd079a07dc73a8369032e1ab491b89430f0a492413a834d052238d401c8167019231fa0fbc3cd038e07dc0fac3cd038e049c05d80a908f611fc4a185430a6e151c26c861103e907de64b83d1190107d60de80b9016e02a400d8cc50dca0b2c1938295063e0554716887b10de12bc2e68ec6838f06f405d80b901521ab4664923708fe178c16485430cfe2632046c08d038e01fc1ec83d300b60bbc11c8127079a02ec05c80a903ea34dc81686ad199248dc23f8543198907d602d83cd21a624bc71c84351ec902360e382ef079a02ec054808d0a8611fa046c1c700fe0f4c0fe82ef04720f3405d80a9011a11fc0cb80cb0066036c05c801f001e149c29b823503ea0ecc20d837f03ee0b146748ccd1e6507de06580b9015207da0fac19701b607d48eb875503a20e461a68cc8846b149c0cb80cb017202a425a81f503ef475c3aa81d1069a0b320fac2c519d23f3a046c1970196071c03f83d907a607f401982ef01b60f3402c915d0a6e151c26c81f5011a0b1425a9082811b149c065805b0152016400791d70eaa072c0af808f011a10f421c90851aee0a6c92441f585de14dc293819703fa036c03f805903ea3c64841816719660b120fac2ef0a6e149c0cb84b703fa036c03f83cd00b2013400f800f0766106c212823507222c8c1bf8cab19523c747908f11089e0dec25782c512b21cdc39f869b194e1bcc3d98837080a07dc0fa884309c21a0c415439181b63c8c84d83671a120b1211ac06300d23c720e3c07f03fa0bbc11c81270722174c37881c7079a0f4c1ea8533046a0f02299c3cd07a60f541ec805b015214cc87488c905221862299c3cd07a60f5411ac05b0a69071e1e983d9038e08d479c91bb1e8908d61ec83d300b208d484991bb210108d60b38063019600cc026800f003a08d439b92030e1e01da11ac197019600cc06d84ab105a08d411983bd077e46ba0e3c3d900b214cc0e346f187a60f6402c902b203640d48dd86f08ba707f403f823905de0e441ec83d3024e0f3402c85d32056406c81a8b230de3092480a45d380fe0f6417781fd01b60f342e9843f0de20b1482d46f1803e003c1d9841b0066016439b920306ce3c7c7a2824916463c4a2e9c2ef047201fc1e983d921d214ce356921a87230f4c09383cd017602dc00f801b072213f42818ea90a0a14cc0ab84112056439c80690e3095e139462d439189b20f341e983d90f0a0f5402d839087ab434c6f14391998a3d8481290e885df07f407b82ef1b1e1e12177c3cd017602a423f807f05de0f5c1e990e500b2)))) (q (q (ReplayFast.packedGroup 6 0x190c4494e61844639827c1ca490c12313a7bed109183d3dc61118f4e9ecf457c18b82b704d93d9633a8e23162d3d8633a8d289ebb1a0c3428c189a6b19d469a4f5b86560c627acc0f711e53d5e10d8a389e9f19ec7304f4d8cf62fcc71f8a2299ff33fc13647038e061a5a7a2c48d17b13d068848a8492fb1a0c3428c16918b25f4402c8c510093cf633c87da9e7345444be4f3395ca34245e54cff8ad233fa78cc77f1e313cbe1cd8eb09e5713141cc84969e471b0c83d4f218bfe20a278ec4871d613566169882b1ab13c6e8bb8f198c860b8a789c4bd181938fe1118e3e9e23194c32b85ae9e1709546934ef3a3c2127a211c6bb08453bc63f888349ad716642c983af1ad53bbe6ef8be49d8f218c1744ec5864213fc20581510de213dc335866f10620c5c2cb82b7086209b40c68eaf003a06b2760c66d10613afe10985929d7332ac6e84eb7890a35b66b688f296ff12f42648b7e9d6319e48c84e3d9c7a443a732c2d31cca1a62757c08303ba0632754c1bf06a93a2e1118e8785a60b8a216c4950b01108e1cd85fd0cf220a43f0892f0f8e1fec211827708591bc628083210de139d61c390609ce73e243634e6f863a342a736c4bd098e3012735c22305d1284e2fd8a1293d717fc2fe89ea84e318640388271064205440c680c1017e45e40ef83489cc336643634e5f94922c6c1118de89cb7396c3048607142d396e51e860b1785284e2ff85fd142539662638e5581f635da729c043011d394643182e69aef25846bb4e4f897a2a5a726c4dd20dd392622d84129c8b1df43bf87d10d8e191c24e494f929e1272721c67b1a5136566ca849e9b9f373c61c4e4185fe04a271fc6bb0aba17ec8a8857c9c7b0b4c7324d478d86351a71dc45b08fd38e634785b89c6f0bac22d844a9c6b00a41754e338646342a718c04d1249248e02689229c5b49242cc48958d0a2252715c2ad04e53816013802904e603041754dad817a02fc6d64d758f0e35d26fecf5d102537e624288009bd30b4c1734d4d87521caa238c4710185007e00f8d4c9bc719f437386e487f30fe434c4ddf89822f526eec6851829349e2fd8d269b9f12e46094dcd81ee24226d8c1d5018536be0a4818c9a9b02ec17547198a0e20dc41f87cb0ff2353231dc7d1100918e638c86390c7617d47d384ea8e331e0c63387df0e31083e10782010b2536b6139802b05d52e0e25e84c9170536ae25e8c089b070ea445b4d7f871a16426bdc1b101d6055a6bbc69912a320dc3bb87cb12a135b68ef84989ab7084c1c685969a73035423f4d37906e1a6a698c7db0fc220dc8bb91f70d2d34962ea85651a4934b607d82e890b3175442c4d2b9b2a1272085cb6913ce2fe40858c1c9a4b1a3c2d74d23a2ee0ba23cfc4c109962dd21bec0fb0f3d0d961b2837c8f93121c68f87c9092d34866c888368f3f0714479879f06a9339e2428ce69a2f005c1174cdf890a337a68ac4c7093d10fe21f81309a1719f46e64d0985a63bb2682c61717e933fe100859699e317e46d2410b897203ec0e2810b1ba133a623784d50a99339e07d8cdf8d0a35fa66dc04b089532ee1d5844a996744048874cab8fa61dfc4794ca9875e089c2cb4c838cea19e45484c7f8352030a184c64d061131ae1d7844a98cf1aec6c148a7809a229a632c2ad0599316e41b869490cf01344334c59809a244a5c2c677125d206e2e3881a967316e42ee4b2381ca041a4c3c4c5098e12e45c249418bf225024acc1a903d924be35d85fb125d254624c894f8c9e0b924a1c6bf1a71250630089de925f15746c1491f8c02313248bc7630d35235e26384b91535232626284c714e5227e35d8ab8912b1304694487b8c0217e4557486f8b7a235a436c6c320f9215e0648cf0811b032404648498db2449a423c601123d211606581ca9087069468545398c0214e2216c5fb085918ae029862a90770f649334833834241da40dc5fb130d1f560f08dce8f430ac488f479981be37e23cbc2a310911dbe22788468a2b069c28a4769854a21123adc05510851cc6018883a8e1f140438741fd836a07f21eac1b507a91cae28390fa8e4f0acc89845818bf616022f8c5f90be11c7e06891628bd7034459c44ab80a212aa2e6c0c70bd504de03280691a4a348c0338d1724e6345409b8d2b0cca19742e6415b8d821b0c0ad802919de02fc17581b300f50d1e0da83468e3b0ad43ad46198c321c74048427198c2104c01583871ada09c238ec015002e09b406084128e33192c275470f82a213e2378c1510c4b13dc337915e8c4701940338d308c3302b4057826d0056104a2e9c4650572030a2e6c5a30b72262a2a1c8c30a8626522bdc22304fd15b60f389208a8717dc2a186bb0cf601a403187ef0f8a10822a1c5430c1a24ea2a3d11704f9150e4c185f70ada151c3088543126915b62fb806700c6088c13f876f22ee1dcc33d82e30c921b1a2a3c5f7112a150e696855d10261fec29cc21f23d114d640b877304f914ce157824489df009c009822e89c318042bd44b58c6e384c34d4441a33a017a21fcc87026510662318418887707e47ff442f808e041a216c39b0b010f7e2fc86030c022f0a1dfc60514410ed65cc861717350d961b2883286ff457c141883086fb3b041b2c36507bd0d9e2e885cf17250d5e300889f0b050d1e07984ee845b080411643298ce2) (ReplayFast.packedGroup 6 0x125c20f8d158f8a1f3a4fdc2131f5523262fb89fb0d0e356a3cfc687119104fe3cf813f1a2a28646198bd1173a33fe2628cfe9a2b285c68a49fb9a52182c2fe89fa9ab7121c33d82d30d3220dc3bb87cb10560b8c0fb85591ab534a657085ff13e934562638b771f4a2c1c2638fa51e3a2b941ca8ad6827f1e7c54d813e9193359c0fb413f91923112006c13f0e8e00323cfcbeb141a1e7a689d16b0d311e7e5fd879f16ee3e945794a0d941a182c2fe8a20941b2e8c2ff8a0c94ff0ca44188f670b2e00544f6c6df019927ae4f58a7f13d933fe1ca8f1c819b062c0c780cd012131ae243911297d3005401583b297c31af435d8c2297b30ca4418859296ef1aec7ca48c99722309446484c91e39190e69d877f05c619243218d2895372a6c2fe85ff14212a6e5de860b146d29ae32482e291932efc1ca8b90893715a42b38ff288cf0c84194860d0b22164c1d391651fe50efe2fc83be88871af435d8bde8783141c306808718d50d76283860d002e021c1d78e36865319b42b48f66841f083c5398a9b1551083e10788c90996299a107ca6b09922a2200fc321003e0544194836f0a0e183429180b50176102c232835d1a220e9c1d483af0cc219ac3378491005a457c11c820f0b7217821b7c0b11f750d7622e840b08850ca63068ec50e1d07d60358071014e02d48de4083890a3ac200fc3c1075213747dc832919fe020c00f835d08cd007e1d783a9074e141c306832100320dbc18a831905ba0b7c7f5817322aa02a400f847f03e9119e0ef846700ae04c2233c1df08ce01b405880b3016a344a233c3af074e1834190836f1fd62fa48af43298a360f041d4898709ba3ee4283860d0cfe1b0c19486ed15563ffc66290c4865316ec1e083a9130e13741d783a71f720c8467f808303be119c1ae80190652198c3408317026a126a00cc06d00323fda4c3cb77130e1e7c80f449b810603dc33d83c1071a126c68a8fa1185e36545f08d7517b1345634c88370f9634545fc8c878bf212d224dc08301ee0f041c68c450d3220dc3e58beb0936193c4514467875e0e9c2334be99be204c2233c32108ce04c402b8df11fed119e19f8c870261020e30683c1074e0ebc19085071fd2020c1b78cff1f72119c1ae83150cda0b74114859288cf141c1908d9686df083c5f440838642141c7f48cff0a360f041d783a9074e3ee42c2858d1f9e0dbc1ae818b03223f840a480831b4210e419486630d2216a418a846704222fa2194c585065217827e7c3c10642141c67f8d97875213746cb43299f9e3fcc00d849306513f3e01384931f9d3f8602c8239171f3fac18a4211803a084413480c2865319fc7e7832922aa016405c8b7f8c5216e25bbcb7716fe2e3a6cbc1df031637c40964be99ff63fca5bbcbd317d2130c5bb4cff8dda3ee2605c06d00463d9a5c7cb8f0976302a1e0cfb91fc21bb430683c10a0e38dc035808719fe40646c18fb90642077c34890211f9e015c00f844320460d7418a82291b2d408e190813102520fb40b985910cda3d9a810c5070c1a38dc80c806b010e3f3c7f9501f97b212fc5be4cff99fe02e41348ff2a0330c84335866f0926165c0a688309fc318347f083c18056005c2b383c09fc33ee437684dd0a0e18341908e3700d6021c0419019088611fc05d8fe0a03318342838e37010e01ac7dc8321003e0bac7f0cff31fd6030405f802719fe044c18a915f06ba05cc0974a9b897e2a6a6bac79b0a1635d2529ca5b14aa3f845294a9f8d7a1aec54f50158d0e1a1452950138d0e34d2806c50b1535402e23085229fff2a8c2858a9c9ff702e413649178cea245a53fc60b14fd3fde18b831900de3faa7f9c3211fd600b40a68f669fd70b7416f802c9fd301b4035818e9fcf19ec8a74fe58d7644aa617c6bd0d7630ba7f1c50b22493f861ff8fca9a77210469d4fdf8c92190c7214e379c6e11227eec2ad04d93f6e342868715ed0406080919b03953f6633d8c23161a1af47114fd18702104a7e7c67f0d860b742b486709f3317e47cc4fcb8a1635d48844fa18bf23e8250ccfcb0bfa17fc50c4fcb948e182c5e64a178bf2285a7e4c60513f53b062c88ec10b313f0610d82e29f7702f40dd91789b0718346c14fb98cfe18347914f5b84aa3d6a7dbc32b037e0d4a7dac77b100614e27cac6bd18613e3633d87e10fde45dc0c482e704fe01cc9024eaf85a60b9472fc355084303dc0df818a835b310c0d68421070e35e47ca41ad8a0e310c0858bf906423e340a886f1081613dc33783171ece007475781ad031603dc60e8dd10fa6313c3bf8e5e9f1b0fdc0858f831f1a310a310c0f70c413ec626d87709f2b042c7c18f949f53086c7434fa58d0e390a78ec6bd1e391f0e3ed896c8843105c28082710de1042e7d483f71886042c50b8bf91492279c5e780fb08423ed43e1442180ea1082085cfa509fe18346218fa90d863ec462b8e6f02153ed63e68dd118393ece07d88f316193e3633d8f8c9f632fe47d7ce5913cd3eb610985651f5716ec2ca4fa99f4a3e9e28086f104e218347624fa598863e647ca4fa18c0a291a7cac67b1f293e663028a489f2b0fdc7c6cf8d18613d667ac818a86531b0c01682dd06513e4e1c08416942f180c3028a169f1f1a1c58d4f8d8d7a20a43f3910918393e263428e42908f03dc4234e2fa23a20dc3268e2e9f0f)) (q (ReplayFast.packedGroup 6 0x13146b340cd8642042c16383290dd23ee40668151041e1d9c3b1420f8cc6207209fd18503ed0336312810b058e0ca409f87fd0ece2ddc3748fb9041e04d450b80cc841f2ddc33d88cf141a2f7c3c187df041d233e6188a1719fe2e6a3fecb770c4a04fc33d85fd0f061b1c3ef877f0ffa0ffc8848a2b1f522c02312c10b058e0ca43748fb90c4a2f3a3b3c4db05fa1d9a312c6e91f721894464c68f103b0bf47a3462596ee285c33d86c70efe2e9c40e867b090e3cca194c01f058e1ba47dc813f0cf60c8436185bb0bb6175423b83290a02342c2c588c9142e233c35d87db103e1894682862e919f285c6d28de517360e545fc48c98cf6285c5e786bb174e18963ed881f0c4a18bc26283b486531ba47dc85bb142e19ec5bb8da4819b19ec363877f06420ca43b182d11fce0b8c07b82130b26165436f80cd111301140c7481d941e3ea456c47fd960e3ea4518476386523d9c418801500560ecc2ca46338c4219bc80584fa8c43457c6e38316890319ec3b1413f8cf6007c09f86e91f722a6c6218b110d761b1c3bf82d31eae0b8a1d7c7f1103904fe190813f065219ec1d78a9b16ba310c51c86bb0fb61b1c3ce881f0efe120458882d31d0e0d541728213037e03dc2c986df031512062dd910a875f04fc33d801f18861aec2fc87db103e25c41d785bb0baa18c4233c617187d0ebe283860d06423b041d483af03ea119a09fc15117c204d433d813f153620a43f38c4309022efc6358c2489032f745cf9113091a2f4a09fc15117c219ec00f8beb188617e43ed86c71052207c3b987e702a20d74306813500da25c451c8c250936347c09f86170bda30fc88285d51d7d04fe3028632803f007c0068a170216320c09f8a9115522adc35d88d70c4904fe09f8321001a054400f810b190614043cc8509113e285c54987fd113e2a4c26388f4884302bc291413f803e042c55386bb1512320c50b813e8217007c006810b188a284433d8a1717f6189425c8c1e8217003408587990a12007c210832102a219ec50b85010902131c31086bb11ea1ff60df888903151886263832102a214047c78b1b05a6188445144818cf62fe435d87e122ee14bc57981bf1eb11086190800d02a2007c50b8beb0cf60ca462186bb0fb61f8441b9177162225c44ba82d30d0e3e944f6869705c6132416e82df0b76084c5c887b90b29042e33d801f001a0c840a88501090228644fa88cf02162d9c5a986bb09721892085c01f064200340a88481143227d4280867b119e042c35d87db0f3a189425c8aff05a60d542108fe68c4b1f6c3fa81510a020c841de852b037e14240c686250c3213e2085c01f064200340a88481143227d4280867b119e306c25c810b0a1214ac4fd88c90ff9042e08584f8919f286433d8bf7169e233c5784a1d869245e2508c6bb18ad27ee29587f50f963c0a4fac481003e286433d800d02a214041908c4116b61aec3ed87e10f3a45dc7578b0e92fb118420948cf8d760b4c3ed8fe70f3a397a464c0f70f463aa40c547a7872a45a2240c321001a05441948501003e19fc36187990a121bb437287a7142e23241958481142e19ec5fc8fe516a12326190815106de0c64037918322f11e9e19081510cf62a6c4ba8b5d18861aec3ed912b0f3a0cac1aa9179037e02b445e4481898e19ec7ef8d771a7603dc3bf80cd031e062c02281bf090225f23ccc1510a023e9c27c400d803e003464189eb0f322a845438a9f15b62a523ccc00d0f322a4400f8a811552320c2438ab7201a44923ccc01f001a320c3cc8a9f0f4e23244678a9f13d6131c7118a52919f131c4f58a9f149d23264f58a7707fe20a43f38f408f4f27ac54f8a8f098e388c52d4799951227ac54f813f95b62a5a006c01f001a286409f867b185e28bc3f091771f522c12377c2d31fcd04fe33d8c2f143220a43f38c57188a2f441ff8f7c801b007c0068a17027e1bbc26387990d763e94721868515e91e6650b867b160628b41698d3b0efe3f022ccc6d30b311bbe50b867b088628743f091771f522ba209fcbe117ba19ec56d8bfc801b007c09f800d14a1086637787a70741003600684c7090e1af433d83cd0642232441487e11f4a3c743e887e722ee20e41c6849901ee03e407e8219119e04d4194879905a225f634d89fb05c5233e263848722261a6434d910d1f5a25f2466c5650b2908661c684c7064215bc4fa8219026a0ca488689fb0d35086646688cf098e347c1bc83a10f4e1bbc10c910c91931af44644799864229fa006ca7315361af433d8a1115b63f6c512867b0d7a2b6c41487e7090e444c03287e122ee1e0c3c0815f06021e6457b82d322420b8c7f382fb0ac60884029800c95b71a1469e4a118cf62a6c35e8a1094e72a6c6d58fd894231f848bb8a111f522b6a4f6c3211ece005433d87e110721a5c7f385bb01ee27b45ec4a55897a2eaa528ca0d0d7a19ec5118af30ec70b4c3f091771f81083e3cd8bd6801b1af48928801222606842b080dd001904fe00f813f13d6083c3b18a8114e62a445508ab7090e0ffc6ad4763827e007c4f5820f153e320c3b18a511c462952528c9eb153e320c5288d751c4629326bac487072a356c0fb83ff0fa2473452d4d67890e356c1ff8ab894a327ac527ce23149d1d8e09f801f13d6083c54f8c830ec6443c528413f803e04fa6adc3951a53) (q (ReplayFast.packedGroup 6 0x19dc32187db1e3a15dc69b481d8446190a40dc38d0889205e3d287149027182433b88208ae319dc16986fb0ca215c441a82e30aee1a523fac2d324691dce3438d588be73c6c3f04221844213ea2f7c69522363d4a108d1df093901fe108807f001a2c245f2821100fe00345198c370bfe1aec33c87e122ee3ea4552452b8cee3c1a108c07f188608442ae86bb00fe14aa2bdcfb505c514ae33b8c2514722c446068aab04460b4c24684238d1a2cfc7434239810e0bda0acc07102b108862808151064210345168fea842314040a8855d0bf61aec33b807f0cfa003419082110dd2263c50c8613090619ac337917318160c5c8af8f67067e0cf412a8239003a030c205870f08ca38e423385f3162230345558801102508460a88321143219bc605831722be0adc50e815106422864337915f04aa302c280821100fe17ec0ea8fbb031a13e403983f71a4e205c3b9857b14710846555807f801a088403f8b77182a30a46278a411566142c2ff867b0a562fca03fc22100fe1ba433e800d064205442808a19131e120c335866f125e184c60583171062457c7b39173067e08e4108840b0e1e119471c8c4f15662c5c62586bb0cf63422110c42300fe0034110832116ee19dc49785ef186230745fc850b0a5517be33b87ef03121e0c3ef87e10aba17bc27381df1036121c7129125026a14ac5158bb30446141c52d452b8fb61fd425c852a90372f6c579848d10030b4c34688008bdf157433b87ef0fc2200c273850b14562f6c71f881b0b761d9c5c344e798062c1c5f182d30d1a37e2110c42300fe003450c84830cc219ac337832102a23d9c00e915f04720c5c19f88310cfa1ba4280898f0bee19dc30991731c06102c387850908ca38e42738a49183a2c6c5fc8c5304460b4c34684b90442156c8908b9b09b6358a273c6770d7619f4374898f0bee0c843f087cd05fa077c3598f47031612dc2dd80f709323d32211c67700fe0c8444f8a9d157229742fd842315463ffc24687830fc244943ef87cd15061e6c28381df144a114e09a818a88472a743468ab90aba17ec46188bf113e19dc19084df02a22864241866f22be3d9c549825503de12e47588b850f0644841cd8393073a202416d85f30dee114c3dd84048803172447f4221898a237a0d6c21f13e101fe0d6800d00fe08846148bc7189e3054559848d0a1619ec8924221801a01fc3cc81ad16ee088433b84011436292445e8a2a880319dc363877f0802108c55c82231d0e2c6a211c6770f061f7c1ff910908462f6a200ca8304463a1c5724221801a06b403f8799044228c203fc00d125e01fa1a9c6770d8e1dcc88285ed1ebd088633b8b771546088c3638d99160d01fe110800d035a2ddc03f8135182a30a43cd87e710520cc633d8ab2844319dc03f8135035a2ddc1108a2b13d628c2110c67716ee1f843c191770fbe0884551879b153908861118e87160e1e6c580407f801a24bc00681ad06a6106c5bb8b611566313c520897f182a30a433d850b091a1e0c3ef84e909ce100458b867b0fb61e743f091770d1a01fc743912b06aa17bc11083311096151a1a9c00d149e19dc1908507035a2ddc1a9881d06560c5c18c82d104aa294c1118f8c94a719dc5bb89fd145628c4246868d00fe1574524481d8642141c5bb881d14e21e741a881bf031603dc5294a718cee1f6a52dc28100e60632529ca5304461bbc4fe4a538cee39ca40ec67716ee2b345ab8b55103a2da21a9cb7706422ae453189f1153a1ff43ed87d10f3a28940c7818b00e606fc2a38f5b06a5289607b8dd1152517ce2ae85f2941b087c50642718d8645b47b341ad835a05441908a190cde457c138836f0c4109c6280815104e213e250cc50102a20c846bc84fb06de402a0d6c00d035a24be2fc8f82835b24bc0068a41144a286419081510cde18840a88321143219bc8af8255181619ec2808fbb09f20fdc0d68c670d76193410d8f8c94a319bc5094a4f8bf63e0a497c32102a22864337892f0c4128be35d8f3884ff088c7e3827f0ee6201a497c15106422864337915f04aa302c512867b0a023eec27c83f7125e06b2512ca25001a2aca516c105010e063a512c00d0642140443d8677113e054450c866f22be188412a81d5031a01cc2a389f0942714040a88321181618840ea8fbb142528660a883211a2235e4205836f0a45284e27c8a0f88660632506ce8710c63d4a4fdc2d3044627d64498f5284bb097431b49ed8d7a1aec61349eba2461e6a2d2c55f0d16185c11b85a492eb1f9c3fe447188c21472234c46908e1107e1ff841e91eb2b545048e6114e1233e1cc8f1c901f0ffc1cd81f70f921f3c09a880f1e16457a041c39b010522f62468fe2903b1574169848d039d1e665098e5a8c671b0c7b3915f004e00ac249820c803f18ec2c1400d803e00347dc86e9058d0036006832102a214043cc836f0c661e6400f85010d860c84685815106de148c05781df11791ff635d8f2089371a0c6fe85f08217173c25a40cd9c2618da006c00d019a2ae2006c00d019a2a8a006c00d019a2aaa006c10b019a1ff41d4835d0c1a003419085db1d821644036849b1ffe07023fec0cd1526033433c848715063ffc89247638da635fa312c46118c1042e085800c8653116c630420fa3321eb2085c0cd058e1ba47dc8aab150627ac5518a751526) (ReplayFast.packedGroup 6 0x13ac4be84fa89d7140427584f70826053c8aa47fb829613da3fac60b05011f9e10d82508fab086c3d54799808a2702387c1b90261190e22e84788c6725c44b3850b12b9184e4a584b912b917be0c8818f03aa0d122dec08b10f1160633d89428aab1a8c3508113025d0e0e17083828a8f14146f140e781ce03a4338453d89b61aba0eec1dd1b6114d62838cf489d7140427a44e981020632239c49109ed11ae916881e8867180c6d244239eba1a5a1b7c6751a79095630191f4844306ec1a441d9867a3242041c083096e076400685050dd6079c2a884e70aae11ac23983210a4a054412a818d0cb6021c21e886c83b30884041892f06de076452486770d76157451189f113fa28c434387f483b312dc00681e103b10dbe1108083125e12dc00681e103b20dbc5bb897e86df0dbc21185c5099229d44fd8ad683b3003428283210d8605440c681d9087a10ac219870f0cb214f21b7c00d0d2612dc23781d906dd108e2e584ea86df003428281e1082a1b4c237855509ce0c848d985250182118450e914b1be205cc720422397062dec2618bd6844324bc211822283b30034282832102a20764310866f086601c450e80b904410766006832106de07642a74423801a1b9c19085050d86378c3ea81e109ce13a452884228a573e8c171443382a213ea19fc0ad01560d220acc46302b109560a8833f04a910b615883488107020c497842d0cee17ba216c5c50d7622f451586851a690b2e35d8bf8839f0e6c44940838106073c16544238642054450784fa844319bc11042cb8c86088e50886770fc245dc45f8a4a839f184c0e7800d064214143618de30bee0d4c5fc853516ee088c618422182a20882111c4870859073e006866311fe003419085050d86378c2fb82d1084610cc1658353039e151c11186bb05a214aa1a9c50510350b2e55182cb1462088c1a982230d763d3c5684547890e157435d86771e3a1f841cc8a05100227ca0e7c4870aba1aec33b88cf14d2073c5264423801a0c8428286c31bc617dc331853514462f8c54986e709d616ec35784d50b8e157435d8b75159e12342114535801a10ce19085050d86378c337815109f610cc8d644eb952627ec579442d8cee3ac41cc88f486a70e642c0408386a61e64309808284ab00340f3850506423d9c8af818d002a44da041ca1106422fec12a80830b7a28445e8880f10390956190815122be09545088677001a14140f0818d00e6151c5254353885a0d4a273c32102920dba1a9cc5706a6003437581e70c86141460f8bfb090a286420a8b9c86a7315c60f8bfb090a292c5b58a110c8619dc006850509ce30cc3fe87db0fa21f9c3ce849901ee1fec09a84eb06a6088c55d44e7801a14141908151062e457c12a82b7112a14640ec870f031a0fdc03985351a4d0b2e373850519d223a40d781e50a4a030416544458d1e27aa216c00d09ce137c21681e7088a0524274c6e70a0a1f5426c852508d6155a222c00d03ce1b9c19085050d86378c0c6843d09b2155a216c4e7125e10b40068bf9088a233c5cd442d925e10b42734445890e137c3738505064211bc67488e90a1206bc3108525026a05bc23084e9088a355c3f1442d91be121c35e800d143218cc3478505085a282c40dc1e111d110b633b842d17322d944748813837e1f0a319c8df090e137c33e800d0a0a0c8431981350292206c2438a191026282a40dc6e70a0a13542378ce911d21abc292816f0b76118440d88c49027121c50c86e70cee284c6748509102528661cc85c71189284e24386bd0cee1ff43f384eb06a6088c53a49eb8dce13544bac5d90d5d237e35e88df0d1e288c2168bf491bf137c33e83210c6604d435e867714462f6c3fe848d0fce13ac10e835289cf139c19f88df186123a637384d511d1237e46f8a3091ff1b9c26c8db491bf19dc2e48e3f15450cfe1908151062e0cf419f889489cf003419085050d86378c509892f1862157400686c3064214146f18a1316ee19dc55184e70fc122561908c0b001a05447b39175003a030c20585170e1d108e33b842291270e645b8481d97ee3cbc5e6481392ea13a2041cc0101062ee2309c321001a141436186131bc5105623784148ff70c8418b8fb7031516f62438f44885b16f430b881280ff11cc23580c2801b2074216800d0ff601fc61c8e6d17c92076216800d0ff630dc35d8a330bfe01fc61c8aa51f1230123fdc42d00fe00343fd8c4d103a1304608481d801a01fc21687fb189a28f458a8aaf043638f23fdc00d085a237c3fd86bb125e3d923fdce6d1bbd15ae33a889489073e1c2be430d8ad60c32216c483085a310a2b8c6870ae110b6241881d11be17ec35d867717d628e43f091770ff610b240ec4831555160644985808847088c16984228907237c00688ff149e120c5bb881d149225fe58d8f71157120765bb84c70cea157440e85cb1c7e404c52e481d9462121c4f54483801a293c46f88ff098e19d424185ef903a2922241ca190906003452788df098e1aec2ae897f0bde27ae33a89f10ee627f22f7c6751c7e087480a85ee92ff172c46f48ff91be00345fc8a930b963d3240ec81d1571237e03f800d18a201fc525807f0c8619dc50886c70efe22fe55d8e8b1639190e30485fb148d10b633b8609044639ac2168642917b182433b87db103e171431b4577898e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120e3008482894f129c3094a9783ce1542046c19b01192a56293847c951f10e46874a2f8bf628ba201c6db0dba100a0f4c6db0da211d40f48556873f00fc1cf47e7a4461f9a3f8c7f10ee90f5607283d4950f0cb41a74a7f865a29ce35f912a94e3364462d4a6987fe105c8714a5b84ce0c6a529c21f0905293635e87e08b27183c2c948ff836a23fa50cc6df0dc2063200ec02b0046007400a8321171d26260ff8d0c8203036c0cb81009303203c1c0807a8f3f131c3cf49298d0e47c2492c46524551a2e34582371499242e0dc84130052044a482c5cf1209241e10d821d156124162e485c11891240e3028da491f323e40614901806a017a086c0df021923ee8a68d0c91d7037c0a048e7864a06321b4c19706d1236e26f8156895b056c25648d386f6113c1e348d18062017a463c0ab017e11ea183c45b1fa10b5e16b8306870700ac01483829183183c2c848b38dce155a457c5650baa164a15ac207056a4722455c2b31942152a452c38112f90be617d82f900a231c2451c31d09ee13ec230838103b23fda241c8a30c7e120a451ce2f0d2d1dce33d87728fd719ac27b84fb071225f217cc2f905f6068c086450f8a1e05048db87ea9143012c44a487f885636fa432c4b9220e345463b445988a2116487c485d8b46167c85a485184ca0032422c1a900da03548ed4181835205520bfc18102fd20ee0b981568fef4634121472f806603740b080cb0282286402f4661834a128c436463388aa41fa309c44f06f60f122bcc0dd032a05022b5c3db083a3302258c52903362112255c0eb07a912a6047801708250d8e019872e86b30d8c1ac86e488830694636439f86ee0f3c24a839e87f3034422d842b011e005c20843498fee1e72051c8c10146239a05bc0cb095600cc22040a3814602dc4ae8349096e1a4c092812705fe25c468088370f96252c6e880fb10fe1a1419283f911f6236c4b886331a250fe668088370f9631dc1c684850eee19d435f87ab0ee62b6c109821f0ab220ea1a4c4b70692340441b87cb09610d26473868500ae0b4c48588a301ee04a40df83f8816f266405184db1c61028e05b80a3017202a402b812b037e0d244cc8db705990d264ae89710982340441f87f90a6107063018850816f257446080f7014625c400d800f0c26252c0838dd10fa61f443bf883f12ba02ec05b85230172493447d83211a0226640e08db70c660d246bc81510cde0c5a051c9710c2612a40e080a28953257425480a381462662254c68f11ce013449284db1312016402b8a691f89028e051885d114a12a428489710d02197c33088a11206231c71e82130d3220dc3e582d31c7a228c48080fb18ee21941c68d7911d61afc2b585f70af2165c48348a192e22414285890290bb217434080a31142239c16988a301ee06fc34980571c81228634083f890bb12a428489710cc222748878837107e21043c487f90f4622bc28588b311560cb44508d7910ba071429848ab915635e428088a109ee0b5c77c48aba3022172254c9710d021a6441f87f911a620dc3e580a3095222ac349805712523742254c9710d02234c0518699107e1fe446880f70d26015c25448d18d3220dc3e58dd111460b4c46848d392e2028c3408699107e1fe43498057115e234c16988a3125303dc254c52d037e390219ac04d1229028e19a80a309511fde3c48554895312a44b883350d02344a2bac0fb11e5155616a8306895325742aa84a912e20cd426088c10cea1a0432f8d01106e1ddc3e587f711f61afc16a87ab1056084c4a58c7715b60e342ba883b8bee165c4c047f7866a25c42608d01106e1f2c3198509118219846bc887f0fee37444a547f781f6252a2aac8c112e20cd4349868112ba13040268d01124a20d43c0869111ce0b4c17d8e6500ae092410f824b1302175c73144b192e2015c4a58dd101ee03ec09481df10fd0f8624284b086d3032c0e4921300bd0cd64cc81c10fee1ba42aa86a109b618cc3298661124a0f8427b8a5b22ba40941b4833510760f4c87443e18cbe1b7c1f084ff22ba16441b48929066a20ec87445559c6202dc00d800f0ece0bf421f8a530aa929a602c84af0946262411b908894b706f405b801b131e1b94192815494a7077c0834a518d7e0b5437d4a4f9cfa168c7464707890a1c1c34a4a4d85ae0cb417c496f9b1a20da4a3c0a3128e12e44b74535811614d22b6c6eb0ad9291e3088ca888e7140423945698c1e15a240dc6c3103528f635d8eec946701448e9437181a20dc2516c19710d928ae33b9186944b0b0c16080c2819b03348f84a238bf2180c5e64a1d80d601c42244a1b80da01c427d4019864202c40598349003128668db870c94270c940f38d02941f121c24e4a05882e01ea2b4c569044a164a4fdc14f0206063a3fec7fd16d527ce83282491d11250e05f8c6100f5096e12d894284f7096c13d49eb8d7e1aec5a149c18d7a1afc59a497f8dae06424b3c34503192256038889491ff06ec18b48f599a213e2474c32d14b911ce0a7847291bf1b9492d818c919f148c27c48c583660d1245fc0271a3522f60de818d032201b440d80e52452012403d8895870200b2449c4170ace0e042cb486d81b6043240ec2b704e5097e2f6825e903700ac01386c1068a468405f880f8bce01ea400c67b19051ff65a2832d163913ae2808491029e) (ReplayFast.packedGroup 6 0x3b5476c81f917ee0c141788bdd094a1da47728ee30eb246dc7708299028908fe76e80ef1da6168c0298ecb01b2006c0108015047e031413180c31dc20bc422e845b1db23b5c7728edf06b630ac181423f80a63b2c0778ed3047e3b5c1788ed906b63324770423f9dba115c11f42639dba014c76580d90036008400a80c501863b8422e845b1dca210c76f423f80a63b2c032819d01b2027451941f180a63b2c00d8021002a323406b8ed90f260bc476941c3a33e10ea077c2af047d014e077805305663ba2029c1f101de0abc769805301d63b340e18065013a1bfc93b8ed71c52032c2f441f181d63b3407782b11db20ab476a8305055e3b4c0fc81c30182027406c802923f246dc13181450bda137c1758ede838703bc06080eb1d9a006c0108195033e3b3c3d08ed881df008400d80150386030c0778ed91dae0d6c19f41c3815e03bc76c8bd9059903be0758ecd01da0364013832b03860a843a380ef08ca118c0f88ee481df070c11f8ed301de03b464f8c9d054e169c773824d1c510a9e31381c283e33b7c419830503e10a860e180eb1d9a067c032809d047e3b4c029826d014a008400d801506723b9415d8ee084db006c0108015018a030c105c45f1dc1070e0758ecd033e0cac11f8ed301da036400d8021004e0054774826d018a030c770845d08b63b747728edf09ca082c2508ee303861ef43b781f183e23b520e1cee108ba3b9422d8edf09ca026c3a387ed028214440e1811d1d9d082e8a1820b0a2909b677480eb1d9a067c195823f1da6014c076802703e23b540fc826d0f2e09d47148249117e3b42136c065013a47e437f927683e309cc85d826c813b0a7c01391c90052004c00d80211da60a9c1508ed91daa38a404e8feb06220c2c1bf809f84923b4204eced3002a008414f809d054e3b6400d80c305423b54013879505860d0204eced3054e3b6414f801506960aa477484631dbe3b741bd84651dca006c1508ed5054e3b6404f809d01b200a4009802106023fac188830b1d9a20cc3a2837f1da207c437b80351c51148e1548ee9002a117c2914bdd855212bc2d18be48dff115c76e462b9db2068c76581990bd3046c76745ad8e1646c438683cd199a0fa476c8edd1db60a9c1bb85ad1daa07e431580d90bd20acc77484570b460f1a2f4c5ad1daa333476c87110eae1c2c3b2801519923364898834d04ea3b3c92e879703320c047668bdd039116b615685ac8a270acc91844b38196017a12fc2a504bd074637f843a802b3b84714801503273b64070cccd1dad00562898ee7002a3b4c0c980bf015602f415380e11d9606c40dc81ab1d9a3b94767806501960e44259875103a112ce00a8ed300a6064c394833988aa3b720e8c1d10a4e14a423f83ed1dc5038600a8ed305e2064c07085e9021e3b340da84b281c3005476982f1054e064c05e873d01c233241a683388b5b0a0c66c4513802a0934769420d841a09ca00ac0ab017a0b3476b836b06b6005476742f5894218cc289820b8fda1ec2104c3ed05e900565fe8ee71c52032c76c8193017e02ac05e804f193e32740a191c9056a091476b8ed1002a00ac10582091daa166c2d685ab0ce23b74774845711f224749088edb12020f347708cc924d20ecc1b682c9222a11fa5fece2919ee093c0ff8ed089673b942578edc847706dc0894009a4c23b42003c1a300a20bc400291ef241a485c004823a800b001400384b297ef0a7c15782b11da63b640fc82f117cb08ec8cf906297a712bc5e94bdd82be055247cc067054647ba291c2a1197a3b5211ec45f0a6e148a02cc23d0412081c18f83151932081c0ff831f053a184436f820906363b5411e859b0056009c01180590322055c26f8ee101ae0aec72488f91dca3b7c22f81131dd23b2c2f684af228d2f661ad8ed697a7044c765479986d63b5a183c425060d0bde19082f68b530a443cc45a78b52169a5e6d0e507a63af25dccb6516820cb458c4bab962e2d841968b3c8ff714043fd44e38cfe138a5cfc0c723712e46020810695b301240834a9f8cfa2b6454f84b909822a4254fcad90cfa2e4454f4ad98cfe19f456c8a9f097a087c61c4ad98cfe19f425c84c115b12e0625e8b80972312f45544b838cfa0bfc6e4400b80160f125bacb75208e41cc1248e9696eb2dd4126824b1cf12dd681b824f1cf92dc626c86ae8a43148446780c2965b2bcc596832d16a12cc65988b01065a2d525b3c4d90a352d6e00a802b076d0dbe342836e96af121425e849896a703ec7f345878b9e161a467c0b5016201c403688ce933b01ac03786d30dae0a723adc61122511876302912a8b0f26748bf85bb0eb618747a885868eb702c405985bb00de01b43ad82ef0cc60d6c7a341f58c1a07d41d48a1c969f168475a4b3f8eee3a1a2d9c6290b652cd60b181ca960b02d405885228eb701bc036875a960701bc036831f06311d6e18e831886071d6c181883295ff18346b54af58c1a1642506c5fb1419294e2e58a5295e30c7c5788267171d2bc601681531fed2ade33f8ab695032a441cd8a8095d313c48a44adb8f2616c256cc21f17e12ac63438f551d0d27be558821d13dd2b460258c7d076d2b3e10f8a9a956f0a441154aaf8c9a0b8a553c05f2426074a552c67f0cfa178a550d1b10fb12a7e33f8be5043e2a2254dc6010b06201c3bf8a6b22a5)) (q (ReplayFast.packedGroup 6 0x3912275c01309d5182636788bc84ff182413f40198022006220ac50308291c660648b34821b067408647078e0e2f341eb83cf1d4d1c1e87690df07b63ab2380c39b098e29c234dcd210d351bfe242871887bb07141ee46f7801a1b8e3088f228c5719d43ed42178d1e34948ec821724a116be2ec8f50866715948ec83330b5d189e0f0850509b222ca105c6eb0a0a375c10545ed9c361a5a2f4c50522f5114e07b84528b7b141454b45ad8c22351a2d5c6050fc1169e33f8dd48b4b17647d8457f98aa185c62b457d89fe183420683a70891151622f847e8a572d4407d89be8a4701d488b82808a3b1524429451580920eda289c5c10b49144610f8ec70a71133682e830520c9110633c8d5e88771a1c218c6751031104610f867b0fde1b1c401877f155e15f21fdc4c11a01057625c815c8793065c0e5438f85aa14aa1bfc6bb19e10d2e536834194ca0e6c5334339809225aa195c6eb131d026e26687d90f6e46c43aa83c50142026c0e5430b8f5a1c341e2809b00bd0c0e22d841085d70f6c258921309650b8e06e83628577114470842b9817e455a154c18d0082062a153c0470086063a150c6070bfa313a0abc0e502ad0a66020808e80b3194c32e805884c7087c13182e8852719ec89542798d1a172c25e870684db0c9c0c5426390c615fa130c60114a5096e22d842b18c108fe3008c3a846719ec12d420b8dd60c946be42098c2211ea0f8c9251b95076e13c81d18c5a0b8a0e1c60f0b2d068e25e815c8327040c484415d890a0e6c24b41538c2200320a2c6110b79043e2188f9281df039441d40e18daa25fa04fc0cf050e3c3204ec43122dd001611f800480a714ec0a9401588b6043a004c537227100160ae80091dce327c64e8edd000a3b8404f8ee9002a014c23d809d01c203bc20d84571c520ab476a8193085210dc76f8edb0bda0f4c2038cad078d03861bd83771dbe043c76d405387d23b6c1bb8e2907d23b6c01b83cd08ae0f1c3d9871300a502ee23d809d08fe0166308898c802b00540048ee71dc2001476e8e2900b23b7c0878edb07a63b740048ee7000a3b8402c8edf021e3b6c1bb809f1dd2115c0ae8e29009e0f1c8f680e101760b3476c8ecf055a032c0a2410f87d20e3a05dcedd00123b8404f8ee908ae3b9c002815d1c52327c64e824901c20b1c7688ed71db20a4c147854508fe0fb41f4811b1dc63b6c76584a506ee0bc40d183cb22b6043a02ccedd00123b8404f8ee908ae00140ae8e2906f601640658ecf01760f1c3d691f9059a0b1c15682751daa07e412f40bb9c520f341eb847f0a923b8a02cc06900123b8404f8ee905523b7422b8e29009e038416682c71dae0ab413a862b1daa493c2f681f9132100563808ed2800b3b740608059059a00240e18ed31dc238a43cc8ecf0196113406080bb016a013c0028015013e0aec22d85231dd23b9476f819b00d247bc8f68bd32285070e1e486e30dbe055615a92610539016676e80c1059211340608e29009e001400a827503861b84166828905263b54768806703e609247698ed722620d6c76781911db2032c0cc82a3249e14cc3d7876b00b21e5c0aa41c381820b340c9cc9f193a331476b40538966014a0aec15d1da6166c76e85a3038e3ba20aec59b0a650026714824d049e0024769415582aa3b320a2ced5033223e2088c0d508be082204fcee708be327c64e80d7056633f404f847b013a03be76b80c581ae33249218cc4813f16ac7698e29079a0fa476d80371dae1c9c76780cb096616b404f409d88f6140c23f40538f323b3a010c19b2281001e06b8512800b00a476e81451d9a00142268455089e082c7724005800a3b9400381451d9a006c0ae8ee0800f00840778ed31dba014c765809d0222031477485a3000e0ac476c4111818200840778ed3000a3b9476e80531d96036404b8ee103e20acc15681111dd23b5439e85a303a1031601080ef1da6014c765809d01b20afc15c8ed91daa068c17881da804303bc76980051dca3b740298ecb002a12947718021018a3b84060853703e20acc156851d1dd23b542d1843b247a064a010cedd00a63b2c2528ee3000a3b9400d80210386065c767823304c23b82119c0c107f5070e1368ed90562070c0298ecb01de3b4c1318ed704da3b640a28ecd00a2027400a927723f208cc1ad8d5d06823b54180925d04ea0b1a136c0531d9603bc76982f104c7014c765809d01b228cc0e1c0051dca0514766802900d23b7c23081c284173b7c0e1c4f105d5064e0a28ecd1dba137c278876f1dbd054e2308ae8818b006c0108015018a030c22e8ee0800b00140778ed2800b014c765800505e2064c76c40059dba054c77485a30386014c76581a5095e027406c8263000a48320c9c1931d9e3b740a28ecd00a63b2c04e80d91dae0d6c6ae8ed500ce082c0658e2884170694257809283273b740a98ee90b46064c0e1cedd00a63b2c06c82ad05623b5476c82f1038611020c9c0531d96082c1318ee105e2064a105cedd02a63ba42d180531d9612bc04e80071db23b5c1ad913282a7014c76581a51dba12bc04e80d9056609b404981451d9a00a4013806700d23b5476f846304e6054c1754145828a3ba400d8021002a0acc10580c3047f035c770420b828a082c7744145847e030476e80ef1da6168c0298ecb033a036400a82ad0562) (ReplayFast.packedGroup 6 0x143a10bc5d5042d0bd622a82f49217118448547798d7e1de245ccb0311712c5630085f9162927fe19689fe8113005c04480491c6d31063cc84309873079c2828a1301ca239a296c5011eea034c0df80850a5a14240514c3583761bd2167c291059d303e0988c0f0475143626b86eb0a1915c625e84850ae130be37581eb082930ae0f581329837131c7274a8b95322d5c5454c0f8266038c0984af195e2131c7894c0d9cda3bba605c48723c92bb658584c715d9300658884c715e5228e18e88a28c771aec58d45ff8bfe18ea5eac5f90c0a28222ffc647092d08ce2ff82328987130c2648bd497db048c092837297b70c9c2d34bc9874e2bd23ecc6030fb12e4e021804703212856302860314292e3e28286eb22e12e06307898c948717e43028a4296fb17e43018bc896f31aec62943ef875211bc1f74b3b86e6154440885568667233459d83e724a21b7c36983330aa52cee92886df0da60ccc2a84aff815a030423e4a55898e2952578cbeb09822f6a0f6c0af017e07b253dc4fd0dc928ae6078c351ba22fb24bdc6bf12f509ae015826a884302ac210441789ea1b6c33843ab882e0eac0448e368c17012c1f945238c16148a512c6031499266635d8c4e92f71aec59d47bd890a03ec3de849891470764451497181ee23cc55c495d890e0844926494b97022de24a3c5030aad251619389238116141c0c6491b84c229d2105c1e723d6082c2de49158cee3fba489c0ad2269243e67983728ab7156c28848e1868a239a46cc8f301ee3aa44844279864e09e22e9c6850861003e00785d29197003c53d4491801e124207ac00f01e9082e007820a918f003c8ee48a1801e2282003c00f000d22e60078af0914f003c6a74521801e1482201c00f0805228e0078b8e913b003c5124897801e228a422c00f1089077600781dc912b003c44a41d9801e076203fc00f00fd11a600784689117003c7f54867801e3fda430c00f15fd1ee600787b8908f003c6524833801e380a3d0c00f0f41204e0078d409023003c64640c3801e030a405c00f222100b6007802c900b3e147c584af1e951e4e408880a8f0b07141aa46f18fc245dc47980f710262422320c5ad010518fe00780bf118e3efa31dceb10c823d8219ac6111c6504f61cd87010c7e1904402813c85cf18040e7841084f31844045829c83a7131c48b41cf8d762e6a0decb7d039e2e4a069c3211b1102e6515881e8153170411b8d8a8147003c3788d7904ce124202bc0d318c9013606b8792801f1e1400782fd001e20cc051401ba16241bc2d190c8801f003c491801b001e244c0268c59122a340441b87cb0eee01343c281eb0dd606f445388cb1caa3ea4433888b064a14142d3891b034609e46e6890e8037003c3c2805712e202a44a384dd009a0fec62c8837090a1f2c24c80f7003604aa054c00f0669006e0ef8944801f028c173800f10c2006c46c88e1113a074c10f884680371e1428283250dd606f405c80a90cfe4854372400f82be006c007810703a71e1426b8d8e839b074c04b81cc85cf0b9c41b892913310b9e3c284d71b1e003c00d81070a0a0c9407b86eb037a1ddc31d88b905a60b9c7d4821f112e169c4bd463b8f0a363c07b87cb12962d5c4ae44e18c761382328c4850ca120ce26c883297fb03ec1314bf78c2e2ae2557c7ff0eee2abc29c4b35966a3f5a5f7c3270c1e151a5f2c09700bd24f68ce810c8e03181c380483380ae04c40f088329227244c26484c31279244e48a84bd1225222634786b28c5f17e430b862e89d32cd47ea41e383c613a23dbc04911110ade15b87b697bb0ea457a45998e4e0b94324864f1a550ebe28983af0c6116562ed85990bb61abc32f859493bf277c72a8bee94f701b463f434b86962a2c1ca8a7a86cf17241b343b3876e0ecc306925097b3018c0348efc97a70c7c18a4bcd8836104a3ccc6850f312cd659a84af0946435a59ad0d9094a4372248c49116692e8e0f0850504d92cd6247802c81eb19ac07a4ae9999203044df4a978aae06bc2a641f183e201ea547c42f15b2165a538c6bf168929b633d80fb1ce5174e03785d294cb128c08649bb815602fc23f473d8e7a26ea519d1ff0d29087618e8314835b08740d6485da19a21748394a2f953a12f454949f5830e427c3b449bf81ae11fa4c8c795195a184a129d22304a5263e25084a31fa5179e0da84610e1200a42f3497f8116184471b496b8c0210421c7c21f0b920e3a474c6030f050d2609a83488823172420848d1a3be3d2245fc32d196a1a2a45ec677145d21fe33a8d3090a7175c92843518aca070a1a4c34906a104b617f812c908717e455c4833801e006c419481990321d5241dc9b901f62bca419c107025d20668eb810c8e7b1cf44df47eda2ce2b62186c8e914bd03d607a830c85af0cb416b473d865a26e216ac2d5043e1cf23ecc5f917451ef68ef82e68f6f198c32d86690cde0832076c0ed04751e663438b008e33065438c472f832a1cba175c03705d508f60dd823c84f717fc13d44eb804e13aa304c6c30c11020e2b780828f2b113c82c454581ae15122dec6eb0b79016628180588edf035c651476b818e23420f4c4d703d118ce22d887e8af31284319402582c215e200cc02500311da60d891968eb3034454746518cf2194231cc6bd0c711cf62fd89f48aef1af42bb47278cf2))) (q (q (ReplayFast.packedGroup 6 0x25fc610425581461a1c12a84438fb2110c8fa4255871a028c2e786870d2a20dc3e58c7703ee2ea41c685cf0d0e1a5441b87cb092e191c12a47b98d0e09521d6d1bf0579028e1d281d30d0e173c34986750d2e20e41d6805d014627ac3f085f90c062f3a248c6031651028e280860f05860c9c1c9899d02a2028c7168be90f6e124444b43ad83a61404360860f0cfe263402e43a5942e1a1c2e780cc85df00340f38505064a054450c82a91bc1028e28084eb119e05443f581c3075a0e943dc80a31172222c13381bb067a0bba25ac23717e9126e07d896112a21a520e9c5cf150e0b6c0e9863b093610c43428ae6893718ec16d849b0b9e12d443fd015086112d607d887e893718ec16d85cf0cea26dc4d189ad0936267c3f0843104363c6a24dc05d0cfe0c8c3078933135e121c1ff84b5093626d225ac60f0aca214c0e189ab071a132469441d3950e0b6c2e781d315de1aec09642db8bf20b6a0e9c4b5150e173c4d88a57113e074a4d8c0fb1cb221fc35d8b0c896b2a1c2e789b7136217e426384b4950f173c3438a870fb20b2c2184a87950a173c3438697106e1ddc2ba89c90b9e1a1c34b883d0f3f1c143cf4a85957217e42e78687113e10c2108c0fb042215d253dcc871571299e2eb88cc94ab1324165843b15e5044e099812f0356044a526c3eb09b9280e4bf89fc92671bac49949ff8bf23f224f9c9f3207513ce66484f3028927b657f8cc8937f18142f642cf80860b3a4c0c48710551a0e48b868308611e4e1ff879281eb19b407a47938be21e4c289497f92523bc4289480b85820dac405855692f7373c5f84979822604aa49bc50712fd247e2fc891e837b24dc0de4971983a12f45fc46838d061a1c576495787d2155a492c97112ae24924b8d0cf1d360f5c86849678e1e10fa4abc3db079e3a724aac1ed1a71112671d84488b871b042e1494b9a0a2fe2420c841187d24de49b8bf1072a0e645e24937872e0e645d249338d8229ea492cea107a6435a46cd2631851222630b8c4a908330b42858c188fef3114619850b183d1a2e36686c10d9601ec4c0868a8feb0ff44df47738a0e10e44dd89668e07117423d407580ea1fd21dbc029076d1686374888889832554260459d8b3a167c2d090b68b3b41a42ce90748e031c0473f859d1d091c062cf8b4e8d8b031c0658f0484ef40dc78b827720b91ae660783728d17112c63045ff857e48922dbc033006200122bbc45d0aa115ce06b8ce08ae342bc9048e9089831304854454f8baa3d42296c9252472153a260ce9307a642c21cec3730dea0ac466e43938d8214042d3436f829e00b216dc60315c1088e302843080bb088c02e8b1a85b311bc6a642d78bf2132448b42238b9e1aec2fc8c4083471e6434b412d9802245a02ecbc91572173c558821b17922ae416985cf0d0e01742db812d134203ec510412d97922ae402e812d0d0e173c0d18697106e1ddc38186870b9e0b4c2db80f703c23dd45bb8f990875068e501813d8d0e47f2096c12d1792017455c86870b9e1a5c41b87770e063ea4501412d9792017455c86870b9e1a5c41b8777001a3ea451b89a11cb2288202ec05d17921a1c2e78ab905a616dc70e89e68217192c24e405d97921a1c2e787730d2e20dc42087770f46017446c8ab880bb2f245e7860300ba2f243b986870b9e1a5c41b877712e22e8c34385cf0d2e20dc3c4813505ae2f243bb89710f9620e43498675025a088c526810b0bfe10ec1ca81ce82172cac0a88bde80bb2f243b986870b9e1a5c41b877712e220fc3fc810b00ba04f45de893714aa068c35e86bf06de2eda09ec6030279068e30786870b9e1a5c41b877712e221043d1883f0ff21f2c2638ab91562084c54382db03462cbc5ff89570a59068e24282d918ed04f6085805d0c1e1a1c3b985cf0d2e20d43c088370f962f2409e8c090f4e12f463b8b8d071a22dc55c8c3d15623e94345821317c22cdc2cb850102a21faa09ec60f0cfe1a1c2e78697106e1f2c5e48693098e2ae45588fa50bfe084c35c838d0b2e19ac32f85650fee0bfc6b8824918f5017608586870b9e1a5c41b87cb02be2f2433a81a3126a2f0c5d88a551266121463b839d072604f436285730ae2252c02e882a827b1a1c2e78697106e1f2c5de8dd101ee2ae45de893717861a1c2e78697107e1fe47d285770d7e04f41b7c52d1651068e08586870b9e1a5c41f87f9106e1f2c5e481a3098e1c044bc8c111ba203dc26083df06dd068e60481a3186d13064bd852d13d9042e5e48be717ae13043ec810a8f3f180c31b477397922da216dc4c7090e1e7c16cc773071a15642cb405d85b60b6402e494b8f961a1c33a848516ae20ac16d80fe8e3f2a1453383c31519130e60d8a8509822a2220ac4c31295061e2fc87da825b14140f084d7025a37c40c581870dae10542a8855703721c7c00981128e07173c3818fa913fd312610f8e86984f163439547038d0e1c0a5ecc05704f12f262fc86bb23f52dc6715829c94d31cac44a8144827b173c6118c27027a2eda31fc0bd0c7d15ae063856a94a319ec52840a39b0a028a09ec4c702791906283864083c70c8c0f148618ace21822f4c6eb0bd1034e28080d289d700a427546098d9a18222b3c56717910c3e0328bd8856f0c3c15b4a1b89be29a244bca1b112d2c0e3738b708ad700f42b5450f8342) (ReplayFast.packedGroup 6 0x394036808b135e0e9c2be853501e636b41a240f3818a2424193892301ca01b44d785670d3a022c2be80f10176052450d86ec81e3197c5238663018a2424193892301ca01b405d808b04f208944d7919314d215f466489810689031605d808b0a0e0c9c30781d501e20f043958879088e0e9c079818f17b208944d7814d018a030489940f38c1e03c439583a70a0e111c081814481e3078407980bb028e052c0a381e101e615a4078895081e7141c0fa40f1828e064c0ea80bb0116141c193860f0cfe040c0c780eb029a03cc0a780f116e2497c49b851f00f6162438d867107d61a7c0974193828e064c1f5c1e10a0e07d405d808b064e04840c78bd9135e053c49b83a915d1064e0a3819303c2141c0fa808b064e2544081818f029e03ac49b812f075213720c9c0bb03c2141c0fa814702972f640458507064e16344d789fb126d051e0f080bb0116141c193867f0052159c1d3857d0a6a116c0a5871b028e064a1b7ce990e623cc20c9c1e10dd9052e36185ef02420af20a3c0bb0bb634e46138bd8828b02ec4d78bd88177077c05d40c58f7a15f41b740bb829605144848327124603944d781930b1a14d409a872b08b6141c33f80bb1b060b641f581c703fa0b0444e81b10262031439982ed0e821d0c0a3852908cd02ee29a872b08b602ea11cc6c31b5a1c2205dc2c3005602ea0a5c1450a0e19fc04583270c1e09e40ef89091246039411c88a70b2e0ea41d38609005a2e3c19a8cc504ce052c1a287731b5a21e20a5c14b09ba10fa0c9c193028b01c405380b523d6051429a83a908fd064e0ef819288a7099c04143858cf61afc30188e9070a1b1c90581bf08a50d261a480f718ea49321a4c50701160c9c484818f037e0d222ccc6790b31114e3bf845288d3184423487eb14d128be234814494431814510410b8fa2042a510cfa904361dec0c4828093df10941d8498f819631a2483c0cb154d213e33f85970d9619c240bc5f90c062dba274c98f09d11c8e25083cf0af21ec43ee84d0857700c406382bb102e01e2198c677066117fe11581591ad108a65c9822882b305644838a3e82b3087c4f7402b857a1b043618159144217fc00b86650cba00a4015803b112a1cec2dc813b0e720f441e78723109e1d02510c02b0f5d17fe01587af0d821b0c51081598bfe47146fa807b05660562510c6650cba0bb42dc83b48be719d42f991f4837706ec4194a1b84ca099c1ae807f14d1285e3638f1908611ac634786b08fcf170411b87e71f5126fe2e08820936b173c4df49b18b9e2ac2326c64d0a711f5610d862d84f618b43ea433f867e32524d7c227044a00b24d6c05500d2113c8f7444780d601c422349ab9d1e3a542728e6691b31fdc13088d91829268e2e886368e4f180c39349a1868601ea4cfc67b1ce51fc628987f111e5002e8e591b1095e115400582c4931f263c59a4209858e332406b8208933b03046504209818208221dbc013076d26061588bd292ff41a422a90708d631754358496180ae0a720c9c567032625424abc3270c22022c28388de92a315a4016822710c1252e36084ff0669245607d887a91c317e462745cb8d7a142c2e548d78a0e183446f471b8a0e1c6a467c9e1156603ec5f9464b9d62192c48a4449889211da45cc39914ed08e619281df047113863228647039e3cac2e384e0912f2aa446b8a9091272f441cd8bfa90ff131c549401d84ce007242ac6010c6d20e6277842e905701b4037806b14320a72043c507010e336a3f5c507010e32ea3ecc127024a24223dece3506891bd637a83728f7310dc21c8609171d0fae1f583ed0e5508e608282388aab00ac68b4453a49a114c2aa463f836a18fa34dc22b054109862e282608bf70b4c3de426184c21a6c2fd8a528d3709842fd86bb10fd09861308ab88c0f268424d8a208bdb08dc55645d7873612722abc6c90d9a1b0428d855708de0ca403d846d243d172e30188548757005c1d545c38836286a20bc6c1082d0e3e300838e8907087c24142a18b8609840518bc7054226646ee91f48b87028c55985cb15062a4c1cd8607145e1a6a09ecab3162e04f45204577864a170a1c9c3270725110e22184bd0fb114ae2bb855689231aec60e44438bf2180c5d843b3890a29421d2c52b14c50cce03d835b05790bbe0738a8e84ab224c03d41d383ce141461c88e0825b0fac4ab40a381460b6c0e985cf0c7604b20e9c1d300ba19fc282825505de183c4c6889300750bbe50b80a303a601740f3863b0b9e0bbc21886811eba175c19942558146074c02e83250cfe24cc2fb863b0b9e095421882ef14ce3d72177c91714aa2b5a12ac1d300ba0c9437583930cfe24cc17785f70d82079c051863b0b9e162c12a8a13009210c43408f5d07060ccc1d942fb8bf2124212ac0cf22dd028e54282d30d0e074c33f83a50c1e028c02e889304aa47c441b803b171e0bec0e185590aca110c3438675098e2f844c087ea85f7028c34384430146074c02e83a50c1e19fc542889300762e3c12a84b705a61a4c26384bd05f6214c4c342fb80ba0e3434391f1106a1e0441b87cb0fd6121c0ef849d01ee04ac08482fb046e301a12ac3a504aa070c2b285cf0d0e028c5bb87b90fb2252c2f647b98b9e1a1c34a88370cea2a1416983a504aa070c2ac882b0aca028c24387b9176e25fc5da47eb9846)) (q (ReplayFast.packedGroup 6 0x41a406f82c4829703bc833815f01ce05b47fc814b033a41b429f854920e241bc5328737236e23ac26f84e50a3e41aa077c0ef0213031c73e40ef81ce03bc83781091f7a0e340af85271cfa41b42a4901707921d5490889850ed5042611e80ef81de3ef40848e7d02473fe4073852707b61dac38887570e32045480b4109820603be25b80ef094641c4073810920da14fc09840ef81ce12dc105815f02461ec407790688247057c073852722b21d5c08683c91ff205b480b40ef86ee0f3c01e85270af20f1483690710142115c29f9075202e215c13a876e81cf039c1e6906d0576419c077812302be0bac20d842b1e2e00f473e83058ed6031c65b42eba0da0c4c07742778986225a091c0ef20da0514091842b0531048e73e80e71e2e41b4077845b0246039c1e6906d01de116c0a2847d08362e7c13a8b2082470f3478b814508fa106c5cf827504ee487442340ef81de048c11ec11920dd089e0718b90824703bc73e82bb20ce41ac1bc906d01ce0f34834844f02463c5c3b5841d040e1c2c25087a520e2101422e81b919a5048e83580e720da41a422782bb20ce05140778e7d006e013c03483cd00d6048c0af817d02e6405c7fc80cb09660bac0ca870b20e21ca422e81b903530a7c06141238082463c077d06b0576419c83680e7079a05147de812307da41bc8348e7d094a00dc18282070c263c5c3d887b305324564389841b021a12cc4c88ff9202e137c0d480ee82473ef4835812320de0d740238b748247039c1e68e7d20d2048c10386131e2e1ec45ba9159044e1bf2091d06d01ce41a42278e7d20e601a415d9067079a12bc838832d02be048c028c45d006e41a42c38051028a032c0cb836923862474385859d0bca1ca411e829f20ca030c19781b51c163fe2196d06d01ce41a483983cd065a1c2c8d888d30b3633f42ce435d9f7a41b425b835d094641c422e823102610d767de906b01ce0f3473e8305065a1c2c8e5810d074d0cb673e876b16ea1bf478b43058576419c01b80e7079a057c2b58f1702fa05cc80b8ff9127a12ca15dd06d01ce0f341f3906f1cfa41a415d8fbd094a0c1483582070c263c5c3d8875922b2089e0b98226860b39f4834906f1f7a12941b78312857741b40a282bb084a0c1215dd06b01ce41b408a90691cfa0f9c83783cd05761d6478b820709420cb215dc0e720da045480b906920d639f41f3906f079a057c15d832d92ce41c215dc4a1065a12c2073c2bb01ce048e091901681cf051415d8e7d0196039c833803706ba04647de819720da41a44c2805f170e1c2c25785e50f4a41c4321841b19a22d9c0da84df1ff223ac3ca816320d610ac78b435d89ba0aee8378987057641c4349906f01ce419c1f5835d202d0fae08a8e7d1f7a0f6c2518b8686bb039c83385290e4641a2073d06901ce41bc1f5907109420d721f5c0e7057741b422e8cd104621c3a073d06907d641b4212906b06f610e478b8437086a106c08c8fbd1cfa137407380491ade35cc21f9071095e2e1c1ec90730d4e1b94083815f02ea0aec7fc443fa0da051489c43eb88ee41b21e0ce7d08723c5c212906b040e0f64839844f06f60f0463783ca878339f40638031083601243d6920300f2057c0b183a796463fe21b7c439084a3c5c16c906a865b470430940e7876e0cb40718fbd20d235bc6b9836f20de137473e83a701ce16142c48b74874f1a8483983d907170ed40e3907486df12941aecb8707ae39f2196cd6f1ae61594073868f130e3932189c145060b116c23e42f388ba11f2176caa1099d0b661eb8206844f04347fc420d87ae1294103c4a70ed507d62528b868327186c83a4157801641a20a7c16309be055c7fc414b822a3ef20a3d2110ed5051606b906c8273066c0cc9071047a4192097c31120b9040e6f88fbc81e733b467586e4818b19fc38d4095865a0d22026c68f0d5d00ee25d8e7a80531994307802900761642014c029050619a4332865d0cce213c01dc03b084a04ea014c665148e1b3c36080bb0c1e00a414e8095021e00ea014c6cd0cca197405d860f0b1a287401480c519ea112c92b845b01ae0bb439d80c3009a12b409c82b10e6a16e417985a3060a47ca062c0bb0df900a630786cd0b1a02ec36080c500521bf471b40c58c1e1b342c68a1d135e031409d86650cce1d7c1c540f184b604ea062c0bd0b1a1b3405d841b0c1e112c92b82ed0e4a1cec39c84ad0272015422b803d054a212c3999131057902ee33f8327011602ec06289091246039407886e30eb60e4c46b88c5017a02fc664868a81e3031448483271246039403680bb0116057c20d82750ade03c40798279044e08944d788a714d2464c4ce83750ace0e9c02680070b7201740818ae9079a176c17f8c5506de293c3628f6b0e623ca2081c0bb0d9203cc13c899d064e0314491806d2326089c48480e5044a29a402680f1114e26bc00385b90ace0b645f785e081e703c436480c512120c9c49180e500da022c33f80f3135e0e9c2be85351cea0c4c6d68e0081e7031448483271246039403680bb01e60d7445381c3074e00b4133810281e70ab419380c5124603c436480bb0cfe0544279820c81e3031448483271246039403680bb0cbe291c07880f310c2070c34e83a7005a099c1038d1d00ba1ff417f89f28207464c1a240f381e2031448483271246) (q (ReplayFast.packedGroup 6 0x240df803c801341b48388017028a002201cc0cb1cf9005e01c83cd001641ac834844f00aa01a401b8f6f028a419c836845d07da39f483980cb123a470c2c3859d0e1604e4394829f018606d40dc8ff91f7a0584028400b811e3c5c0299017006e3dbc0b3906d012e419c01f80170016106c73e89850609023e04780df20d903963978e7c81bf014c80b800b002d014e00b814500a63c5c836845b08560462029c097130a00dc04b8f6f00a63fe40b28e7d20ce00fc182841b0245014e0318017006e3dbc08e8fbd01b6014c83881a520da211414f906912fe12bc084809281370b14257873f0f66322204bd06d002e116c1f3813280730f9c8364017802e41c404d8ff900723c5c83781451cfa41b422d842b059e41a41eb809702be2a5406f4097894200dc7b787590542419c24a82ed0af1005e01c8f17002e023e215906c802f023c00b897c811f22948338461006e3dbc04d8ff901ba00e478b906f028a023c0af8c5f0e5a179463084df0282025c1b18e7c81c714fc23e409ba0da00e478b814508b610ac04d815f0951026e0a280391e2e10ac22d84a900723c5c07190710856116c837816f202e104c29480371ede0dd41c0906720d212541e784a10135038e278825a807341bc01b8f6f028a01cc01c80e3202e03240b380e520da41c40778ff909e206d428f88c720ce12540818fbd0202149c0fe410389e212ac08187690642340c57f40ef81c6041c80b40e3a0de01c401b8f6f1cfa031c83483d70ed6038c7fc816505c6043483680ef20cd038e1fb80e320e213c4897906c81cb0fdc071ce7d018e41ac836906f1cfa051422d80e308fa116c01b8f6f006605146b78d73083610ac213842508523c5c83383db00be0c14385815f02ce05943c891cb202e3fe433088cb12b23ef414f834d06b233e48328301034e0cda071d06f006e3dbc73e80330a4e038c20d846f0856109478b906707b6125402f8305173e1c3438881670c0a30ac3d487dd168e0e8c26985c504b9038e73e8145029e00545ba82cf20d23c5c07280e31ff1053e83780371ede00cc83383db00be1c2c8d8857920d1052e01b8f6f0066116c835906907ae1284253805e82671094005851d202d043601b8f6f02ca037438585e5021a0502091c0371ede3fe40b28e7d018e051483382e320da41bc22d81198a9211f2086c1a1033e41c483284610f41040e6bd82f70ed1002e73e810d20d200dc7b780cb02321c2c38887570246057c0b38f1707f21d64278898520e2002c081412388b6051423e85270a6e072c0cd90708233032c01b8f6f0066116c0a2805f079a11ea086c0371ede3fe406e8161032a39f401980cb021a1d543a99211236e017c0a080ef130904368348e7d019600dc7b780331ff206540b084b708b60fdc0a281cb0a4e11e41e683e700be1cbc833870b24223f2c8d891cb023204346448fbd037225fa083c0371ede058483781071cf904660a288c708b600dc7b787450df2211c15884cc820f00dc7b7906d01960b8c833851f20d2137c1eb872e81df137c28f40e588b6149c03880e5202e152407781a70f424192077d06f05ea0c1c83340e580c6115402a80371ede05140cd80c902ce31a40e5829f0eaa231c8eb81b11f7a12bc43640e3806e3dbc01c806308aa015429380dd0342059406f906f0a92405c064871910ae31a43a98275053e46dc0a086f909be0c0412b830304d6417206fc0371ede037422a84a10a1e137c28f90670af2083c62f40419ca60a8201ec133006f41a402080e31e2e00dc1138fbc806f00f4073803720de037c83383cf094a2e1c23783f081c700f401b906f01be419c1e780e720da11bc071803d01ce41b423780df006e41bc83383cf01de39f483580c7089e24742cd838a807b00dc83780df20ce0f3c020814505323c5c072906b083a00f47de8e7d0ad61dac16c870b09421e9408a90710f2a405c0dc814e807b0394835844f028a010414c8f1701be419c20e803d06ee00dc83783cf01ce149c2528c890f5a1ec43d487dd0742098426840e5828a010414c8f1720da00dc83780e70a4e03bc7de84a501ca25fc29f9017020e0f547fc410790321c62077c03720de037c83383cf008239f43b5870b236215e483884ab02450396020803720de037c83383cf01ce149c2528c890f6245643ee810d09a23fe415080e5085d038e0fa8fbc81bf41a401b906f1cfa0f5c01b906d1cfa01043ac8f1720d20124837876b0e16472c08380e301ca3ef47fc84a5021900de83680df20d2039c02085490a6e405c838803720ce046426c8fbd095e0f043f6403781ce152480b853720e239f4065906907a600dc02f870b001604647de40df89ae039a020c04120ce037c78b817d202e05cc7fc819501ce057c2938e7d006e032c0e587552422261402f404181be3c5c0be901702e63fe40ca81830082057c073906d1cfa41a42938d6f1ae6032c0e58755242216a481b890107ae41bc2f5829481bf41b406f8ff902ea052c80b8e7d01de419c0738d6f1ae605b483783e7052a10dc1d8858b0b1e2dd20b6c06d018e057c293906907ae1dac3888757039612c40cc90711022419206fc14b202e39f401880c700e6039c282815f0a4e051409a8719031a1d543a986d72422475c901876b00f20f3420d906d01be1c0c2a840df81ce14dc83881191f7a) (ReplayFast.packedGroup 6 0xe4c4a587ec81cf039c82282491d29016628d88411f01007e08c80270b421ba489e86b30cfa007c2fb86030c0a180402c815717822b7c5d78a150bb60c8c5b68933097606745da40599742016450f401f8232009c374913d0b42007c2ed81b998322c645fa8b99090a12ec6b6401f8232009c374913d0b76168460c8bf5189612140ab8bcb043e007a0abc1eb0a06055a00fc39b003e175a08cc5a11569009e01385a1156a009c2d081190367279407d8bf4836316840d7c237035b14cc004402781ee06b411b85a10226009c1218008835b297441d8119864a04640ef8c0e807f00fc24881ad0542084c22185cf0cea1f6c41b86970266405201fc4bd059606b4221803e835b25c40d685f90d7600fa0d6c5cf035a2f5c35d85f908762b9a0d6caf109922e1c617805c8357486474841a987362a6a0d3c68f12e9069633a81878d76061a01cc5f90b8200e2085c0fb043e0ba4131810b0ef906865988925170d067e2828bda81c31b4c4b080e0833b2344479419b8d8208e20cac6c31cdd064e0ce88ea82fb0c9c41540db8caa056c36586cf0d9a1b2440d82290522237c0d986c124b208bc06d894282e70db4405416d857e14b20b3c5fd083d0586302827c82af1b9c26c89670aa1053e17e84d90415052e2ea88cc82330bf408c4147883611dc85f414586421b0c32080c5172900ae360802b140904e62fe81338cea285a097c67b0b56086c69141238bf247ea08ec2fd0d61046637491b4822319ec378410d8c1e0a72084c99d1935041e10d82531f81040e30085c9043e39442c141018a2219144b540ff8c06268a077cf7f0d5a3e6a075cdff07a637b2026c5d50099039628185ac81c703ec2cc40df872a2e1a06ec5d3170d036e14780290b4d02962ce885c813f06b4520821b1565026e33f8b8081330c74132833d0631025e30686c10cfe02ec0068b8f00b9024e11b8008811f3db47bb82491c9501b6036892f0c0229645758af919ce12f466f89b31a0203dc193808b0dfe24240f08b0880db0174343892f0c020c8c047806d0a0e022c0ef81910d3203dc41b8cb30f962a2a036c60100da023e20a8c2f181901b642185f90c02277a02ac2591631014e2818de280a3203428940458c1e085a020c605090100fe2e785d2807b180410f84110c9221ba01cc617075d00de4b783fa806717e43028a36804b1b84369890e802f12d4579400b815a0acc56d40098012405c00b90691cfa002c1eb811d20dd002e01b8f6f006641b401c815f004a002c835906906f60154004901700d235bc6b9820706163c5c8cc816f1ff2037437980ff042a0dc481b80430bd500e683680250012405c00b800b20d641a41bd80371ede051473e811d006641bc16c83d71e2e184c18587590f621ea483387dd073e125420d8041099d00960049017002e06ac834802520de1284838803d20d2009483784a120e2002480b853f20d900960049017023a005a010c3111039005e7de9069001641ac01b8f6f1cfa00cc01280170042184a00bc025006e3dbc73e8033002e3ef406d800b20d641a41bd844f00aa002480b8069079a41b41eb83d920de41cc0889075007241c40d282c518e61cdc39f81ef194e1ecc20383cb11ca187c04980c71e2e0a1c7ee403980121d7480b4025804a39f400b8fbd20d2002480b84af094a41c48378039079a1d748364039a0da41a40049017001641ac897803909be10e43ca8f17028e1eea012c0371ede39f47de80db001641ac834844f0012405c83389850136009483884a5035e41bc29d803d99a241b201cc009202e14ec0a282f2802f00dc7b78fbd01b6002c8359069089e002480b8145083641b400b9067130a026c838845d01c5009601f8c8900431ec43d991590e262f9443640179f7a41b420d9069002e3c5c73e800b20d60084106906e804300240109016802f41b400490171ade35cc00b402187ce333a00bc759008a17ac1b84009a0da005c8348985004200dc7b7801720ce00fc004819b001641ac01c89ad2422017c73e40219cfa005c833800920d2026414f800b20d6114448e859b19f6064a00bc009033600dc7b7801700423ef40128a2d23ae1d54028829f013200f2028c00900423ef401280371ede036c005906b08a2066c0348039012500962579068804300841e68017001641ac0048451033601a46b78e7d009e032c0128ff900da06c40289073011e41bc029906909be0dec6bd8769012e263c4d685270a1647b41e5859b0bc21a9c37b8476812f01b40a2829f0186117c83a82ab054a04bc832408f8196013c005906b001211440cd8069028a14a40a581a9131d014e83480251ff206fc029800b20d6008473e80cb009e0f3400b800908a2066c034898f24ee149c6538795083611da029c0eb036201b401b8145053e030c22f907505560a94832905d19920c448968325013e27d2028c3d920d1009673e80cb006e3dbc0278017001641ac0048451033601a427280250e8e17940528751053e00f61c881c88043005c01e8ff900da01440d88e7d001641ac0048451033600dc7b78145009e00cc065805f0e161c448d887a500421d5c14f81cb0186117c83a906906f6184c469850b0c3e1022028c009006e3dbc7de8e7d0066032c02f81570e1500f6004800b20d600dc7b784e501c9005e01b8f6f02be059c3ac8f168013))))) (q (q (q (ReplayFast.packedGroup 6 0x1d240348063003a224444280210146220c446862302d6347c443885b012e223a010c8370eee084c7438882803b181441b876d1a95003e00e800f1135007600e821b11850076461867b00c6019c0ed864902c1003e00e800f00ca01a403189691102253468f87e90e9e008200ec8c300762434043801d12e605a43a5894d0f9a03ec6e8895e803b018447e831f1336003c0a2801c810f003c4404061801e1afc030885f0cf6188c3c786c7001e17e443b406180ca018c4a681370f1a1d34010c16b1185007627e85431bc5003e4cd803b001e0074006801d00c6019c44d88fd032a230a00ec069003a018c06f802100c2021c7a1401d803a018c06f806700c23c9c0108086803b007401080c100c2008406f806500c63bfc043c95f12e6142c4b440618042146a00ec02101be034c095806108e20072030c14903aa251200ec0df01a60c9c283806500c6007477f8945031e3bec08a8eeb095e257a00ec42d003a053406f802101a604ac05d850702a60184056885104f2228411783ab022501860a680df01a60c9c33e86f702a601843958a69010e0124070406180c20534234812b0a0e1094083412b81760184034806300ce14d4792830f071a09940a48a2f132a249c4c185f91b2615742e38da881a704ac010c0df064e0184032806300ce1404010815101a60c3c0c68ef704ce09940a384eb03ba04142079154828f14041938151031a102c0ee4021804202ec034806713062e144ca4021804224ea09bc6231185037e04580df025704ac4b940df81be022c280813700ca019c1439000826f18cc15c88f4825724ec032806900c625a44af8d551a661e6a06fc08b00ca01a4033893b01be25a44ca86030c71037e49d81510043265403480631aaa1efc404920b0c06019403385f5061223f2007c00f00420c9c06f40c19b5a38141a2402180d2018c03386c30d8204dc0108caf028e32fa010c13710361b04361808b0e2e0084139807b01823182007c6e700d2018c033800f026e49046578d9b247e1d7c2f38920801f150c0cd8179088a135428286e70a8e003c0b8855102fe05d40da8deb025505fe28286e709aa1544190844502fe060c6d18013102a04aa0bfc98b00ca018c0338ef7061e1c7420c819c82e311b403085470dce19f4032806300ce05fc0b88813055a3bda007c5470642262c28286e70cfa019403180671166153454b81e502fe05c477b800f0e3a06767808ef50b463bea0cdc35302f3230c26c80df0dce018c03383211136066c47788ed11e212ec0bc868f009a1abc47b85bb073209fa0cdc06300ce06520bcc32111da23c4032806313160f0c79f8179201d0586031806702c2181488b41958c461e2c0c48160807700ec4cd815b89b2007a0a3ce05033505160ad813681bf150c2a3403b80ca01a4031819512e600ec4b189491a3e1f8c3f491770f9a1d3c45d88e302d621f47d4889901be03dc6e8895a81bf06544b9803b03be01a403289631292347c3f287c500c624246aa8938807725a400f854309b60bf425b86e90cfa01940348063033a1fa43a7878f0076188c0e4851b028a24fc3e4816b01be3c8c4384145929a142c24682fd0dd2007c26d819d0fd21e3c31181c90e9e1f8c3eb87cd096e019403480630f9205ac1c681451316462449341458cfa21640d88869028a051c48841b19e561e9c43a86f7126100ee0ce87e30fae1f3445888a9115a12342858f2b007606c445a41c9833a1f8c3eb87cd11de23c447684870a163cac01d88f703631ac44c5419d80ca01a468f9109127d06560328063133619f4374801f033a06c455584db12a624645f58543032a15dc27f8873125a05ac8be87a683630674374867d0362150c2bb88808363150c0ca84ff1186253400f84b700ca018c07d816b0e961f3424f8dd109b6037e06f892a833b23f4374867d129a150c2bb88c300ca018c03386230f161e343e2874d02d634bc2c0860510d6252c42d41578a36210486541198d862682089c08b08921caa083c0d708ee18442244103805a222c52d40e7923e288c05d8fa0811f335466b86e4803f0bf400f402783b20c5a00fc027003e2972013c027003f06c400f40278dd244f458080270bb62b5c047801f0dd22c0489e85db15ae0f0c8584027962e007c013855a811f12ec57940598506087200fc6e9227a168402c801f0bb613045cc401f8b422c6400f8119004e1ba489e85bb0b42023c10f8de90ef6200c9298c3d0232023c374913d0b76087c0138de90ef6200c929877d0fa216840738dd117e9039e2d08c16811f046400f80270b4232ac515405980b2046401386e9227a16ec2d0808f0bb608ac1c680e7147627e4169810281cf18141c6821b01ce402458940e785a6354c7f3408f80b2007c08c86e9227a16ec2d085df0b1a039c5858b8b011e28d2073c6e9227a16842ef85a100b2046401380e7039e281c56b86050ddd039e374913d0b1a016408c85bb0b42039c25f8a450436410a073cafb1452023e169821b020e40fc1eb904280b30c8c00f86e90d6619742d0867d0a66023c02c81131fda252c3ad851b10822b6427780e682271ba442681df0d710166047805904de044a02cc01f004e16844a58058811f1ba489e85a10a66007c01385db0b1a055c0ce894b0a362104047419da2ce044a0abc1570a36210407341578dd2) (ReplayFast.packedGroup 6 0x195c32985b90c2a00dc2dd8601017218c2003c007006e16ec33f86570ca619f425b80af0b720fc430a838d06ae051e606897a80fb00dc33f86570ca619f415782b31671016602c82af0dba1b64163807d02a901b633f806d0541016602c867d006e19fc2ee899d0cae194c5bf40598566194c32b80370cfe19f459c405780b244cc158865b0dba19f417f8da700ae0c54047c05d0ff901661b58c7903be0d7c1b583cd0db619fc32d86dd0da21b640a38d51156e08ac2778059085e32c413a8181011e1cc40b28d18828f07ac1b58037015e37041f68dba815f19fc33e8277153e087c6068c12806f00dc0a380cf015e19fc32b86530dba19f436c8b8303aa05542da8904815f035c05780ab0cfe19f416181e502b235820a3c147006e05cc0e782c1032207f43148f10832300dc0e782c10db619f432c8191048a3c4422f846308ca143427a87f71c41064601b86570ca616d40d74173828e00dc36d867f0cae194c33e8659120a16d4788817308be118c232850d09ea1fdc0c88d650c16138a0c8c24f192505ce33e867f120a3c440a3803704160b043144147840e00de0f4803700ba135c3cc867f0db6196c36e86d10a1a30bc0f58b3b08da376c34d81730a3223fc1ef81a8806f19fc1308c3b006e0e343cc867f04c2303434c883f0ff220dc3bb86570ca6196c32c821907e6344c298850903ea06fc20b845b03222a6457c8e551f52274451387fb028e01720c8c7990cfe09846068699106e1f2c5ab80f70f3219fc1308c0d0d3220fc3fc86db0cae194c32d86dd0cb2344c298850903ea06fc20b88cf03222adc21582a0806f086433f8261181a1e6434c88370f96083c01b8c14843319fc1308bf283d319fc05680ab015e035c0f483f507e612dc1c6879904c21a6441b87cb041e2fcc33f8037093e2a6407b80fb08062742107c67f17d631dc60241fd8cfe19f40fe420b8cfe195c329867d243a0ff416481cf00162412103c99d232619fc32b86530cfa030c00581fd920a06ba0fac67f0cfa23620f2c67f1fe22274115413d8cfe098409e41d58cfa0bfc33f822b013e3542003c6570ca6001c2dc41cf8cfe19f42ff41af8cfa071c2bf8e2681bb185c62740699112311a028c051173201a406e8217172a0b9c53a40df8b3606ba028ca75173617e456b81cf00a20eea034ca7500d2037c1738b950dc21b4c36586df0b4e2b0c50085f7039e120206fc6df0dc21b2c1738b950da6169c505821b15ae1b7c37086cb05ce2e5436985a7141618345b98b9b0cf6073c31685231d0e2c9c4e3917701be289408ec151018101a6034860f03ca2e52034c0690da603740ea81e5172a2b5450487e7023a2e5a0f2c2e703ab2ae4034c069060229d40ea860f172a172416a406983ca07d42e08b25040e07f43078068840f183403441fd940e2b4c5378fa90ef6062406e801f16da01d44e184d9001907d60f280dd0b7623220f2c5f7039e29d40edc67b1b4907565cd8a75164e1f5450540dd973a073c2e781db01ba10ec58d40dd973a075448d80dd172a205c0eec16100b907565ce81d501bb173c0e78bd501b907560ea8b95173a076c5c68ad50b9e073c21d8817017627140e58b7a83b7173c0e785f901b9075648d8b9c83a703ec080413982c21bac1c9819f059e04e20bfc55f02fd07467d989d88397173c2638e5914f50536264814c8393210c3d582fa8373180c29740338066131c1df41b1908617e410d8606835327048fa419d85220a820cdc4ef0541051e0a3889c832b210c71e89fe80cb1c04032417f8d120eca0becab502f306cc0dc41758cde18820b8c5d50d1e2c0a0a4c53910c605220b5cfe70c9e11020b4c58d23b1058628180290135055e4f8827b14bd04ce099863d0c92481a0a9c67f05dd05362658bea801f003c17c414992d6087c53540df85a6264c7ad80de828f3fc40be41458bba041c2ef41398c1e00a412a413786820e5c45c412b8bb60ea457a865f0d6901d610d8074822b1ac436988ae82270024356908a821b0ec485340f9843e06a206fc1d12209034e01c8ab881832a8c06f8c33021a2c1c169867b01a62e245f180c11852176c07c844507de30b46018bbb090a180c51e8c3081f32f8c5518b07184a300c25c8eb901f203f4089800f090a2c1c34680d301822a8c169867b12ca1dd43be91770fa231dc5bb8c310df61f842b085630bfa0862089cb070d1a037c61980d3171204340608c290bb62a8c1698e871f52084c51885950b260e345bb85590ca1043606f8c3301a6136c5c4410789b6007a06fcaa301be2c1c5f181071c79037e06f821b1461037e2e7848318522f8c06f80bb13aa126c083c4bd1805037e2418c290146084c5dd8b77027230c2069cbe30ba219e41bf8c3081832a8c052c96b012f1914324821f0af5021e1c485b880d317245ca406780ce3d442998009038e1d9c03485d1076901a61268e9880cf37643b38f510a66019c86085450149019e6ec87671ea2055c4a58477218101967418eb30b463b22031c28d04590186191810c8077079c28286eb11ce18fc0e940218116284a00ec6790d8d003e007801d23e2003c343868511a9007641b8021001e09844bb801d106e008455c88370f821d24032806900c6355401d887702d6253201dc0bb1269008635d85f90c56003a00ec065001e098441b87870f12)) (q (ReplayFast.packedGroup 6 0x173c03a80bb0142108c41b808b15723ebc621408b8bf218aa03acf5d00ea022c524407593d63d742e7822280c700cc03785cf084620dc4f586750eee026a019cf5d00de173c01980630176028c10980ab05b62ac442140638b9e00fc21188370eee028433a818715723ebc0e84033807e173c2118837001a173c33a80750fb600cc0d8806280eb1ddc03a408b8116280a055c5cf086204cc44f40a18b9e108c41b81a517f1026e051821303921f6a01fc03f00cb3e6433a8065106e1ddc3ed80758c921aec5248fc1113d01962e781a2807f00fc0ee806e80bb061c5fc403f80de028c10985cf007e2b945588a82807f028427e806f0d82017404d80a30426173c0558065007e1e6434a88370eda1ddc74389b900ea27f2032c0a109fa01bc360805d0136028c10985cf00ca00fc3cc8a3315622b02055c0a109fa01bc360805d0136028c1098675113e27c452e8ab90a4624a44d3883700ca1db40ab40a180de028c1098b770142180c05591fb14b902ae30185f281432b940918bce8117185c4da40658a02054419082a718b9018e019819480771744028402f872a0142010c02f0d82030419281df0076022c031802101e2208a031c325005e077c01d808b0002465491d86c1004204a43a182fd033a1fda01dc6cd0d961b0c5b8881b031900be366832503be0a4406d818c80431b0431283328007135400f4001829e00040018021005e01bc0de402f8006000401083b1029e079c282852704ea057c1a683670bc640b46f781cd015e1d4c90182971e76032403b80311d55000e00086eb23d61414307809b01760e4c07f803b02720204910847b027500060f3850509ae16f4001814f0002173c2e48c508003135c2de850503ce0004001c5570135000600084d70b7a14142868c2f08da11d40f3814f23d60c94017800304c2066c1508555172625f40168205040607fc031880f03e219740b680dd167216c46254063864a14140f38b9323d61bac05780ab00c6228c50c834701121a0401f8b3d14662aca017c2130542314410f8a808007224c62840018dd630bc26b85bd0a0a14340f383cd0a4e09d40af834d035e07343aa875323da46dc032805b0e62241c057809b005e000c0008035014204b41dc8555052e3c52050c3cd069a06a40a2859b014241240558f348143234c1e380a10282412c0558f3682830ca472484df09e215540a08ff480cb057c293834d035e07343a991b70eaa47b426b85bd0a0a143461781e7079a1bac03287390352026c0a2859b1d46234c75283291216137c2788e57032639a2032c3cd03ce1bac2828307025a3acc75d88d30b3614cc0e38064835f141437581e7035e39c40968e76835f1bac1e681e70a0a09d40af805b0e6202bc0d782971e1106be0af8275079a1cc4282812d052e3c3a0d4c275205a3aac39889071e7600d4055904c832312ec02841739eea03020acc67b0f050556084801f0bc5053685590a509ca400a0a3c70707e20142011c6bb0045001e0038956827b001c5c74131800e190208fc0070ded043e00385ac81ff001c19540f3800e0ce2075c00711f50396003838281af001c3ad40cd800e332a05cc00704e102de0038f22815f001c4c640ab800e0a6a046c0070dc902260038670801f01bc051800f0176173c0288089001a05344f58f99122d0226003805d064a028c283860d06562e3c0f389330cce19743328669109e18243dc810f0ada30d403d400f80de028c30685cf0d260144716838d001e022435d82d681132bcc03780510d26028c3068e2d071a2f24007cab917f2173c7c78697106a1e0441e87b5106e1f2c264849b136e0b4c63b8497093e26c4245848901fa0f9410a8249001d01f627f80c08043001c28281e70dd60c8c308801100421d6c04589451266022440d822f16e101be1308b170d0e173c62785f9019901b607f805080d715c402840598b7e014202bc32103ae36ba01bc39900a1008e2fc816a80230394003c0230022001c33f867d06ce325a008c0111be6004400380510cfe19f41ec85e31c2d004600380510db619fc36e86d10cfa1b645528057076210e420d8037002237fc6e483d71c3e137429b85490a4e04947108d49011a03ca02bc0eb00ae07ec642405787a20f646404037998e32e41ec8c628047001c5524011800e19fc33e8366800f001c008806f004601ac42491a8800f001c01b85bb0cfa284433f891f0ce63692003c00724c201b43cc803f0cfe09844cc8f60800f001c02c80370cfe0512003c057000e36ea02bc0570dba0164368800706e600dc33f86570ca619f406b83ed16721c840984007806e01f402b86db0cfe195c32986d10cfa001c26b855124662ce2003c037000e487413a80bf015601641ad859b00ae0f3432b86530b72185405780b9016e11f41f6841b191e379c6a18df7173e032c48e8cc3089e18cc70340b7879a1b7436883f117da047c69f8c8b1b02374c6718d0705e202da05cc67d149a0fa470640af806e16ec057867d0cfe051c13b8635155e207a003c059006e015c2dd800701721e6434a88370f96055444e813c82ab098432b86530b72166c33f865b0cb211342318465082e07d46a28c931bf603045f980cb123a07da05cc67f0cfa314402c867f0cae194c32d867d0cb216e405c8159113a118c232841703ea361c1248c928173) (q (ReplayFast.packedGroup 6 0x7243f983e0811f2a4c001803b0cf22a7417e8ab5039227c43028db31b4901be00181070006056c5558a930c0200dc270806e80ff22f455c405780ae053203dc64d080101e60118c3680e7000c0a191c9022a2d6a038cbcb046e2b92034c06900e23a740e690d680e3072c0ea8ea080d3434474d81d1219d018e8438e811f86083484640579356075404e403f8cf6240a013c6ef16110076555896b13ad00660de83dc801f02f48c1400380c604b4001800f0cf60264363877f00322fac07f857501e1006633d8099025a0072001c12d0032000c04c8068803b20a43e8807b001f007404c803f0ef2077405d80dd003200740008027026600fc04c8779014619ec41487d104261e0c05580af001e12e40178c76807f007401380da803b006404c81b100ae00fc096800304360ba43bf801d014501961aa821b0cf61b1c3bf87ab1e9e0192037c1b9006e02b200cc0a30032026403786bb012101960cc87ef0312267c88c828101fa0a8c064807906761e4438a401980ca0064038806f0d76015c031867b00e6026405180dd11d201a43ef81e101ee01fa032c063011e19ec0688064811f039c04780db00c601cc04a80b30692048a059c32700e60e1204ac327012a0e1406e40b181f606d2053c15117b5003e0ae84b918ee003c1c680a6815b053c32540a794ce01bc0bf8138814317542ec813b13de046204ed0b3200a1394856409ba182073c748407b815e028c03d8dd0813317e4037409180c6028407d80698dde01a2043ce471f3a073c7c840839e5a401c0b28f7e80ff0c84037807f031501ce283809b010e054435e88010f061f7c04180730145021e28380dc810300bc04040838a0a075c0a84075807618da00cc0190d7a00fc03a80690902018a038c6d3004e020a01fc02700c9006608e86c302a200fc03880a7016202cc05a801903ca04f4290403f804e0c8401f866b0cda197c05c403f80ae021c361832102a2023401f81e5033a1504337818d062e457c06781ba807f015c04386c3027a0c840a8808d004e026406084e70a820634154809d22be00fc44580ad0336024204ec3210c3245d40cd883310cd026602b808702a2009c190866f02ae457c4188f67082609a422991751026003c0c6809d0b2d021e361813d0642054405f819302ea030202bc00d004f01bc031802700ae003a040c1b91e39015e35d896a804f01d430780bb00de018c35d867b004e0374051815907fe0704404838d005e17c445b8138807f0c841108318804f009c00c83210d8604740a8803f0b4e1bb40b681930a82063404080c304ca0ac418c402786421b0c043811d02a200fc2d3802708c206743378361062d009e01f800102a2047404c81e3160a0c84061802703b208c402b866f0cda0b7c16e831905520a2c0ce88950385021e00080bb00de021c0d480bb0002059c30788b70d21059e037816901ba00bc0514087810e01bc05d80dd0f2601a2043c13902ce000405d806f0c1e021c45b81a9871a05a606e83ff0156028c43280ae810f0894000806f017611dc3d781690146037401783ff0b86438c0d48463010d059e09c806f0176183c03a835124a20e3406e85bb02ce1f1c4128636807f054408e832103ca00fc06080710cd60e1c3078103135e1edc2cb41e5823a05440d1407f826a01fa0dac485093906c603280db0faa01ba068c13301ce023c30e407f98d6047203dc06301f60282039cc0b00dd000e001815b0142056c05180fb00c5000e07b86eb0a0a284c0f3832523d600040c581b10aa6034490e80030ebe1c2403d801301220ac403f400381ee06c400086eb03ce14145098553027a10f403980030ae501ce07b8a13000201cc0328063144201a20d8c0f703ca14dc31381e7064a03dc282818b00020ff409a81b100de018c032823301b506c60da81b10239079650985e90a0a079c192818b036a00040f2846f1b46004c4bc41e5942617a406886eb0a0a079c2958325031611ec4cb843d232a04f2012c08d019e0a5c01241dd801e087c03141d78156142c057405f879a017a028c3e300a107561e9805083a30f5c02841cf87b201420e6c3db00a1072e1e7805083930f0c02841bd897e01420dcc4c500a106c626f8524835f137c24941a989be31820d2c4df19dd030627b80c0834713e4060419d89f603020cdc40d0181065627680c08327145c060416d8a3203020abc48f0181054628080c0804f0c74013400b817a02cc005414f8b8e01420a2ca6116be2c7c16a8b6282830d94028400f801e314209cc00f18a904ce0078a70825b003c5084123801e2b8a07fc00f13b503c60078b0e81cf003c5b540dd801e2f4206dc00f168902be0078c1e8157003c62240a3801e2fea050c00f13d1026e0078a228107003c0418fb918a1022e8e887c7064e04d40c7826d00e606fc6aa84e5037101d600780e680df003c62b4069801e2c72032c00f1495018e0078aba807f11cc060403381ba01a2007c06f007e00cc03280630d76173c0078843155621fc48b400f80de00cc03280630c1e003c10985cf0bf204ca031c60f001e084c2e78f8f15721a5c41b877702662ac41748aef05b603ec05d89b6801f214c0074033807e173c01989eb00ea018c521868280c701d4031803f00de173c33a80bb0142108c41b818713c6072c61e407580c600cc4f5803f00de) (ReplayFast.packedGroup 6 0x232027c00304ea00b43568f1f00ee057c56c8146806300041638275019603a402782911e3e00c4217805f02be3822027c001058e09d4065899d2326016c0278047006a017c385870d24221d94901806720be01940f98343060249742a582a52129019e13a828705120a1478f808d00ee057c0b18ffd11b60652032d0790cde09d482f8bd303e623e43cb8ffd068e08d42a584592121018600185d90a65011e2999038806700cc00182490bb2176c2dd80470c0218dc40f87ff24a62ae2023c5ed14b100ce124846b0b76215400185bb0c6a176401940059c8e011c0288291000a01942db80c700be0004001806500c2176c02385550bb222ac7cf82411ee601441418f7b03f20a44002899d04ea1c2c38687652406097c2e68bcd1f2d011e7b480610b763394033821f008e2a4a033c0010006019403085d911563e7c019c5db0065019600180651f3a03bc7c881d11c8d01962dd808680c3000c043805d805a0fd435286ab0a79016600f89ca80af007c4e6404b80022d52023c6010c6e3cf440f4043803e2692016c00300ae010c2ed85d9005a410402390c3012a000c02390c300ae010c2ec8bf71569011e001800100ae010c2ec88aa808743040169041049e3a42016c00300ae00b42ec90c11d2209349308008805b00b46f8800300ae09040048fcd09b642f485784a5038e3064861823700a900b6001800100ae169426d802d0086090400486b50cc6430416388ab0506464c861831b24be167c5dc90a08087000c02b802d21821694820824b035900b6016804303560022021c00300ae1694299402d8006015c2ed8ff10aaa13bc1158043020600b40f78201213a000413a8057200e3a448c9829124be3cb485080c700621e5c599805e8087000c02b84db217a401c0258043008e3a448538f2d01063dfc06382e280af015c02c90af00d6163404d405980ae2b440354057835600240018057022a14ca02bd0411d22093c0d590c10012177c157807300d5003e23b813b0002003c25b8477005200ec02b8b5116aa2d340178c770f3e1f3a02bc003000200ec25b83dd00b21aac3568e191c2a43fc1638057001a2a0a02cc003000212dc1ee803b1b7a36e485f90c10d4e0b1c02b8a9d134e2a0c549850b064e00bc0a885a70219015e4b5843313922ecc5e3850b014d003e0008421001e0b32028c001058d00a6012805117d62aac33d8057177e00a40064057805200045ae80bb1472106c02b815f0cf61b1c30e87a300c9015e3028603147202ec5df405197d62aac61d8037029e2b3a012caab13ba007c07d8025047e30ec01b8598804b03ec010859900a20e34109802480a329b4014c6bb18850096001867b0296310c61f86bb0c2e17e402c8820804317e4621401f80022a4c5a8801317d607140008b5112da19ec02e40139526000c57980a517e605c45fa803917f1003601d84328003000c17e800302b600340008af700261dec38280208003000c006802502b600a400f84b700022fac0118b0c801b000c028802502b60034014801f096e024c60c80011d6e2faa028c00d0a6500860018107001a306402c862f15f9004e000802500262b9c0018029003e12dc0118afc802723cc014400180060094083800d000200a400f84b7007600843be80571ba21f3c3da817903920ba4009805080af00a44798af2804300343e88dd1004100960018001001a041c0148179004a000406f89b8804b003401480fb004314cc00b80088027003412481ac801b004c00180250b5e008400680031ea2153c000801f096e410441c80ee804b000c2d78021001a00940018f510a9e16bc000801f096e03bc426851500d500960018029043e153c00088ce8043000c2a780010052008410f88cf0052008410f80030a9e00a400f84b717e6008c62740218052004c0808003004216bc009854f00520ba43be87d117e6000c014801f096e1ba46e88f49093e126457c802f0c8e01045d68a2700fa043a010c0030a9e0004014801f096e00840ad8beb161230142fd89d68043004c0148ec70006004c014801f096e01ec0ad8bea8027000c2a780010052233c04b80030a9e0004014896b119d003600982bd0006007c006854901aa00043ae847f08ee26ec22d8335086a01f40d280568027000c00f800d0a921fd2006c00302b6000c37489bb0dea0c8c3fa400183be01bc048808f08ee000c03780010122004c1d8858d00ce0032009c09100d50006001800d064a1ba4010837300020a1c012817b030a04a40db80ed06361bd2000c00d012201bc0008477002601841d8806a8027000c006801f064a1ba41b98013012201bc000847700420ad415b8b750d420334035400d8006056c0068003064a1ba41ce40138006004c374832506e6041411d8128812b087c019406f80061ba4192806f243a056c08f86f48053000c0838029012a2a4c0178a82812b000c17e815b005211dc6de803b1b7202542198a78812b000c17e80950a9e056c0148477215e1c7c6de8db9003e12dc63b81c90fa2474453e40958006056c17e80290762025423b90a6812b00a409b834a8123041c001406f80061ba401080d68053000c0838003005201bc559860d042d023e0ad8002808b011400140298006023c54980950052058419a8aab00fa2a74001801f096e024455a409580de2aca048c50b0d12)))) (q (q (ReplayFast.packedGroup 6 0x11400c8c3f0072310a00ac0510ad201141218019000a0b4c02d801513ba00845a940158032003c11b90990972009c4e9400f983206cc75c40098b822f2a002c0b9016a00a4007803b00a202e430680db002a0014004856902fa090c11b81131ef240740e480fd038a274a00cc06500362c4431d896b006a2c5c05c8b010076006401f800f137202ec4fe4035806a17e458d4035803625ac58b8b110cf600d42b28b1900aa26fa01ac8290fa22bcc6d2803b0b822c64580811d09721d8c63b401b816a0454053865f163218ec0298b190b822c04579801b15ca180c0ed401b802e064400d4033837e05ca018c039189d00b60b586470c92478a013c0fb0059007607d80308037072487a40098fb2002200ac1270011002e0578008800b0494004400380de0022000c0090006002c000807b010601bc1d88146800700040018009002a0014005800100f601bc00d8091006a012200dc0090002020c00a80050036004c037800b00f616ec048806300920e3406e810b01b1006e00a80bc800b0024005800100f6020c05781bf066200cc028810f00fa1af402186bd003a001455580fb047e006c01340058d7a06e400289150779007600e894103720ef2019c009000202bc0088050802b002400080af01ae0142005c0090002020c037807b02aa00247b18009001610d400080af00f6000c21b808d01062d6c03783b701aa00541c6811b0eba16ec0538327021e0464072818105c2068c04881af0112156401984e900b2012c03589d28067037401a80cf17fa0362005c0090242046c000807b0eba020c057806f001604642818033021e0244034810d008e037401a80cf01f62012019cf630011002e000807b03c203fa001c00900f601bc3a080030e72072c39d40018012049c05380b3015a0144000800b01d203ac2d9400b8012014405380b30dae03c4090811b0daa040c01980c9055a002c336856517a601e409a816f01c2084c04280d9006a27ac4b5408597a627ac198808510f6297c539808e810b209c4b58b3c80f3063c04280f480d71af40358679007618046d2406b956601ac03c802f01f61af405586ef0aea18145e38a41017f1ddc3ce80ad0a06043c023834e815701ac58b407981f6121c0568599042225743018add157a181400889f680d703ec00d4043808625ac02b4063816a051a00bc07317b9000636b86d3056a0abc93080008013005c05580b9001100c603c802d15f2006403b402d9d720df4025401b806e18042cc4017816a0026016801b017e00c406085330012018c11b8b01162212e400b4063987e306458c84b9096900c600d80730b7602fc2998009006208dc029ca5d007a2c5a016c0c5005a16ec060402d8036431c03980bf005a00c66258b1918a6283455a402d803602fc031401b805a371406280ad018201ac053853300a2071c2ef819f003605f2016c0cb015602b403585330cba002401680c30212041402882b100a600441478017006227ca065c0a700d602b405540bf80f602fa062c0c5017e01ec05540c59b86018c055802d01de047c05bcab512d6312a055c0ff0059018e0e385330035016e00f89ce80933a7c86a81d121b500d6186808e806306440764005805a00140188121024a00d4056894701ce1fb40a34035805a00140928147009200b40028125006901260168031000a04940a0858b076218440284047819e00dc06c4035805a00c40028035028202ac09d80470a2a0ec45ad83b701e60b8405b884c808f00d4026800500920e34018802d0276045c0a080ab0b0a054c023808d018a06140bb815117d203346cf824305a2016c00b908f00c63c7a02dca0f0fa61dfc02d81b921ee4044272813e80b70b945554047864e014201ac031005a016c05781408063001401a8031020601ec2a58ec30202011c7408005005a045c0838e5d1d3e0bc402a4047800a011c299807b014e0abc4c482b501961b4c36b80510003000412340a180020512001c0010142000a091c1710005047e09580028227044c001404d809a000a08ec1a70005038600080e0823300044aa41159606000a084c0010211043600081a0820f0004216405380a6000a082c0010411040e000899c820300048c940ff80022ba207ec001074903c6000917e81df00044f640ed80022cc2075c00103d903a6000891281cf189c00140df97de000a06ec0010e79036e10b800281b300045d540d180022ee2067c0011659032e29e80028193000489940c79b3a000a061c0011991030635b8002817f1dc400140bd800220ba05cc4db000502d626c800281671abc00140af8d52000a056c6e7000502ae3518002814f1a3c00140a3800226a204ec0011379026e0008aca81330004562409780022d4204ac0011691024e0008b4a812300041a1408f8002298a043c00116b1020e2ea800280f71764001407780022b22039c5db000501be356800280d71acc001406780022b1a032c001159901860008b6080bf00045b4405d80022d9202dc6ab0005013e0008b1e808f000c2ed805c8063000c018805c806b00b409283f48067000419f4031800a00cc00180010bb2176c01686a90d461ab402d8117024201848478fc320360b1c0658197006203ac023803500be1c2c38691cb2406013c06c882d094a421a027c003019600b4354805b009e2e440c18185052e) (ReplayFast.packedGroup 5 0xe3c2c188070efe008403d804f026234b404e4021802e01840088601000a16ec10f8583100e1dfc00d800100a2087c04b8c4905d203dc07d89090145006601b8017043e00142dd8a9a8023018400285bb012e004401b8acf002d004600285bb012e002400b807b01f2024a004c011004201840058023001202ec009801917b600961d6802a8033004c0088023001202ec00c8099012e180c28281510102019a00cc00b000a000c05d8013012e166c11b85330e6a037c5ed847702a2423c0dc80950f26021a004c0090022005c07e87f100bd00260108009002201da004c0170032004404b80130066025c07d8008803f00bc07140198146004600b867b002200142dd8019003e0064008803913cd006600580170046009c2cd8327017614cc00c82370e6a037c2d381510d7a004c11b8005000619ec006847700522e9c0dc908e8033005c33d80050b76006458d401f803226da008c00b002e008c0138013000a16ec0af867b003e1e7440f878500da006458d88bf179e00940088b42803317e400c401f8016007c07d867b0eee1f2c0c3857505ca49344a7864f005e126457081b9157e00445864027804200c458b40238046009a019c1910095009e4fe80391491008e00b80050b7619ec3f3860500322c6a005c00b0009008601e80168037177c0024017800a005c5598083156a034c52e4017800a005c03d8ab50c0216ec33b8ab900331aec30b8820802f005c01b8a92802f00142dd807e802b01ec002401380e60012004c023013500160048a930cf22ae42fc8005156617240c388dc800b002455c8a5d00722ad4002804d0da6036a004c0190026002402885690f5e00540548b78802b0114009c009001f1aec3228149189d0026004800f12d62fca007c96b0026003c0048019008230ec0308a411e9e0df41ef801513c1004e0078009002602dc00080190cf6027c10f8c3b00c20df44f0801507be2f1c3c182930dde00343ef80d901ee02e408e81730daa313c0458c6a802b0024030801911c20442009c0090032004c10f8030802708dc2e08b3f0ec20942007c11500120064053896b0062312a004c019000a0144307800f015a045409180c70cba197c10980df1182004c1c68e870ef61df48d387d10012440c60c80b113c9002601d8017001217040d98726801f014400c8045003600540108027001d00862e0805c801f00842e0800e804f014402280150042006c00c80bb001219ec2e0860318321bbc53f87c30972172c07b8033168100862e08bf4802b014400d8569008a090c00c80050cf6005405d802108662e9a010c67b004212e484c843300e100862198bb28037)) (q (ReplayFast.packedGroup 3 0x11dc707800c800f00040028083001200a45fa81b90006034404880ff21b5000600b800f000e004400d80010016005c33d800d00a203dc4848bc6800f004400d80010016005c33d800d025e29045e38101000d00464b580168017004402d40078016001a00cc00b1f71004600c80570022005c4f08bc7005e180c07140118042278401080570022064460a40118042015c008801701f600b458a805101f60b4c7798575017e0072010c0a5002d004600580050b76018400880970012008401b807b004604c40504023800a018404b8021006e01ec004801703a60272010c00b002e018410f80050b76180400880970012) (q (ReplayFast.packedGroup 2 0x94001800d01be001c00b8bcb003e2792006c00f001600040028083001228540068a44801f0004002808300122c62006c0171f521dec38280748017014400b8001000a020c00480bb02f1001e0008005010600245fa4003800200140418003002e19ec004805d17ea2c6401481b906fa279400380191796) (ReplayFast.packedGroup 1 0x400a8009000600846254003802600060008005010600240058b7d0012002c00080050106)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33351 : (runProg 6 (evenMask 217) (s33351,get4 s33351 0) p33351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h56 h63 h64 h68 h76 h84 h88 h90 h91 h99 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33351 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,(R Z7338 u40 40),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5235,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,(R Z5794 u107 107),Z1885,Z1885⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6648 u99 99),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z287,(R (R Z4119 u63 63) u127 127),(R Z7607 u40 40),Z287⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5371 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2082 u120 120),(R Z5998 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3018,(R (R Z6813 u40 40) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),(R Z4430 u106 106),Z7849,(R Z462 u12 12)⟩,⟨Z1447,(R (R (R (R Z5480 u63 63) u91 91) u107 107) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2384 126),Z6204,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3331,Z6931,Z3331,Z3331⟩⟩,⟨⟨Z693,(R (R Z4690 u63 63) u127 127),Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z5674 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6430 u40 40),Z2585,Z2585⟩,⟨Z3572,(R Z7134 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7445 u28 28),(R u65 Z28 65)⟩,⟨Z881,(R (R Z5273 u106 106) u117 117),Z881,Z881⟩,⟨(R (R Z1948 u40 40) u46 46),Z5818,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2851 u63 63),Z6702,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4258 u90 90),(R (R Z7736 u28 28) u40 40),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5395 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,Z6036,Z2194,Z2194⟩,⟨Z3105,(R Z6852 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z584 76),(R Z4500 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 Z1536 126),(R Z5517 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2451 u127 127),(R Z6266 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3382,Z6968,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4933 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z5712 u106 106),Z1735,Z1735⟩,⟨Z2623,Z6484,Z2623,Z2623⟩,⟨Z3618,Z7168,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R (R Z7526 u28 28) u40 40),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R (R Z5302 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R Z5848 u117 117),Z1969,Z1969⟩,⟨(R u57 Z2940 57),(R Z6740 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7761 u28 28) u40 40),(R u71 Z332 71)⟩,⟨(R u88 Z1210 88),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2248,(R Z6084 u40 40),Z2248,Z2248⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6876 u40 40) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z621,(R Z4562 u106 106),Z621,Z621⟩,⟨(R Z1600 u91 91),(R (R Z5580 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2490,(R Z6332 u40 40),Z2490,Z2490⟩,⟨Z3441,(R Z7020 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z768,Z4994,Z768,Z768⟩,⟨Z1771,Z5738,Z1771,Z1771⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6554 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3672,(R Z7220 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,(R Z4062 u91 91),Z7576,Z194⟩,⟨Z1047,(R Z5347 u90 90),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z5934 u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6761 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4362 u91 91),(R Z7800 u99 99),(R u1 Z405 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5460 u91 91) u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2306,(R Z6144 u99 99),Z2306,Z2306⟩,⟨(R u126 Z3208 126),(R Z6896 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z653,(R (R (R Z4620 u63 63) u107 107) u127 127),Z653,Z653⟩,⟨(R u88 Z1641 88),(R (R Z5642 u63 63) u127 127),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u57 Z2524 57),(R Z6382 u40 40),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3509,(R Z7075 u99 99),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5046 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1839 u40 40),(R Z5766 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6604 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3735,(R (R Z7273 u40 40) u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R Z7359 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z5254 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R (R Z5798 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2790 62),Z6664,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,Z4200,(R Z7614 u99 99),Z292⟩,⟨(R u88 Z1106 88),(R (R Z5375 u90 90) u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u57 Z2091 57),(R Z6008 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),(R (R Z6839 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4450,Z493,Z493⟩,⟨(R Z1472 u30 30),(R Z5488 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2401,(R Z6216 u40 40),Z2401,Z2401⟩,⟨Z3341,Z6938,Z3341,Z3341⟩⟩,⟨⟨Z700,(R (R Z4706 u63 63) u127 127),Z700,Z700⟩,⟨(R u65 Z1704 65),(R (R Z5686 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z6440,Z2596,Z2596⟩,⟨Z3591,Z7148,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7461 u99 99),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5280 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,(R (R Z5827 u63 63) u127 127),Z1953,Z1953⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6713 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4267 u90 90),(R Z7744 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5401 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,Z6049,Z2202,Z2202⟩,⟨Z3115,(R Z6860 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z4514 u106 106),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1547 u90 90),(R Z5538 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2461,Z6284,Z2461,Z2461⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R Z4953 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,(R Z5717 u107 107),Z1750,Z1750⟩,⟨Z2644,(R Z6536 u28 28),Z2644,Z2644⟩,⟨Z3633,(R Z7183 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R Z7539 u99 99),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1975,Z5855,Z1975,Z1975⟩,⟨(R u57 Z2944 57),(R Z6744 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4319 u91 91),(R Z7765 u28 28),(R u7 Z336 7)⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R Z5437 u91 91),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2256,Z6100,Z2256,Z2256⟩,⟨(R u126 Z3195 126),(R Z6883 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z628,(R Z4583 u106 106),Z628,Z628⟩,⟨(R (R Z1604 u91 91) u127 127),Z5601,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2498,Z6342,Z2498,Z2498⟩,⟨Z3452,Z7038,Z3452,Z3452⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5011 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,(R Z5743 u117 117),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6562 u28 28),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨Z3707,(R Z7249 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4075,(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1060,(R (R Z5354 u90 90) u107 107),Z1060,Z1060⟩,⟨Z2057,(R Z5960 u68 68),Z2057,Z2057⟩,⟨(R u121 Z2960 121),(R Z6771 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7810 u40 40),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5465 u91 91) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),Z6160,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3303 126),Z6900,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4647 u63 63) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u88 Z1646 88),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u121 Z2542 121),Z6394,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,(R Z7090 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5056 u63 63) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1856,(R Z5772 u106 106),Z1856,Z1856⟩,⟨Z2731,Z6616,Z2731,Z2731⟩,⟨Z3741,(R Z7284 u40 40),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R Z7388 u40 40),(R u65 Z20 65)⟩,⟨Z859,Z5261,Z859,Z859⟩,⟨Z1919,(R (R Z5803 u107 107) u117 117),Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z6676 u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z296,Z4231,(R Z7624 u40 40),Z296⟩,⟨(R u88 Z1114 88),(R (R Z5380 u90 90) u106 106),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u121 Z2128 121),(R Z6016 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z6843 u28 28) u40 40) u68 68),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z519,Z4471,Z519,Z519⟩,⟨Z1487,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1487,Z1487⟩,⟨(R Z2425 u63 63),Z6236,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3355,Z6946,Z3355,Z3355⟩⟩,⟨⟨Z704,(R (R (R Z4717 u63 63) u117 117) u127 127),Z704,Z704⟩,⟨Z1714,(R (R Z5692 u63 63) u127 127),Z1714,Z1714⟩,⟨Z2607,Z6448,Z2607,Z2607⟩,⟨Z3606,(R (R Z7153 u40 40) u99 99),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R Z7472 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5291 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1957,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1957,Z1957⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R Z6721 u28 28) u68 68),(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4279 u90 90) u107 107),(R (R Z7750 u28 28) u99 99),(R u71 Z324 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5406 u90 90),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2210,(R Z6062 u28 28),Z2210,Z2210⟩,⟨Z3119,(R (R Z6866 u68 68) u99 99),Z3119,Z3119⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4531,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1558,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1558,Z1558⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6304,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3415,(R Z7000 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),(R Z4959 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u106 106),(R (R Z5721 u107 107) u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2661,(R (R Z6542 u28 28) u99 99),Z2661,Z2661⟩,⟨Z3647,(R Z7195 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R Z7548 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u7 Z1992 7),(R (R Z5862 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),(R Z6748 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4330 u91 91) u106 106),Z7772,(R u71 Z364 71)⟩,⟨Z1235,(R Z5446 u91 91),Z1235,Z1235⟩,⟨(R Z2267 u12 12),Z6120,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u126 Z3200 126),Z6887,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z635,(R Z4594 u107 107),Z635,Z635⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5616 u63 63) u106 106) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2503,(R Z6362 u28 28),Z2503,Z2503⟩,⟨Z3469,Z7055,Z3469,Z3469⟩⟩,⟨⟨(R Z783 u12 12),(R Z5023 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1821,(R (R Z5752 u63 63) u127 127),Z1821,Z1821⟩,⟨(R u56 (R u20 Z2685 20) 56),Z6580,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3713,(R Z7255 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4087 u107 107),(R Z7594 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5359 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2069,(R Z5972 u68 68),Z2069,Z2069⟩,⟨(R u121 Z2964 121),(R Z6785 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4387 u107 107),(R (R Z7825 u40 40) u99 99),(R u65 Z430 65)⟩,⟨Z1358,(R (R Z5471 u91 91) u106 106),Z1358,Z1358⟩,⟨Z2336,Z6172,Z2336,Z2336⟩,⟨Z3318,(R Z6912 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z681,(R (R Z4670 u63 63) u127 127),Z681,Z681⟩,⟨(R u88 Z1652 88),Z5661,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2563,(R Z6411 u28 28),Z2563,Z2563⟩,⟨Z3531,(R Z7100 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1866 u68 68) u99 99),(R Z5777 u106 106),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨Z2740,(R Z6632 u99 99),Z2740,Z2740⟩,⟨Z3757,Z7298,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,(R Z7416 u99 99),(R u65 Z24 65)⟩,⟨Z869,Z5266,Z869,Z869⟩,⟨(R Z1923 u117 117),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2828 56),(R Z6683 u40 40),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4247,Z7628,(R u7 Z305 7)⟩,⟨Z1119,(R (R Z5384 u90 90) u107 107),Z1119,Z1119⟩,⟨(R Z2159 u46 46),(R Z6024 u68 68),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6847 u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4487,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1497,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1497,Z1497⟩,⟨Z2431,(R Z6254 u28 28),Z2431,Z2431⟩,⟨Z3375,Z6963,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4730 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,(R (R Z5701 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2612,(R Z6468 u99 99),Z2612,Z2612⟩,⟨Z3613,Z7161,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7496 u40 40),(R u1 Z40 1)⟩,⟨Z928,(R (R Z5297 u63 63) u127 127),Z928,Z928⟩,⟨Z1963,Z5841,Z1963,Z1963⟩,⟨(R u57 Z2935 57),(R Z6731 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4306 u90 90),(R Z7756 u28 28),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,(R Z6074 u99 99),Z2243,Z2243⟩,⟨Z3124,(R Z6870 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z606,Z4547,Z606,Z606⟩,⟨(R Z1578 u63 63),(R (R Z5571 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2486,Z6320,Z2486,Z2486⟩,⟨Z3425,(R Z7011 u40 40),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u106 106),Z5730,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2665 u99 99),(R (R Z6549 u28 28) u40 40),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3663,(R Z7205 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3939 u107 107),(R Z7559 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,(R (R Z5321 u90 90) u91 91),Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z5890,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2952 121),(R (R Z6757 u68 68) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z387,(R Z4346 u91 91),(R Z7779 u99 99),Z387⟩,⟨(R u57 Z1250 57),(R Z5456 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2287 76),Z6136,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3204 126),Z6892,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z649,(R Z4614 u107 107),Z649,Z649⟩,⟨Z1635,(R Z5634 u117 117),Z1635,Z1635⟩,⟨Z2507,Z6372,Z2507,Z2507⟩,⟨Z3500,(R Z7063 u40 40),Z3500,Z3500⟩⟩,⟨⟨Z788,(R Z5038 u117 117),Z788,Z788⟩,⟨Z1828,(R (R Z5759 u106 106) u107 107),Z1828,Z1828⟩,⟨Z2700,Z6592,Z2700,Z2700⟩,⟨Z3725,(R Z7267 u40 40),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z269,(R Z4108 u117 117),(R Z7600 u40 40),Z269⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z5364 u90 90) u107 107),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2078,(R (R Z5990 u28 28) u68 68),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6796 u28 28) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z450,(R Z4408 u117 117),(R Z7836 u40 40),Z450⟩,⟨(R Z1363 u28 28),(R (R Z5475 u91 91) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,Z6188,Z2345,Z2345⟩,⟨Z3322,Z6923,Z3322,Z3322⟩⟩,⟨⟨Z686,(R Z4680 u117 117),Z686,Z686⟩,⟨(R u1 Z1666 1),(R Z5666 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z6420,Z2579,Z2579⟩,⟨Z3566,Z7105,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z5217 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z1873,Z1873⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6640 u99 99),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3762,(R Z7322 u28 28),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R Z7354 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5243 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1888,Z1888⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6652 u99 99),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z288,(R Z4191 u90 90),Z7609,Z288⟩,⟨(R u88 Z1103 88),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2083,(R Z6000 u68 68),Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z6816 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4434 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1459,(R (R Z5484 u91 91) u117 117),Z1459,Z1459⟩,⟨(R u126 Z2388 126),(R Z6208 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3333,Z6934,Z3333,Z3333⟩⟩,⟨⟨Z695,(R (R Z4691 u63 63) u127 127),Z695,Z695⟩,⟨(R u65 Z1694 65),(R (R Z5676 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,(R Z6432 u40 40),Z2586,Z2586⟩,⟨Z3574,Z7143,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R (R Z7446 u28 28) u99 99),(R u65 Z29 65)⟩,⟨Z882,(R (R (R Z5276 u63 63) u106 106) u127 127),Z882,Z882⟩,⟨(R Z1949 u46 46),(R Z5819 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6704,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4260 u90 90),(R (R Z7741 u28 28) u99 99),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z6040,Z2196,Z2196⟩,⟨Z3106,(R (R Z6856 u68 68) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u76 Z585 76),Z4506,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1541 126),(R (R Z5520 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6268 u99 99),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3384,Z6969,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4937 u90 90) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1738,(R (R Z5713 u106 106) u117 117),Z1738,Z1738⟩,⟨Z2632,Z6488,Z2632,Z2632⟩,⟨Z3619,Z7170,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R Z7527 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5303 u117 117),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1971,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1971,Z1971⟩,⟨(R u57 Z2941 57),(R (R Z6741 u68 68) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7762 u28 28) u40 40),(R u71 Z333 71)⟩,⟨(R u88 Z1222 88),(R Z5431 u91 91),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2250,Z6086,Z2250,Z2250⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6877 u40 40) u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z623,(R Z4566 u106 106),Z623,Z623⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2491,Z6334,Z2491,Z2491⟩,⟨Z3443,Z7024,Z3443,Z3443⟩⟩,⟨⟨Z773,Z4997,Z773,Z773⟩,⟨Z1773,(R Z5739 u117 117),Z1773,Z1773⟩,⟨(R u20 Z2676 20),(R Z6555 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3674,(R Z7222 u40 40),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4068,Z7577,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z5954 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6762 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4363 u91 91),(R Z7803 u40 40),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5462 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2308,(R Z6150 u40 40),Z2308,Z2308⟩,⟨(R u126 Z3209 126),Z6897,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,Z4643,Z654,Z654⟩,⟨Z1642,(R Z5643 u117 117),Z1642,Z1642⟩,⟨(R u57 Z2525 57),Z6387,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3512,Z7076,Z3512,Z3512⟩⟩,⟨⟨Z798,(R Z5047 u117 117),Z798,Z798⟩,⟨(R Z1843 u40 40),(R (R (R Z5767 u63 63) u106 106) u127 127),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6610 u40 40),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3737,(R Z7275 u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R Z7370 u99 99),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z5257 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z5800 u107 107),Z1899,Z1899⟩,⟨(R u62 Z2792 62),Z6672,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,Z4206,(R Z7616 u99 99),Z293⟩,⟨Z1108,(R (R Z5376 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u57 Z2093 57),(R (R Z6010 u40 40) u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3033 57),(R (R Z6840 u28 28) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4466 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1475,(R Z5489 u91 91),Z1475,Z1475⟩,⟨Z2402,Z6224,Z2402,Z2402⟩,⟨Z3351,(R Z6939 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z701,(R (R Z4707 u63 63) u127 127),Z701,Z701⟩,⟨(R Z1706 u99 99),Z5688,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2598,Z6443,Z2598,Z2598⟩,⟨Z3594,Z7149,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R Z7463 u40 40),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1954,(R Z5828 u117 117),Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6714 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4274 u90 90) u106 106),(R Z7745 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6051,Z2204,Z2204⟩,⟨Z3116,(R Z6861 u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4519 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1553,(R (R Z5547 u106 106) u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6292,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3390,(R (R Z6994 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R Z4954 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,(R Z5718 u107 107),Z1751,Z1751⟩,⟨Z2646,(R Z6537 u28 28),Z2646,Z2646⟩,⟨Z3642,Z7185,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7540,(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R (R Z5312 u63 63) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1976,(R (R Z5856 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u57 Z2945 57),(R Z6745 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4322 u91 91),(R Z7766 u28 28),(R u7 Z339 7)⟩,⟨(R (R u88 Z1232 88) u120 120),(R (R Z5439 u91 91) u117 117),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨Z2259,Z6104,Z2259,Z2259⟩,⟨(R u126 Z3197 126),Z6884,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z629,(R (R (R Z4586 u63 63) u106 106) u127 127),Z629,Z629⟩,⟨(R (R Z1605 u91 91) u127 127),Z5603,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2500,Z6348,Z2500,Z2500⟩,⟨Z3454,Z7045,Z3454,Z3454⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5012 u106 106) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,(R (R Z5746 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u20 Z2681 20),(R Z6568 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3708,(R (R Z7250 u28 28) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4079,(R Z7591 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5356 u90 90),Z1070,Z1070⟩,⟨Z2058,(R Z5962 u68 68),Z2058,Z2058⟩,⟨(R u121 Z2961 121),(R (R Z6772 u68 68) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4370,Z7812,(R u65 Z424 65)⟩,⟨Z1352,(R (R Z5467 u91 91) u106 106),Z1352,Z1352⟩,⟨(R Z2320 u46 46),Z6162,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3306 126),Z6901,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4648 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u88 Z1649 88),(R (R Z5652 u63 63) u127 127),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u121 Z2547 121),Z6400,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,Z7091,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z803 76),(R Z5197 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1858,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1858,Z1858⟩,⟨Z2732,Z6620,Z2732,Z2732⟩,⟨Z3752,(R Z7285 u40 40),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7404 u99 99),(R u65 Z21 65)⟩,⟨Z864,Z5262,Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5805 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6680 u40 40),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z297,Z4234,(R Z7625 u40 40),Z297⟩,⟨(R u88 Z1115 88),(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6018 u68 68),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3071,(R (R Z6844 u28 28) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4474 u106 106),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1490,(R Z5494 u91 91),Z1490,Z1490⟩,⟨(R Z2426 u63 63),Z6240,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3359,(R Z6954 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R (R Z4718 u63 63) u117 117) u127 127),Z705,Z705⟩,⟨Z1720,Z5696,Z1720,Z1720⟩,⟨Z2608,(R Z6456 u28 28),Z2608,Z2608⟩,⟨Z3609,(R Z7154 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7479 u40 40),(R u1 Z37 1)⟩,⟨(R u20 Z919 20),Z5292,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1960,(R (R Z5837 u63 63) u127 127),Z1960,Z1960⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R Z6724 u68 68) u99 99),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4282 u90 90),(R (R Z7751 u28 28) u99 99),(R u71 Z325 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2212,(R Z6064 u28 28),Z2212,Z2212⟩,⟨Z3120,(R (R Z6867 u68 68) u99 99),Z3120,Z3120⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z4537 u117 117),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1564,(R Z5562 u117 117),Z1564,Z1564⟩,⟨Z2481,(R Z6312 u28 28),Z2481,Z2481⟩,⟨Z3417,Z7006,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z745 71),(R Z4960 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u106 106),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2662 u99 99),(R (R Z6543 u28 28) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3651,(R Z7197 u40 40),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R Z7550 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,⟨(R u7 Z1993 7),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z6749 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4334 u91 91) u107 107),Z7773,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u57 Z1239 57),(R Z5449 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2268 u12 12),Z6124,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u126 Z3201 126),Z6888,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z644,(R Z4595 u107 107),Z644,Z644⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5623 u107 107),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2504,(R Z6363 u28 28),Z2504,Z2504⟩,⟨Z3470,Z7056,Z3470,Z3470⟩⟩,⟨⟨(R Z784 u12 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1822,(R (R Z5754 u106 106) u107 107),Z1822,Z1822⟩,⟨(R u20 Z2686 20),(R Z6582 u40 40),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3715,(R Z7258 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z247,Z4095,(R Z7595 u28 28),Z247⟩,⟨(R Z1075 u117 117),(R Z5361 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2071,(R Z5976 u68 68),Z2071,Z2071⟩,⟨Z2965,(R (R Z6786 u68 68) u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z431 65),(R Z4388 u107 107),(R Z7827 u99 99),(R u65 Z431 65)⟩,⟨Z1359,(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),Z1359,Z1359⟩,⟨Z2339,Z6176,Z2339,Z2339⟩,⟨Z3319,Z6915,Z3319,Z3319⟩⟩,⟨⟨Z683,(R (R Z4671 u63 63) u127 127),Z683,Z683⟩,⟨Z1655,(R (R Z5662 u63 63) u127 127),Z1655,Z1655⟩,⟨Z2566,(R Z6412 u28 28),Z2566,Z2566⟩,⟨Z3534,(R Z7102 u40 40),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),(R Z5210 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1867 u68 68) u99 99),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨Z2741,(R (R Z6634 u40 40) u99 99),Z2741,Z2741⟩,⟨Z3758,(R Z7300 u99 99),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R Z7418 u40 40),(R u65 Z25 65)⟩,⟨(R u20 Z875 20),(R (R Z5267 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1924,(R (R Z5812 u107 107) u117 117),Z1924,Z1924⟩,⟨(R u56 Z2832 56),(R Z6688 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4251 u63 63) u127 127),Z7630,(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5388 u90 90) u107 107),Z1121,Z1121⟩,⟨Z2160,(R Z6028 u68 68),Z2160,Z2160⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6848 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4490,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1498,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1498,Z1498⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6256 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3376,(R Z6964 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4731 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨Z2613,Z6472,Z2613,Z2613⟩,⟨Z3614,(R Z7163 u40 40),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7522 u28 28),(R u1 Z41 1)⟩,⟨Z943,Z5298,Z943,Z943⟩,⟨Z1965,(R (R Z5842 u63 63) u127 127),Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R Z6733 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4307 u90 90),(R Z7757 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,(R Z6075 u99 99),Z2244,Z2244⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6872 u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4551 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1579 u63 63),(R Z5573 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2487,(R Z6324 u99 99),Z2487,Z2487⟩,⟨Z3427,Z7014,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4978 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u106 106),(R (R Z5731 u63 63) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R (R Z6550 u28 28) u40 40),Z2666,Z2666⟩,⟨Z3665,(R Z7210 u40 40),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4055,Z7561,(R u20 Z157 20)⟩,⟨Z1032,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z5902,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2953 121),(R Z6758 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4350 u91 91),(R Z7787 u40 40),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R Z5457 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u76 Z2288 76),Z6138,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3205 126),Z6893,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z650,(R Z4615 u107 107),Z650,Z650⟩,⟨(R u88 Z1637 88),Z5636,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u57 Z2509 57),(R Z6374 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7066,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z790 76),Z5040,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1833,(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),Z1833,Z1833⟩,⟨Z2706,Z6596,Z2706,Z2706⟩,⟨Z3727,Z7268,Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z270,Z4114,Z7601,Z270⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5367 u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2079 u120 120),(R (R Z5991 u28 28) u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6801 u40 40) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4418 u63 63) u127 127),(R Z7843 u40 40),Z459⟩,⟨(R Z1365 u28 28),(R (R Z5476 u91 91) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2346,(R Z6196 u28 28),Z2346,Z2346⟩,⟨Z3323,(R Z6925 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z687,Z4686,Z687,Z687⟩,⟨(R u1 Z1672 1),(R (R Z5668 u106 106) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z6422 u99 99),Z2581,Z2581⟩,⟨Z3568,(R Z7113 u40 40),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5218 u91 91) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1876,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1876,Z1876⟩,⟨(R u62 Z2777 62),(R Z6642 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z7325 u99 99),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R (R Z7355 u28 28) u99 99),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5249 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z5796 u107 107),Z1893,Z1893⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6656 u40 40),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z290,(R Z4195 u91 91),Z7610,Z290⟩,⟨(R u88 Z1104 88),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u88 Z1104 88),(R u88 Z1104 88)⟩,⟨(R u57 Z2086 57),(R (R Z6002 u68 68) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),(R Z6817 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4438,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1461,(R Z5486 u91 91),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6212,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3335,(R Z6936 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z696,(R Z4696 u117 117),Z696,Z696⟩,⟨(R u65 Z1695 65),(R Z5678 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z6436,Z2589,Z2589⟩,⟨Z3575,(R Z7145 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7450 u28 28),(R u65 Z30 65)⟩,⟨Z897,(R Z5278 u107 107),Z897,Z897⟩,⟨Z1951,(R (R Z5822 u63 63) u127 127),Z1951,Z1951⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6708,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4262 u90 90),(R Z7742 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5397 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨Z3107,(R Z6857 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4510 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1542 126),Z5527,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6272,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3385,Z6976,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4942 u90 90) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,(R Z5715 u106 106),Z1741,Z1741⟩,⟨Z2635,Z6492,Z2635,Z2635⟩,⟨Z3620,Z7173,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7528 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5306 u63 63) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1972,(R (R Z5852 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u57 Z2942 57),(R Z6742 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,(R Z4316 u91 91),(R Z7763 u28 28),Z334⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5432 u91 91),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2253,Z6092,Z2253,Z2253⟩,⟨(R u62 Z3181 62),(R Z6878 u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z625,(R Z4570 u106 106),Z625,Z625⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5586 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2495,Z6338,Z2495,Z2495⟩,⟨Z3445,(R Z7029 u40 40),Z3445,Z3445⟩⟩,⟨⟨Z774,(R Z4998 u117 117),Z774,Z774⟩,⟨Z1787,Z5741,Z1787,Z1787⟩,⟨(R u56 Z2677 56),(R Z6556 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3675,Z7223,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4070,(R Z7588 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z5352 u90 90),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R Z5956 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R Z6764 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4364 u91 91),(R Z7808 u40 40),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5463 u63 63) u91 91) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2310,(R Z6151 u40 40),Z2310,Z2310⟩,⟨(R u126 Z3210 126),Z6898,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z657,(R (R Z4645 u63 63) u127 127),Z657,Z657⟩,⟨(R u88 Z1643 88),(R (R Z5646 u63 63) u127 127),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u121 Z2535 121),Z6390,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z7077 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z799,(R (R Z5050 u63 63) u127 127),Z799,Z799⟩,⟨(R Z1844 u40 40),(R Z5768 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2722,(R Z6611 u40 40),Z2722,Z2722⟩,⟨Z3738,(R Z7278 u40 40),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z7372 u40 40),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5258 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z6674 u40 40),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z294,(R Z4215 u106 106),(R Z7618 u40 40),Z294⟩,⟨Z1109,(R (R Z5377 u90 90) u106 106),Z1109,Z1109⟩,⟨(R u57 Z2095 57),(R (R Z6012 u40 40) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4467 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1476,(R (R Z5490 u91 91) u117 117),Z1476,Z1476⟩,⟨Z2412,Z6228,Z2412,Z2412⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩,⟨⟨Z702,(R (R Z4708 u63 63) u127 127),Z702,Z702⟩,⟨Z1712,(R Z5689 u117 117),Z1712,Z1712⟩,⟨Z2602,Z6444,Z2602,Z2602⟩,⟨Z3595,Z7150,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z7466,(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5288 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1955,(R (R Z5831 u63 63) u127 127),Z1955,Z1955⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6715 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4275 u90 90) u106 106),(R (R Z7748 u28 28) u99 99),(R u71 Z321 71)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5403 u90 90),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2206,Z6052,Z2206,Z2206⟩,⟨Z3117,(R (R (R Z6864 u40 40) u68 68) u99 99),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z595 76),Z4527,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1554,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1554,Z1554⟩,⟨(R (R Z2477 u46 46) u64 64),Z6296,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3412,(R (R Z6996 u28 28) u40 40),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z739 71),(R Z4955 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1754,(R Z5719 u107 107),Z1754,Z1754⟩,⟨Z2648,(R Z6538 u28 28),Z2648,Z2648⟩,⟨Z3644,Z7193,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7544,Z88⟩,⟨(R u20 Z980 20),(R (R Z5315 u90 90) u91 91),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,(R Z5858 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6746 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4325 u91 91),(R Z7768 u28 28),(R u71 Z362 71)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R Z2264 u12 12),Z6108,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3198 126),Z6885,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z631,(R (R (R Z4587 u63 63) u106 106) u127 127),Z631,Z631⟩,⟨Z1606,(R (R Z5607 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2501,Z6352,Z2501,Z2501⟩,⟨Z3456,(R Z7046 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R Z781 u12 12),(R Z5015 u106 106),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1818,(R Z5748 u117 117),Z1818,Z1818⟩,⟨(R u56 Z2683 56),Z6572,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3710,(R (R Z7252 u28 28) u40 40),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4082 u106 106),(R (R Z7592 u28 28) u40 40),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5357 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,(R Z5964 u68 68),Z2061,Z2061⟩,⟨(R u121 Z2962 121),(R Z6775 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4375,(R (R Z7823 u40 40) u99 99),(R u65 Z427 65)⟩,⟨Z1353,(R (R Z5468 u91 91) u106 106),Z1353,Z1353⟩,⟨Z2328,Z6164,Z2328,Z2328⟩,⟨(R (R Z3315 u120 120) u127 127),Z6902,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z679,Z4654,Z679,Z679⟩,⟨(R u88 Z1650 88),Z5658,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,Z7092,Z3528,Z3528⟩⟩,⟨⟨Z808,(R (R Z5204 u90 90) u117 117),Z808,Z808⟩,⟨Z1861,(R Z5774 u106 106),Z1861,Z1861⟩,⟨Z2735,Z6622,Z2735,Z2735⟩,⟨Z3754,Z7294,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R Z7406 u40 40),(R u65 Z22 65)⟩,⟨(R u20 Z866 20),Z5263,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1921 u117 117),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2825,(R Z6681 u40 40),Z2825,Z2825⟩⟩,⟨⟨Z298,(R Z4239 u117 117),(R Z7626 u40 40),Z298⟩,⟨(R u88 Z1116 88),(R (R Z5382 u90 90) u107 107),(R u88 Z1116 88),(R u88 Z1116 88)⟩,⟨Z2151,(R Z6020 u68 68),Z2151,Z2151⟩,⟨(R Z3092 u64 64),(R (R Z6845 u28 28) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4478 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1495,(R (R Z5495 u91 91) u117 117),Z1495,Z1495⟩,⟨(R Z2427 u63 63),Z6244,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3372,Z6957,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,(R (R Z5697 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2610,Z6460,Z2610,Z2610⟩,⟨Z3610,(R Z7155 u99 99),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R Z7481 u40 40),(R u1 Z38 1)⟩,⟨(R u20 Z922 20),Z5293,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1961,Z5838,Z1961,Z1961⟩,⟨(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R (R Z6726 u40 40) u68 68),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2903 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4291 u90 90),(R (R Z7752 u28 28) u99 99),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z6068,Z2213,Z2213⟩,⟨Z3121,(R (R Z6868 u68 68) u99 99),Z3121,Z3121⟩⟩,⟨⟨Z599,(R Z4539 u117 117),Z599,Z599⟩,⟨Z1574,(R (R Z5565 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2482,Z6316,Z2482,Z2482⟩,⟨Z3422,(R Z7009 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R Z4961 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z5727,Z1761,Z1761⟩,⟨(R Z2663 u99 99),(R (R Z6544 u28 28) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3656,Z7199,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R Z7557 u40 40),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5319 u90 90) u91 91),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R Z5868 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2950 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4335 u91 91) u107 107),(R (R Z7777 u40 40) u99 99),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R (R Z5450 u91 91) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,(R Z6130 u28 28),Z2285,Z2285⟩,⟨(R u126 Z3202 126),Z6889,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z646,(R Z4602 u107 107),Z646,Z646⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2505,(R Z6364 u28 28),Z2505,Z2505⟩,⟨Z3471,Z7059,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5035 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1826,(R (R Z5755 u106 106) u107 107),Z1826,Z1826⟩,⟨Z2694,(R Z6584 u40 40),Z2694,Z2694⟩,⟨Z3716,Z7261,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z267,Z4099,(R Z7596 u28 28),Z267⟩,⟨Z1076,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨Z2074,(R Z5980 u68 68),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6788 u40 40) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,Z4396,(R Z7828 u99 99),Z436⟩,⟨Z1360,(R (R Z5473 u91 91) u107 107),Z1360,Z1360⟩,⟨Z2342,Z6180,Z2342,Z2342⟩,⟨Z3320,Z6919,Z3320,Z3320⟩⟩,⟨⟨Z684,(R (R Z4672 u63 63) u127 127),Z684,Z684⟩,⟨Z1659,(R (R Z5663 u106 106) u107 107),Z1659,Z1659⟩,⟨Z2570,Z6416,Z2570,Z2570⟩,⟨Z3563,Z7103,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z819 1),(R Z5211 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R (R Z5782 u63 63) u106 106) u127 127),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨Z2744,(R (R Z6636 u40 40) u99 99),Z2744,Z2744⟩,⟨Z3759,Z7312,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,Z7421,(R u65 Z26 65)⟩,⟨(R u20 Z877 20),(R Z5269 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1931,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1931,Z1931⟩,⟨Z2837,Z6692,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4254 u90 90) u91 91),(R (R Z7647 u28 28) u40 40),(R u7 Z309 7)⟩,⟨Z1127,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1127,Z1127⟩,⟨(R Z2161 u46 46),Z6030,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3102,(R (R Z6849 u68 68) u99 99),Z3102,Z3102⟩⟩,⟨⟨(R u76 Z579 76),Z4494,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u126 Z1530 126),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2449 u107 107),Z6260,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3378,Z6965,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4732 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R Z5707 u63 63) u127 127),Z1732,Z1732⟩,⟨Z2619,(R Z6476 u40 40),Z2619,Z2619⟩,⟨Z3615,(R Z7165 u40 40),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨Z956,(R Z5299 u117 117),Z956,Z956⟩,⟨Z1966,(R Z5843 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2938 57),(R Z6735 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4308 u90 90),(R (R Z7759 u28 28) u40 40),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5425 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z6076 u99 99),Z2245,Z2245⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6874 u40 40) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z618,(R (R Z4554 u106 106) u107 107),Z618,Z618⟩,⟨Z1581,(R (R Z5576 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2488,Z6328,Z2488,Z2488⟩,⟨Z3428,(R (R Z7017 u40 40) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z754,Z4986,Z754,Z754⟩,⟨Z1767,(R Z5734 u117 117),Z1767,Z1767⟩,⟨(R u56 Z2667 56),(R (R Z6551 u28 28) u40 40),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3666,(R Z7217 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4058 u90 90),(R Z7568 u28 28),(R u20 Z160 20)⟩,⟨Z1044,(R (R (R (R Z5326 u63 63) u90 90) u91 91) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z5906,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2954 121),(R (R Z6759 u40 40) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4352 u91 91),Z7791,(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5458 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6140,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R Z6894 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z651,(R (R (R Z4618 u63 63) u107 107) u127 127),Z651,Z651⟩,⟨Z1639,(R (R Z5637 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u57 Z2512 57),(R Z6376 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7070,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5041 u63 63) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1834,(R Z5761 u106 106),Z1834,Z1834⟩,⟨(R (R Z2714 u84 84) u120 120),Z6600,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3729,Z7269,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z271,Z4115,Z7603,Z271⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5368 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R Z2080 u120 120),(R (R Z5992 u28 28) u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6808 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z460,(R (R Z4419 u63 63) u127 127),(R Z7844 u40 40),Z460⟩,⟨(R u76 Z1439 76),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2377 126),Z6200,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3325,Z6926,Z3325,Z3325⟩⟩,⟨⟨Z689,Z4688,Z689,Z689⟩,⟨(R u1 Z1674 1),(R Z5670 u106 106),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2582,(R Z6424 u99 99),Z2582,Z2582⟩,⟨Z3569,(R (R Z7130 u28 28) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1877,(R Z5789 u107 107),Z1877,Z1877⟩,⟨(R u62 Z2780 62),(R Z6644 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3764,(R Z7327 u40 40),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R (R Z7357 u28 28) u40 40),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5253,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,(R Z5797 u107 107),Z1894,Z1894⟩,⟨(R u62 Z2789 62),Z6658,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,Z4199,(R (R Z7613 u40 40) u99 99),Z291⟩,⟨(R u88 Z1105 88),(R (R Z5374 u90 90) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u57 Z2089 57),(R (R Z6004 u68 68) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),(R (R Z6819 u28 28) u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4446,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R (R (R Z5487 u63 63) u91 91) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u126 Z2394 126),(R Z6214 u40 40),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨Z699,Z4704,Z699,Z699⟩,⟨(R u65 Z1703 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z6438,Z2590,Z2590⟩,⟨Z3589,(R Z7147 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7454 u99 99),(R u65 Z31 65)⟩,⟨Z909,(R Z5279 u107 107),Z909,Z909⟩,⟨Z1952,(R Z5824 u117 117),Z1952,Z1952⟩,⟨(R (R Z2874 u117 117) u120 120),Z6710,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4266 u90 90),(R (R Z7743 u28 28) u40 40),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,Z6048,Z2200,Z2200⟩,⟨Z3114,(R (R Z6858 u40 40) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4511 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1546 126),(R (R Z5531 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,(R Z6276 u40 40),Z2454,Z2454⟩,⟨Z3386,Z6979,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1744,Z1744⟩,⟨Z2640,(R Z6534 u28 28),Z2640,Z2640⟩,⟨Z3632,Z7175,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R Z7529 u28 28),(R u65 Z69 65)⟩,⟨(R Z969 u91 91),(R Z5308 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1974,(R Z5853 u117 117),Z1974,Z1974⟩,⟨(R u57 Z2943 57),(R (R Z6743 u40 40) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4318 u91 91),(R Z7764 u28 28),(R u7 Z335 7)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z5436 u91 91),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2254,Z6094,Z2254,Z2254⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6881 u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z626,(R Z4582 u106 106),Z626,Z626⟩,⟨(R Z1603 u127 127),(R Z5588 u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2497,Z6340,Z2497,Z2497⟩,⟨Z3446,Z7037,Z3446,Z3446⟩⟩,⟨⟨Z778,(R (R Z5001 u63 63) u127 127),Z778,Z778⟩,⟨Z1788,(R (R Z5742 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u56 Z2678 56),(R Z6560 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3677,Z7225,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4074,(R Z7589 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z5353 u90 90) u106 106),Z1054,Z1054⟩,⟨(R Z2024 u99 99),(R Z5958 u68 68),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2959 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7809 u40 40),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5464 u91 91) u106 106) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2316 u46 46),(R Z6152 u40 40),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3302 126),Z6899,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R (R Z4646 u63 63) u127 127),Z663,Z663⟩,⟨Z1644,(R Z5648 u117 117),Z1644,Z1644⟩,⟨(R u121 Z2541 121),Z6392,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z7080,Z3519,Z3519⟩⟩,⟨⟨Z800,(R (R (R Z5053 u63 63) u117 117) u127 127),Z800,Z800⟩,⟨Z1855,(R (R Z5770 u106 106) u117 117),Z1855,Z1855⟩,⟨Z2723,Z6614,Z2723,Z2723⟩,⟨Z3739,(R Z7283 u40 40),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7379 u99 99),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z5260,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1908,(R Z5802 u107 107),Z1908,Z1908⟩,⟨(R u126 Z2816 126),(R Z6675 u40 40),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z295,Z4223,(R Z7623 u40 40),Z295⟩,⟨(R u88 Z1113 88),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u88 Z1113 88),(R u88 Z1113 88)⟩,⟨(R u121 Z2126 121),(R Z6014 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),(R (R Z6842 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4470,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1484,(R Z5492 u91 91),Z1484,Z1484⟩,⟨Z2423,Z6232,Z2423,Z2423⟩,⟨Z3353,Z6944,Z3353,Z3353⟩⟩,⟨⟨Z703,(R Z4716 u117 117),Z703,Z703⟩,⟨Z1713,Z5691,Z1713,Z1713⟩,⟨Z2605,Z6445,Z2605,Z2605⟩,⟨Z3596,(R Z7152 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3839,(R (R Z7469 u40 40) u99 99),Z35⟩,⟨(R (R Z914 u84 84) u90 90),Z5290,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1956,(R Z5833 u117 117),Z1956,Z1956⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6716 u68 68),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4278 u90 90) u107 107),(R (R (R Z7749 u28 28) u40 40) u99 99),(R u71 Z322 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R (R Z5404 u90 90) u117 117),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨Z3118,(R (R Z6865 u68 68) u99 99),Z3118,Z3118⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4530,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1555,(R (R Z5555 u107 107) u117 117),Z1555,Z1555⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6300,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3413,(R Z6998 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z740 71),(R Z4958 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R Z5720 u107 107),Z1757,Z1757⟩,⟨(R Z2660 u99 99),(R Z6539 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3645,Z7194,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R (R Z7547 u40 40) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z986 20),(R (R Z5316 u90 90) u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1990 7),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z6747 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4327 u91 91),(R Z7769 u99 99),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R Z5444 u91 91) u106 106),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨(R Z2266 u12 12),Z6112,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u126 Z3199 126),Z6886,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z632,(R Z4590 u107 107),Z632,Z632⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5615 u106 106),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2502,Z6356,Z2502,Z2502⟩,⟨Z3458,(R Z7048 u40 40),Z3458,Z3458⟩⟩,⟨⟨Z782,(R (R (R Z5020 u63 63) u106 106) u127 127),Z782,Z782⟩,⟨Z1820,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1820,Z1820⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6576 u99 99),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3712,(R Z7254 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4086 u107 107),(R Z7593 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5358 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2067,(R Z5968 u68 68),Z2067,Z2067⟩,⟨(R u121 Z2963 121),(R (R Z6783 u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4383 u106 106),(R (R Z7824 u40 40) u99 99),(R u65 Z428 65)⟩,⟨Z1355,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1355,Z1355⟩,⟨Z2334,Z6168,Z2334,Z2334⟩,⟨Z3317,Z6909,Z3317,Z3317⟩⟩,⟨⟨Z680,Z4666,Z680,Z680⟩,⟨Z1651,(R Z5659 u117 117),Z1651,Z1651⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩,⟨Z3530,(R Z7097 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z811,(R Z5206 u90 90),Z811,Z811⟩,⟨(R Z1865 u99 99),(R (R Z5775 u106 106) u117 117),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2738,Z6624,Z2738,Z2738⟩,⟨Z3756,Z7295,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R Z7413 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z868 20),(R Z5264 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1922 u117 117),(R (R Z5807 u107 107) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u56 Z2826 56),(R Z6682 u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4246,Z7627,(R u7 Z304 7)⟩,⟨(R u88 Z1118 88),(R (R Z5383 u90 90) u107 107),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2157 u46 46),(R Z6022 u68 68),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6846 u28 28) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4486,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1496,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1496,Z1496⟩,⟨Z2429,Z6248,Z2429,Z2429⟩,⟨Z3373,(R Z6961 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R Z5698 u117 117),Z1724,Z1724⟩,⟨Z2611,Z6464,Z2611,Z2611⟩,⟨Z3611,(R Z7158 u40 40),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R Z5294 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1962,(R Z5839 u117 117),Z1962,Z1962⟩,⟨(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R Z6727 u68 68),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2904 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4296 u90 90),(R (R Z7753 u28 28) u99 99),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6072,Z2242,Z2242⟩,⟨Z3123,(R (R Z6869 u40 40) u68 68),Z3123,Z3123⟩⟩,⟨⟨Z605,(R Z4540 u117 117),Z605,Z605⟩,⟨(R Z1577 u63 63),(R Z5568 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2485,Z6318,Z2485,Z2485⟩,⟨Z3424,Z7010,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4962 u91 91) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1762 u106 106),(R Z5728 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2664 u99 99),(R Z6548 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3661,Z7200,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3899,(R Z7558 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1025,(R (R Z5320 u90 90) u91 91),Z1025,Z1025⟩,⟨(R u7 Z1996 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2951 121),(R Z6756 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R Z4342 u91 91),(R Z7778 u99 99),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u57 Z1248 57),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2286 76),(R Z6132 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z647,(R (R Z4608 u107 107) u117 117),Z647,Z647⟩,⟨Z1633,(R (R Z5631 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2506,Z6368,Z2506,Z2506⟩,⟨Z3472,(R Z7061 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z787,Z5036,Z787,Z787⟩,⟨Z1827,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1827,Z1827⟩,⟨Z2695,Z6588,Z2695,Z2695⟩,⟨Z3719,Z7262,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z268,(R Z4107 u117 117),(R Z7598 u99 99),Z268⟩,⟨Z1082,(R (R Z5363 u90 90) u106 106),Z1082,Z1082⟩,⟨(R Z2077 u120 120),(R Z5984 u68 68),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6791 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,Z4399,(R Z7833 u40 40),Z440⟩,⟨Z1361,(R (R Z5474 u91 91) u107 107),Z1361,Z1361⟩,⟨Z2344,Z6184,Z2344,Z2344⟩,⟨Z3321,Z6920,Z3321,Z3321⟩⟩,⟨⟨Z685,(R Z4679 u117 117),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z5665 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6418,Z2576,Z2576⟩,⟨Z3564,Z7104,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z821 1),(R Z5216 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1871,(R (R Z5784 u106 106) u117 117),Z1871,Z1871⟩,⟨Z2772,(R Z6638 u99 99),Z2772,Z2772⟩,⟨Z3760,(R Z7313 u99 99),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7427 u99 99),(R u65 Z27 65)⟩,⟨(R u20 Z879 20),(R Z5272 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨Z2838,Z6694,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4256 u90 90) u91 91),(R Z7650 u28 28),(R u7 Z312 7)⟩,⟨Z1129,(R (R Z5393 u90 90) u117 117),Z1129,Z1129⟩,⟨(R Z2162 u46 46),Z6032,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3103,(R (R Z6851 u40 40) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z582 76),Z4496,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1535 126),Z5516,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6264,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3380,(R Z6966 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),(R Z4922 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5710 u106 106),Z1734,Z1734⟩,⟨Z2620,Z6480,Z2620,Z2620⟩,⟨Z3616,(R Z7166 u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R (R Z7524 u28 28) u99 99),(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5301,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1968,(R (R Z5846 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u57 Z2939 57),(R (R Z6738 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4309 u63 63) u90 90) u127 127),(R (R Z7760 u28 28) u40 40),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5427 u91 91) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z6080,Z2247,Z2247⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6875 u40 40) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z620,(R (R Z4555 u106 106) u107 107),Z620,Z620⟩,⟨Z1582,(R Z5577 u117 117),Z1582,Z1582⟩,⟨Z2489,(R Z6330 u40 40),Z2489,Z2489⟩,⟨Z3430,(R Z7018 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z758,(R (R Z4990 u63 63) u127 127),Z758,Z758⟩,⟨Z1770,(R (R Z5737 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u56 Z2672 56),(R (R Z6552 u28 28) u40 40),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3671,Z7218,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4059 u90 90),(R Z7573 u40 40),(R Z163 u12 12)⟩,⟨Z1046,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5930,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z6760 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4356 u91 91) u117 117),(R (R Z7798 u40 40) u99 99),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5459 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R Z6142 u99 99),Z2295,Z2295⟩,⟨(R u126 Z3207 126),Z6895,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R (R (R Z4619 u63 63) u107 107) u127 127),Z652,Z652⟩,⟨(R u88 Z1640 88),Z5638,(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u57 Z2518 57),Z6380,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7073,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z796 76),(R Z5043 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1838,(R (R Z5764 u106 106) u117 117),Z1838,Z1838⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6602 u99 99),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3733,Z7270,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z272,(R (R Z4118 u63 63) u127 127),Z7604,Z272⟩,⟨(R Z1101 u30 30),(R (R Z5369 u90 90) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2081 u120 120),(R Z5996 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6811 u68 68) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4420 u63 63) u127 127),(R Z7846 u40 40),(R Z461 u12 12)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5479 u91 91) u107 107),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2382 126),Z6202,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨Z692,(R (R Z4689 u63 63) u127 127),Z692,Z692⟩,⟨(R u1 Z1675 1),(R Z5673 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2584,Z6428,Z2584,Z2584⟩,⟨Z3570,(R (R Z7132 u28 28) u40 40),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),(R Z5231 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,(R (R Z5792 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z6646 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,Z7330,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33351 ok33351)
