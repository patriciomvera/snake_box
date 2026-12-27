import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35195 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 122058139484192) (lf 90117)) (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1008908577824047162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958515) (lf 138003608223814) (lf 958515) (lf 958515))) (node (node (lf 221195) (lf 94567060045864) (lf 972878686393663536) (lf 221195)) (node (lf 1433767) (lf 9150539909450900865052) (lf 1433767) (lf 1433767)) (node (lf 14698586323) (lf 1117021358502264932) (lf 14698586323) (lf 14698586323)) (node (lf 2105595) (lf 7231916385199915925512) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 1053944574500093963) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 900814488306352172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 134705744871444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 747674508655378444) (lf 3391773) (lf 3391773))) (node (node (lf 103364630315148) (lf 13422362664) (lf 103364630315148) (lf 103364630315148)) (node (lf 9445602264933595545776) (lf 981901273039798324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108013067185963174) (lf 1130514568150859812) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293511) (lf 1044953870738587668) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3359103) (lf 1044926384021225508) (lf 1335431)) (node (lf 1333091880732491784) (lf 15033204832) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 8486484164185122619456) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 918820095555379332) (lf 136348502523944) (lf 1071961177267748926) (lf 918820095555379332)) (node (lf 4362477585) (lf 1035922479140667432) (lf 4362477585) (lf 4362477585)) (node (lf 119311307530389) (lf 1103472077786349576) (lf 119311307530389) (lf 119311307530389)) (node (lf 210014103650366) (lf 882780298453483528) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 1053952273028038728) (lf 1237015) (lf 1237015)) (node (lf 12819341499) (lf 8633977040986658373676) (lf 12819341499) (lf 12819341499)) (node (lf 15101321375) (lf 1130514567211335702) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 882782497476739084) (lf 3309863) (lf 3309863))) (node (node (lf 14966579351) (lf 119858310889516) (lf 14966579351) (lf 14966579351)) (node (lf 1017928978064244931) (lf 7379535399074901999670) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630362445917470794) (lf 1103500667102363686) (lf 1630362445917470794) (lf 1630362445917470794)) (node (lf 3539285) (lf 7969786155846221561878) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 1105972) (lf 972867685371658276) (lf 9463472261)) (node (lf 59926403915789) (lf 1116978477548240924) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 9150639012831959007304) (lf 130305886822541) (lf 130305886822541)) (node (lf 991351) (lf 8191020976244990836744) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 102258474123275) (lf 7969876249829001691198) (lf 1695889)) (node (lf 3959840803) (lf 954865381221548072) (lf 3959840803) (lf 3959840803)) (node (lf 135254427451542) (lf 1130525561388253192) (lf 135254427451542) (lf 135254427451542)) (node (lf 3383707) (lf 7010429357724455305228) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 1053962166686400523) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244527) (lf 1053936877919043628) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181475939) (lf 972862189759823898) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 693635711173345300) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 15704342580) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611965122) (lf 8043735279319965663286) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7315693645) (lf 1103512762401538096) (lf 7315693645) (lf 7315693645)) (node (lf 3440993) (lf 738675003700281370) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 819207) (lf 1071957877524906022) (lf 1237127)) (node (lf 103915728511117) (lf 7822257242551085383708) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101190349) (lf 1053958868151599188) (lf 15101190349) (lf 15101190349)) (node (lf 206716307144792) (lf 101164196823048) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11879456909) (lf 918834388602028086) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 116554944118824) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1130507969470382092) (lf 16711885001) (lf 16711885001)) (node (lf 3293455) (lf 7231817308207136849932) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 102265050841116) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 102261292744756) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604257418382180388) (lf 111058526748704) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211583) (lf 1044925283435839508) (lf 3211583) (lf 3211583))) (node (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 7527136375461634375738) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994831) (lf 1130522266477199422) (lf 131407411994831) (lf 131407411994831)) (node (lf 3441003) (lf 972862187813519386) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 107756837699616) (lf 155659)) (node (lf 127005875364007) (lf 136353133035596) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 1053944574500438074) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 1130522267282505802) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 100059182333963) (lf 882802288686039088) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 8634085118581622439964) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 138000521404464) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 8781442887394336833544) (lf 2105581) (lf 2105581))) (node (node (lf 29139004465171) (lf 954868679756480523) (lf 29139004465171) (lf 29139004465171)) (node (lf 136902151184567) (lf 94564711301164) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126021967331803290) (lf 134700240994326) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522845) (lf 7231916387398939181068) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 15033172008) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620096901296) (lf 1117009263874179124) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 136355080093896) (lf 1130534359360454692) (lf 136355080093896) (lf 136355080093896)) (node (lf 3195211) (lf 101165136347158) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 3473791) (lf 792723699068698660) (lf 1597603)) (node (lf 15772000419) (lf 15435874404) (lf 15772000419) (lf 15772000419)) (node (lf 12249124496039062568972) (lf 8634085138372831739968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859795) (lf 7231754255613330292744) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 837764092583575563) (lf 999906881764573252) (lf 139275)) (node (lf 864788446912544912) (lf 102258474123304) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070630109332) (lf 1103478674856214536) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303889002688) (lf 8781532959386884407304) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1252030385236402182) (lf 981896874993221643) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12819325083) (lf 9150503889449974857772) (lf 12819325083) (lf 12819325083)) (node (lf 1843297) (lf 1103512760656707606) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 127552744636428) (lf 3522857) (lf 3522857))) (node (node (lf 53328528777233) (lf 128654404042796) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412161093) (lf 837769592960401462) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943843) (lf 138004279902246) (lf 16040943843) (lf 16040943843)) (node (lf 3342681) (lf 972878684648833046) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000375941) (lf 12885426183) (lf 828759099599880230) (lf 10000375941)) (node (lf 1351139264859242508) (lf 837755296490618908) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 6375989323) (lf 1008918473428697164) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 6493929528659879837704) (lf 974903) (lf 974903))) (node (node (lf 1433759) (lf 112155286732811) (lf 1071984267414585406) (lf 1433759)) (node (lf 12550824099) (lf 1053944574500093992) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1130534357481406472) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 7969660049559096819724) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 1053965467167572064) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341815) (lf 864791188308672564) (lf 4228341815) (lf 4228341815)) (node (lf 6913024035) (lf 1130534358689366042) (lf 6913024035) (lf 6913024035)) (node (lf 3506485) (lf 792714901499150356) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 116560447045686) (lf 15235080355) (lf 15235080355)) (node (lf 954875284410613892) (lf 9150539923744552026166) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726061) (lf 138001461477438) (lf 15906726061) (lf 15906726061)) (node (lf 3375461) (lf 84667093221402) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9740061023700435124228) (lf 15704580202) (lf 7969876236634862157862) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 9150422815860589019164) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173905) (lf 1053962166686482522) (lf 15101173905) (lf 15101173905)) (node (lf 141303956185305) (lf 828752500516749320) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1450129) (lf 100064618643510) (lf 1450129) (lf 1450129)) (node (lf 101717107957927) (lf 1053962166686400552) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 1130525561656688652) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 8191048000041778364428) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 116558702215196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 954868679756480564) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 134706147213344) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375425) (lf 792714902975676436) (lf 3375425) (lf 3375425))) (node (node (lf 94569074278532) (lf 109964048269376) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 864793389747929146) (lf 13490495625) (lf 13490495625)) (node (lf 1076488969238724782) (lf 1130534361105285182) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3285391) (lf 101166210138144) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 15569829920) (lf 548883)) (node (lf 1035927981531652230) (lf 126458065109076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 9150503900445091135552) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 134705745428568) (lf 2023669) (lf 2023669))) (node (node (lf 95118293082253) (lf 109960223064104) (lf 999895880608301104) (lf 95118293082253)) (node (lf 35737416622121) (lf 8634112140179386712092) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1130480481410842632) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 909828288926007304) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 105562176782400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16644513974) (lf 819749696892747820) (lf 16644513974) (lf 16644513974)) (node (lf 6510338139) (lf 1130500273559961622) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 1044931879968833548) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 16643981352) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 123152013983796) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093896) (lf 134702523793446) (lf 136355080093896) (lf 136355080093896)) (node (lf 3440973) (lf 6125057705276382412822) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 10469212167) (lf 882806693040783396) (lf 1409359877)) (node (lf 15772115107) (lf 136354877866086) (lf 15772115107) (lf 15772115107)) (node (lf 13758980293) (lf 1116998268758032448) (lf 13758980293) (lf 13758980293)) (node (lf 2007157) (lf 666607513789169672) (lf 2007157) (lf 2007157))) (node (node (lf 253963) (lf 981879282806915083) (lf 118759604551750) (lf 253963)) (node (lf 105564995960976) (lf 123151745187880) (lf 105564995960976) (lf 105564995960976)) (node (lf 14564352151) (lf 1103486371437723656) (lf 14564352151) (lf 14564352151)) (node (lf 3227907) (lf 1071984263790706696) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 1053954470104891403) (lf 12282224791) (lf 12282224791)) (node (lf 12685107373) (lf 9150539918246993887276) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818464) (lf 1130494776270176282) (lf 193520556818464) (lf 193520556818464)) (node (lf 3457325) (lf 8191327223218675843084) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919820304) (lf 12885426228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042021381) (lf 7379562420672666271798) (lf 55531042021381) (lf 55531042021381)) (node (lf 1941613) (lf 1103489672657010736) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 882787995034877974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 13691314252) (lf 8781442903887011250214) (lf 13221666949)) (node (lf 15906250925) (lf 85768618278940) (lf 15906250925) (lf 15906250925)) (node (lf 7449862223) (lf 1117004865827799116) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 7969669054559328321544) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 6711312395) (lf 127557845057606) (lf 1187857)) (node (lf 1387172460461703188) (lf 105559827677224) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1549291054346960968) (lf 1130485979237498892) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3195149) (lf 828744804203675660) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 128649974808587) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 1008906378532012084) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772442819) (lf 134701985955872) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 972858889278324756) (lf 3424567) (lf 3424567))) (node (node (lf 29140078338083) (lf 128655075131446) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 9150566945342316298294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 134704671424600) (lf 7449960551) (lf 7449960551)) (node (lf 3506533) (lf 828753601236353050) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205152083120300038) (lf 774704900767711243) (lf 127554489466918) (lf 9740205152083120300038)) (node (lf 7449485359) (lf 8486367050803601473564) (lf 7449485359) (lf 7449485359)) (node (lf 113263389507728) (lf 9150639022727563657306) (lf 113263389507728) (lf 113263389507728)) (node (lf 9445854497302812360920) (lf 1044925282630533128) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1812127763) (lf 1116992771199516683) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 126450683117608) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 137998641659924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 101164465258508) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 1035933474257109044) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608643239) (lf 1130500274499485732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 127555698065428) (lf 3522881) (lf 3522881))) (node (node (lf 94569074278532) (lf 126456722931776) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012041) (lf 900822186766958650) (lf 15638012041) (lf 15638012041)) (node (lf 7449976881) (lf 1130522266879852612) (lf 7449976881) (lf 7449976881)) (node (lf 3457393) (lf 101166881308704) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 6494001601647080685604) (lf 1204357)) (node (lf 26940786663433) (lf 14630551642) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995074) (lf 8486457142587358347328) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007219) (lf 1130534363252768862) (lf 2007219) (lf 2007219))) (node (node (lf 112710479093893) (lf 123154362794024) (lf 1071984266475061296) (lf 112710479093893)) (node (lf 35737416605713) (lf 954857684640038952) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308436063486623764) (lf 1130485978969063432) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7449862207) (lf 1071957875511640072) (lf 7449862207) (lf 7449862207))) (node (node (lf 116558702747794) (lf 1116998269764829248) (lf 116558702747794) (lf 116558702747794)) (node (lf 172627486793778) (lf 7822284272944942678060) (lf 172627486793778) (lf 172627486793778)) (node (lf 15101321435) (lf 1103489670912180246) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 972878683977744396) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 136347495727156) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801099) (lf 1130511269750145062) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391829) (lf 7231871356900223533078) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 1105960) (lf 1071957877390688292) (lf 2483134469)) (node (lf 128655344107682) (lf 864776894657396764) (lf 128655344107682) (lf 128655344107682)) (node (lf 130305886871693) (lf 8634058121173113978952) (lf 130305886871693) (lf 130305886871693)) (node (lf 958517) (lf 828743704423596040) (lf 958517) (lf 958517))) (node (node (lf 81605370723245044590002182) (lf 1053936877918584839) (lf 127557845844056) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 136347495333928) (lf 3959857203) (lf 3959857203)) (node (lf 16577716375) (lf 137997836664840) (lf 16577716375) (lf 16577716375)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251))) (node (node (lf 50029725442067) (lf 1117009264881107028) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992669) (lf 9150566939844758159404) (lf 12684992669) (lf 12684992669)) (node (lf 17248821465) (lf 1130511268944838682) (lf 17248821465) (lf 17248821465)) (node (lf 3211569) (lf 6051225691885624573972) (lf 3211569) (lf 3211569))) (node (node (lf 3422871587) (lf 14630469684) (lf 3422871587) (lf 3422871587)) (node (lf 117111747322053) (lf 8633941017687197483062) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315742765) (lf 1130514568956166192) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 972859988790263830) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 14630838362) (lf 909828290939273254) (lf 188423)) (node (lf 12684992653) (lf 8486322014807327686684) (lf 12684992653) (lf 12684992653)) (node (lf 14966972619) (lf 9150566961834990714964) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7231817306008113594376) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 136347495333899) (lf 1071984269159415896) (lf 2214731785)) (node (lf 1499191) (lf 981894675969933352) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1130493675819008012) (lf 14564368585) (lf 14564368585)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 981886983952629915) (lf 10469310492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911309471) (lf 864793387331960884) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382426180) (lf 134702925594656) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440955) (lf 6493992585651732906004) (lf 3440955) (lf 3440955))) (node (node (lf 55528357437477) (lf 112162668904506) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1116992771199893558) (lf 1646665) (lf 1646665)) (node (lf 909415) (lf 1130511271360757822) (lf 909415) (lf 909415)) (node (lf 3424615) (lf 7969786158045244817434) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960357789828) (lf 918820090991050763) (lf 1071984265803972646) (lf 109960357789828)) (node (lf 1450159) (lf 918820092602056732) (lf 1450159) (lf 1450159)) (node (lf 1728595) (lf 8634112177562782056544) (lf 1728595) (lf 1728595)) (node (lf 2056427) (lf 7969741112153366380552) (lf 2056427) (lf 2056427))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1117019159478976552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 1130507970007253012) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 972854491231813644) (lf 3195163) (lf 3195163))) (node (node (lf 86321998758028) (lf 426024) (lf 86321998758028) (lf 86321998758028)) (node (lf 141300197744817) (lf 981896874993221684) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 1103489671851704356) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 8191237155624174780436) (lf 3162439) (lf 3162439))) (node (node (lf 30239724216359) (lf 116561655005256) (lf 30239724216359) (lf 30239724216359)) (node (lf 50032947060803) (lf 8265096210403906191418) (lf 50032947060803) (lf 50032947060803)) (node (lf 24696946736) (lf 1130534361507938372) (lf 24696946736) (lf 24696946736)) (node (lf 3359091) (lf 104465953177632) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 15570763808) (lf 155653)) (node (lf 88859811120685952419553286) (lf 116561923440716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 120410416455883) (lf 8486511182484352008250) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 16443572294) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 94560953106443) (lf 127555698294832) (lf 614411)) (node (lf 1564847) (lf 8486484144393913319452) (lf 1564847) (lf 1564847)) (node (lf 14295916739) (lf 9150639029324633423974) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 792708305905909768) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 1116994970222805003) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 954857684640104492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 138004279754772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 7453232280287582666764) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 13690830888) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 1008922871206674484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365787996326) (lf 1103500666968145956) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342663) (lf 828747003898052630) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3383707) (lf 828759099465662500) (lf 1597575)) (node (lf 12550791341) (lf 126458870415456) (lf 12550791341) (lf 12550791341)) (node (lf 59928551710733) (lf 9150566950839874437184) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 918828891648401540) (lf 136347495235595) (lf 107764488126532) (lf 918828891648401540)) (node (lf 91880723694654925561987088) (lf 1053936877918584872) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 117112149942421) (lf 1130493675550572552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018081) (lf 7453367386077380771848) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256632915856606773254) (lf 1053952271081603083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559963) (lf 9150485875051465343020) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070927) (lf 1130525562327777302) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 7969876222341210996748) (lf 3326247) (lf 3326247))) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7527109351664846848054) (lf 1613893) (lf 1613893)) (node (lf 131407546245323) (lf 1130522264866586662) (lf 131407546245323) (lf 131407546245323)) (node (lf 3178841) (lf 855785094336987158) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 12214919222) (lf 8191327236412815376420) (lf 10000343173)) (node (lf 1351139265060642852) (lf 774704901304713244) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 1062962225558880396) (lf 954875277900152908) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147495) (lf 1044916486537379848) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302663) (lf 105557411659787) (lf 8191237178713918963774) (lf 1302663)) (node (lf 12550856883) (lf 1008908577555300392) (lf 12550856883) (lf 12550856883)) (node (lf 135254830153878) (lf 134705744773128) (lf 135254830153878) (lf 135254830153878)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 1116987273641754668) (lf 4362592315) (lf 4362592315)) (node (lf 6778806339) (lf 1130525562596212762) (lf 6778806339) (lf 6778806339)) (node (lf 3391797) (lf 7969687075554907602964) (lf 3391797) (lf 3391797))) (node (node (lf 15235063971) (lf 16643981364) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 8265096208204882935862) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693613) (lf 1130534360165761072) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 747682203089240090) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 1106020) (lf 7969849215037097885734) (lf 1368199)) (node (lf 130304007577741) (lf 8264979100320919928860) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101190345) (lf 1117009263874310228) (lf 15101190345) (lf 15101190345)) (node (lf 141303956299961) (lf 882780298318970888) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1187981) (lf 981884780365135883) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578646) (lf 1053958868151468072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493385) (lf 134699570216972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 693631313126834188) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 105563585773596) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 1116994970222805044) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 138002265882656) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 6494001592850987663380) (lf 3244351) (lf 3244351))) (node (node (lf 55528894275589) (lf 126456320278586) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477229061188648968) (lf 7822284280641524072506) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 131407411994799) (lf 1130525565012131902) (lf 131407411994799) (lf 131407411994799)) (node (lf 3457387) (lf 7969903251635556663322) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 972885277557686304) (lf 286731)) (node (lf 819750800901554310) (lf 119860995244116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 1116994970223149114) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 1130525565817438282) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 102258474024971) (lf 7969876242132420296752) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 9150593952646429409308) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 16845283398) (lf 1728659) (lf 1728659)) (node (lf 2105533) (lf 855785093397463048) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122323) (lf 981890277923356683) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417590) (lf 1053936877918650412) (lf 12886417590) (lf 12886417590)) (node (lf 1126020317460381850) (lf 137998775877654) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178785) (lf 792710504929165324) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 819240) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 119853479051316) (lf 1597507) (lf 1597507)) (node (lf 16644907238) (lf 1103478676869480486) (lf 16644907238) (lf 16644907238)) (node (lf 3342667) (lf 882787994900365334) (lf 3342667) (lf 3342667)))) (node (node (node (lf 873787397950718084) (lf 3506559) (lf 7969786163542802956324) (lf 873787397950718084)) (node (lf 15772115117) (lf 15704342628) (lf 15772115117) (lf 15772115117)) (node (lf 1495254455082893324) (lf 9150593972437638709312) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1859763) (lf 630578719320277000) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 864785690750451723) (lf 127556503666756) (lf 253969)) (node (lf 105564995961004) (lf 105557411659816) (lf 105564995961004) (lf 105564995961004)) (node (lf 9002984002601856041108) (lf 1130500272620437512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 972852292208869384) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 1008918473160097803) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824091) (lf 8043735273822407524396) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 1130534358420930582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 7969903243938975268876) (lf 3375405) (lf 3375405))) (node (node (lf 53330676293661) (lf 136350985551916) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505183301) (lf 8486340043499488362550) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943819) (lf 1130534359494672422) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 999900282413105174) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 792724798580326438) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 900805692213329948) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449731147) (lf 9150593979034708475980) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 828744803935240200) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 116553870114827) (lf 127556502732868) (lf 1695903)) (node (lf 12550824083) (lf 954868679756480552) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 666609718516678668) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 8191020978444014092300) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 1053965465221333003) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341807) (lf 918834384642424884) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 134701180551200) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 101165002129428) (lf 3522869) (lf 3522869))) (node (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 954875284611965060) (lf 981884781036519478) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906480301) (lf 134703329247300) (lf 15906480301) (lf 15906480301)) (node (lf 3391845) (lf 972862187813208090) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9740205138888510980100) (lf 15704342539) (lf 8191237165519779430438) (lf 9740205138888510980100)) (node (lf 1433647) (lf 8043645193033766928412) (lf 1433647) (lf 1433647)) (node (lf 15101141137) (lf 1117012562409193562) (lf 15101141137) (lf 15101141137)) (node (lf 141303956185273) (lf 7231862342004387381256) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 100062269456395) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1117012562409111592) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 134705744805900) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162391) (lf 8781343810401557757964) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 119857237147676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 981890277923356724) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 138004682096672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 855785094202769428) (lf 3408193) (lf 3408193))) (node (node (lf 11544076450) (lf 116561118134336) (lf 11544076450) (lf 11544076450)) (node (lf 128106595131529) (lf 8486367067296275890234) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407344681134) (lf 134703328313412) (lf 131407344681134) (lf 131407344681134)) (node (lf 3375473) (lf 91264163037216) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 999917870841004064) (lf 548899)) (node (lf 8486322024707295297670) (lf 128657088397396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300482) (lf 8043735284817523802176) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2056437) (lf 1103512765085892696) (lf 2056437) (lf 2056437))) (node (node (lf 112710479126669) (lf 112155286634507) (lf 127555160555568) (lf 112710479126669)) (node (lf 4362477615) (lf 9150620974244193681436) (lf 4362477615) (lf 4362477615)) (node (lf 48933972369429) (lf 1103463281693196296) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058959936815292) (lf 972878683709308936) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 117108525670547) (lf 105559827677195) (lf 117108525670547) (lf 117108525670547)) (node (lf 16644571321) (lf 8633895976193365557292) (lf 16644571321) (lf 16644571321)) (node (lf 6376087631) (lf 134702523662358) (lf 6376087631) (lf 6376087631)) (node (lf 3293473) (lf 855785093665898508) (lf 3293473) (lf 3293473))) (node (node (lf 4228112407) (lf 11543150636) (lf 4228112407) (lf 4228112407)) (node (lf 5570617411) (lf 1053965465221333044) (lf 5570617411) (lf 5570617411)) (node (lf 16644907208) (lf 138001058676774) (lf 16644907208) (lf 16644907208)) (node (lf 3457357) (lf 7231862349700968775702) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 101166076182564) (lf 2483101701)) (node (lf 102266259734690) (lf 136355146301546) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906480331) (lf 9150639008433912496192) (lf 15906480331) (lf 15906480331)) (node (lf 991349) (lf 6051198663690790535176) (lf 991349) (lf 991349))) (node (node (lf 385055) (lf 1008900883591462956) (lf 122058139484230) (lf 385055)) (node (lf 105564995944592) (lf 6711312424) (lf 105564995944592) (lf 105564995944592)) (node (lf 14967054487) (lf 1130507969201946632) (lf 14967054487) (lf 14967054487)) (node (lf 3252619) (lf 5534689831825006821388) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 1117004866834595916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107357) (lf 8265123224305089069100) (lf 12685107357) (lf 12685107357)) (node (lf 193520556769312) (lf 1130500273828397082) (lf 193520556769312) (lf 193520556769312)) (node (lf 3506477) (lf 6051207677487115059220) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207516225552) (lf 13422362676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 7822284278442500816950) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893035) (lf 1130511270421233712) (lf 893035) (lf 893035)) (node (lf 3490139) (lf 7969876227838769135638) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 13690830859) (lf 855785095410728998) (lf 13221798021)) (node (lf 12684992677) (lf 1116978477548339228) (lf 12684992677) (lf 12684992677)) (node (lf 1695947) (lf 9150639015030982262860) (lf 1695947) (lf 1695947)) (node (lf 2023655) (lf 1044917586049024008) (lf 2023655) (lf 2023655))) (node (node (lf 1140957193) (lf 128649974415367) (lf 8191327257303536304202) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 1035933474257109032) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248486494280) (lf 1103466580496564236) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 136348502524004) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 100062269456436) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442787) (lf 138000520839200) (lf 15772442787) (lf 15772442787)) (node (lf 3522871) (lf 127553281196052) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275619) (lf 136351656640566) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736542807803314182) (lf 1008906378800791606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 909419) (lf 16443572408) (lf 909419) (lf 909419)) (node (lf 3539301) (lf 7969741122048971030554) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79174032212100) (lf 837755296490422283) (lf 1044946175365038118) (lf 79174032212100)) (node (lf 4228243495) (lf 8633941003393546321948) (lf 4228243495) (lf 4228243495)) (node (lf 123159128408208) (lf 1035951066443448416) (lf 123159128408208) (lf 123159128408208)) (node (lf 9445854497302812360888) (lf 828753600028393480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 864793387331960839) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 128649974808616) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 1103472078591655956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 855760899175350284) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 128653330300956) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421873) (lf 1053947873035026484) (lf 106115691421873) (lf 106115691421873)) (node (lf 135805726957799) (lf 134702523777060) (lf 135805726957799) (lf 135805726957799)) (node (lf 3547567) (lf 855765297758978068) (lf 3547567) (lf 3547567))) (node (node (lf 11544076420) (lf 128655746220096) (lf 11544076420) (lf 11544076420)) (node (lf 128107668906121) (lf 8265060181606887161914) (lf 128107668906121) (lf 128107668906121)) (node (lf 24696963180) (lf 1130525565414785092) (lf 24696963180) (lf 24696963180)) (node (lf 3482023) (lf 96761721258016) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 828753601907441700) (lf 1335429)) (node (lf 26940786647049) (lf 126458467762266) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398212802) (lf 8634031095177303195712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2056439) (lf 134706148212846) (lf 2056439) (lf 2056439))) (node (node (lf 112711552835717) (lf 123151745089547) (lf 104465953243198) (lf 112711552835717)) (node (lf 4362477613) (lf 981879282806915112) (lf 4362477613) (lf 4362477613)) (node (lf 102762974708232082422267924) (lf 1130488177992351752) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 210014640652382) (lf 855758700689211400) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 116558232961156) (lf 1008916276754251848) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414164371814629402) (lf 864785693166534700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 134700241305622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 855760899712466956) (lf 3211559) (lf 3211559))) (node (node (lf 12819095707) (lf 109962706092076) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1117019159478976564) (lf 15235326147) (lf 15235326147)) (node (lf 13355938164705535475786) (lf 134701315047462) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424597) (lf 747680006213517334) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 327691) (lf 1044939578160955428) (lf 4630618117)) (node (lf 128655344124066) (lf 1008892084880736284) (lf 128655344124066) (lf 128655344124066)) (node (lf 15906480325) (lf 9150566955237920948296) (lf 15906480325) (lf 15906480325)) (node (lf 2040053) (lf 7231790284410349322248) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 1053936877918584843) (lf 1071975470918910040) (lf 1187975)) (node (lf 3557187619) (lf 837769590141796392) (lf 3557187619) (lf 3557187619)) (node (lf 135254830153938) (lf 1103492968507588616) (lf 135254830153938) (lf 135254830153938)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 1117009263874179083) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 1008900881242652716) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140752589668568) (lf 134700509741082) (lf 140752589668568) (lf 140752589668568)) (node (lf 3244337) (lf 6125012668180596998164) (lf 3244337) (lf 3244337))) (node (node (lf 6644097059) (lf 15033172020) (lf 6644097059) (lf 6644097059)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 893029) (lf 1103500667773452336) (lf 893029) (lf 893029)) (node (lf 3342687) (lf 999881586957139990) (lf 3342687) (lf 3342687)))) (node (node (node (lf 319495) (lf 14630469643) (lf 972878685722574886) (lf 319495)) (node (lf 15906218125) (lf 9150404801462079504412) (lf 15906218125) (lf 15906218125)) (node (lf 16040714443) (lf 1008922871475208276) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 693629114103578632) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473609) (lf 837769590141796363) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680295) (lf 1117004865827602472) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711885013) (lf 1130494775330652172) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 6125012663782550487052) (lf 3211535) (lf 3211535))) (node (node (lf 981886983818403986) (lf 94568469331996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7084410014100092207262) (lf 918836583665713204) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604257418382426148) (lf 138001460477984) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473723) (lf 738671707447132180) (lf 3473723) (lf 3473723))) (node (node (lf 29139809902597) (lf 116560715481146) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964805) (lf 8634112154473037873206) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927759) (lf 134702925660222) (lf 7449927759) (lf 7449927759)) (node (lf 3457383) (lf 882806692369694746) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960827576454) (lf 981870486713761803) (lf 855785096081817648) (lf 109960827576454)) (node (lf 11879702695) (lf 9150503880653881835548) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9150639026026098540640) (lf 6107603027) (lf 6107603027)) (node (lf 2056411) (lf 1044926382142177288) (lf 2056411) (lf 2056411))) (node (node (lf 10403111059) (lf 981886979388424203) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 1117021358502264872) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 134700107087892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 7231862344203410636812) (lf 3244315) (lf 3244315))) (node (node (lf 103364630364308) (lf 12214255656) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115557171377) (lf 1008918473160097844) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 1130511269615927332) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 972858889278636052) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 123158724870216) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 954865382295502906) (lf 58829979623499) (lf 58829979623499)) (node (lf 974965) (lf 138002265882694) (lf 974965) (lf 974965)) (node (lf 3391859) (lf 107764488110112) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 130854232637472) (lf 286725)) (node (lf 88859811120685952352403462) (lf 13691027532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 9150593969139103825978) (lf 129206509478091) (lf 129206509478091)) (node (lf 974931) (lf 16846225478) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 3489988619) (lf 1071957878195994672) (lf 1155085)) (node (lf 1958063) (lf 9150566931048665137180) (lf 1958063) (lf 1958063)) (node (lf 14295916691) (lf 137999045009434) (lf 14295916691) (lf 14295916691)) (node (lf 2056381) (lf 7969786148149640167432) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 900825487650652224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 981879282806980652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 1103512760522489876) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473693) (lf 7969741114352389636108) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 14227767336) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231151792) (lf 116554944118836) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365720846502) (lf 1130525563267301412) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457353) (lf 693636810684973078) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 3408255) (lf 7010555471708161441828) (lf 1335443)) (node (lf 15772016813) (lf 128657893703776) (lf 15772016813) (lf 15772016813)) (node (lf 59928551661581) (lf 1008911876358930496) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056403) (lf 630578716770140168) (lf 2056403) (lf 2056403))) (node (node (lf 918828892453732493) (lf 94561490010123) (lf 909834889216999492) (lf 918828892453732493)) (node (lf 106114751783085) (lf 1116987273641295912) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 1103473177297993736) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249018049) (lf 7969876220142187741192) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252017190627065862) (lf 1117002667811340360) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12685107355) (lf 918828888695078956) (lf 12685107355) (lf 12685107355)) (node (lf 14967070879) (lf 134705744887830) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 909804095509413900) (lf 3408169) (lf 3408169))) (node (node (lf 35736342749213) (lf 11543543852) (lf 35736342749213) (lf 35736342749213)) (node (lf 42336097181763) (lf 7822257256844736544822) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906726115) (lf 1130525563401519142) (lf 15906726115) (lf 15906726115)) (node (lf 3227993) (lf 882806692101259286) (lf 3227993) (lf 3227993)))) (node (node (node (lf 11074084997) (lf 12483354682) (lf 8781650068370359042084) (lf 11074084997)) (node (lf 11068532859376786243596) (lf 774704904525938716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 9150539935839179931724) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 675614713043927048) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 109960223064116) (lf 972881979022819390) (lf 1433735)) (node (lf 12282388643) (lf 102261292744744) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104726) (lf 138004279656456) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211529) (lf 666609715362562060) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 123154362826848) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592311) (lf 9150638997438796218412) (lf 4362592311) (lf 4362592311)) (node (lf 6778806307) (lf 134705744920602) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 738671705165398036) (lf 3424565) (lf 3424565))) (node (node (lf 1368227) (lf 102266795671606) (lf 1368227) (lf 1368227)) (node (lf 918844288368394372) (lf 954863183272247350) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315497005) (lf 104465953628222) (lf 7315497005) (lf 7315497005)) (node (lf 3514795) (lf 101165404782618) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1044939578295173158) (lf 1122313)) (node (lf 103915460010125) (lf 837755299309240348) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101173961) (lf 9150639019429028773972) (lf 15101173961) (lf 15101173961)) (node (lf 136905775456441) (lf 74771488571400) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11879456905) (lf 1008906381149601846) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1117009263874179112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 137998105100300) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178773) (lf 7453178237092054122508) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 109961632350236) (lf 15944730714125) (lf 15944730714125)) (node (lf 860289795624386718) (lf 900825483422728244) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808365607) (lf 138003608223776) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))) (node (node (lf 88253503491431971867082756) (lf 128655343566906) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 8043645209526441345082) (lf 14564270277) (lf 14564270277)) (node (lf 131407344877774) (lf 134705745215550) (lf 131407344877774) (lf 131407344877774)) (node (lf 3506539) (lf 90164651393056) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 127556502716448) (lf 548875)) (node (lf 1035923583015338118) (lf 123159530176596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 8043681241621995257920) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 134705745313866) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 105562176487464) (lf 8191237171017337569328) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1053928081826021404) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 138003608412254) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 882806691161735176) (lf 2007277) (lf 2007277))) (node (node (lf 46732801187861) (lf 1008911878707740736) (lf 46732801187861) (lf 46732801187861)) (node (lf 136352328261814) (lf 1116987273641361452) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 1130493676490096662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 7453277316283856453644) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 15435874344) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1053962166686400564) (lf 4765294659) (lf 4765294659)) (node (lf 15638249672) (lf 1130500274633703462) (lf 15638249672) (lf 15638249672)) (node (lf 3375437) (lf 82468069965846) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1044931881579446308) (lf 1089541)) (node (lf 12550791331) (lf 16643981412) (lf 12550791331) (lf 12550791331)) (node (lf 12249124496039062568972) (lf 1035933474257403968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 7969624018563054534664) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 918828887084204043) (lf 1071964475802632260) (lf 385041)) (node (lf 97318457409680) (lf 116553870114856) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 134702523547656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 7969903241739952013320) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 112156897542155) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150620029082) (lf 954857685714108460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556818520) (lf 137999044313114) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391789) (lf 8191264172823892541452) (lf 3391789) (lf 3391789))) (node (node (lf 10625612834976808796176) (lf 12214255668) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55531042054213) (lf 8633913996089433210934) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442827) (lf 134702523875376) (lf 15772442827) (lf 15772442827)) (node (lf 3391835) (lf 127555698081814) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 7969786164642314584102) (lf 13221601413)) (node (lf 11879686309) (lf 918820090991247388) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 1035940071327170636) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7231799291609604079624) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 119852807651339) (lf 8191327254005001420868) (lf 1695919)) (node (lf 837769598262853778) (lf 981890277923356712) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865737) (lf 1103463281961631756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 1044916486805815308) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 954863182198259764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 137999715434528) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 855765297221861396) (lf 3359031) (lf 3359031))) (node (node (lf 1859747) (lf 12214632502) (lf 1859747) (lf 1859747)) (node (lf 56630151028807) (lf 8486484158687564480566) (lf 56630151028807) (lf 56630151028807)) (node (lf 130307833036972) (lf 16443179078) (lf 130307833036972) (lf 130307833036972)) (node (lf 3424613) (lf 127553683849242) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605864921497911300) (lf 16644104312) (lf 972868784883286054) (lf 79791760605864921497911300)) (node (lf 3288719399) (lf 8265006121918684200988) (lf 3288719399) (lf 3288719399)) (node (lf 123159128408264) (lf 8634112174264247173210) (lf 123159128408264) (lf 123159128408264)) (node (lf 141303956054201) (lf 738665110377365512) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 1035927978913873974) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 123152013983784) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1130534357749841932) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 738667307118886924) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 123155772080156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 1008911876090232884) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 1130494776941264932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 882806691967041556) (lf 3440961) (lf 3440961))) (node (node (lf 94569074278532) (lf 119859653066816) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638143177) (lf 8633941019886220738618) (lf 15638143177) (lf 15638143177)) (node (lf 131407076245678) (lf 138001863196740) (lf 131407076245678) (lf 131407076245678)) (node (lf 3408241) (lf 972868784883023904) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 127557845057568) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 136353669906516) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228418) (lf 8265096213702441074752) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2007267) (lf 1130534362850115672) (lf 2007267) (lf 2007267))) (node (node (lf 112711552868493) (lf 116553870016523) (lf 8191327243009885143088) (lf 112711552868493)) (node (lf 35737416605737) (lf 819749693805658152) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 1130484879457419272) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986864191) (lf 999900281473581064) (lf 7986864191) (lf 7986864191))) (node (node (lf 117108525670533) (lf 1035933476472012864) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 9150404810258172526636) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 1103486372377247766) (lf 6376087583) (lf 6376087583)) (node (lf 3178789) (lf 101164465569804) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 1117015860944044084) (lf 6644359235) (lf 6644359235)) (node (lf 1925227) (lf 1130507971215212582) (lf 1925227) (lf 1925227)) (node (lf 3490125) (lf 7969732112650693017622) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 10469212171) (lf 999900283352629284) (lf 4630585349)) (node (lf 128654538801314) (lf 774704900767809564) (lf 128654538801314) (lf 128654538801314)) (node (lf 13758980237) (lf 954873078876897352) (lf 13758980237) (lf 13758980237)) (node (lf 958565) (lf 6124985639985762959368) (lf 958565) (lf 958565))) (node (node (lf 647199) (lf 1008900880973791243) (lf 15570763846) (lf 647199)) (node (lf 1466419) (lf 126450682724392) (lf 1466419) (lf 1466419)) (node (lf 16577667223) (lf 1103489669972656136) (lf 16577667223) (lf 16577667223)) (node (lf 3260675) (lf 5682263784414951669772) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1008922873824018516) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 981879283478380588) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 138001058578458) (lf 15101321433) (lf 15101321433)) (node (lf 3522861) (lf 7231799298206673846292) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 13690830900) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 8043645207327418089526) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315742821) (lf 134701986136112) (lf 7315742821) (lf 7315742821)) (node (lf 3539291) (lf 8191237156723686408214) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 14228185172) (lf 882806693175001126) (lf 1105927)) (node (lf 11611185293) (lf 8264961085922410414108) (lf 11611185293) (lf 11611185293)) (node (lf 1827023) (lf 981901273710936148) (lf 1827023) (lf 1827023)) (node (lf 16577781943) (lf 693629111553441800) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 128649974415371) (lf 1071984268219891786) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 1053947873035026472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1549304248956297288) (lf 1130488178260787212) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3260685) (lf 7969669056758351577100) (lf 3260685) (lf 3260685))) (node (node (lf 837756402579759250) (lf 136347495727115) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115691372719) (lf 1053942375476805684) (lf 106115691372719) (lf 106115691372719)) (node (lf 1053968771877191842) (lf 16443179040) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3359035) (lf 1071938082556870676) (lf 3359035) (lf 3359035))) (node (node (lf 29140078370853) (lf 105565599039546) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106405347334) (lf 8634085132875273601078) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449960527) (lf 134706147819630) (lf 7449960527) (lf 7449960527)) (node (lf 3359079) (lf 792718201510559770) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 864776894657298439) (lf 8191327237512327004198) (lf 900799099506311300)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 123159128375440) (lf 1053965465221365856) (lf 123159128375440) (lf 123159128375440)) (node (lf 9445854497302812229816) (lf 7231871349203642138632) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10403094675) (lf 864793387331960843) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 136347495727144) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 1130494775867523092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 76970511826956) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 136349911810076) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 1116998268757737524) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777063) (lf 138001058660388) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 882786895523250196) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 1044953874296242312) (lf 918836585276473402) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 202317522370608) (lf 134705745264708) (lf 202317522370608) (lf 202317522370608)) (node (lf 3506545) (lf 972874282441244704) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 747687702794911780) (lf 1597573)) (node (lf 1333091880732508196) (lf 128657491050586) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1679437) (lf 9150539929242110165056) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 138004683096174) (lf 2023651) (lf 2023651))) (node (node (lf 112711552966797) (lf 6711214091) (lf 972881985465417790) (lf 112711552966797)) (node (lf 4362477609) (lf 1008900880973791272) (lf 4362477609) (lf 4362477609)) (node (lf 12544308434414017740820) (lf 134699301470216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 210014640652350) (lf 7969849198544423469064) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 954848892909928580) (lf 109960223293512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 172627486793754) (lf 9150449846254446313516) (lf 172627486793754) (lf 172627486793754)) (node (lf 123710025195679) (lf 137998776188950) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 7453340366678639755276) (lf 3227943) (lf 3227943))) (node (node (lf 14966579355) (lf 112161729380396) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 1117021358502264884) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545496281186) (lf 137999849930790) (lf 1630363545496281186) (lf 1630363545496281186)) (node (lf 3473749) (lf 7969741119849947774998) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 7969876235535350530084) (lf 4630683653)) (node (lf 1417261) (lf 85768618180636) (lf 1417261) (lf 1417261)) (node (lf 13758931085) (lf 1008916274405441608) (lf 13758931085) (lf 13758931085)) (node (lf 2007253) (lf 666607516339306504) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 130857454469230) (lf 1302673)) (node (lf 3557187603) (lf 100062269456424) (lf 3557187603) (lf 3557187603)) (node (lf 122060287918230) (lf 1130514566271811592) (lf 122060287918230) (lf 122060287918230)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 1008926169741606923) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 8634085127377715462188) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 137999044624410) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 828747003763834900) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 819252) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 918834386253217846) (lf 117111478853765) (lf 117111478853765)) (node (lf 893005) (lf 1130525564072607792) (lf 893005) (lf 893005)) (node (lf 3375457) (lf 8191327228716233981974) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 15033491552) (lf 999900283486847014) (lf 581639)) (node (lf 97318390243469) (lf 7084387479601361141788) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9150593983432754987092) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 7453178234893030866952) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288604689) (lf 864791193073483830) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 981901273039798312) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272265) (lf 1130500272888872972) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 981886983952621714) (lf 10469408796) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 864796144299327662) (lf 954865381221548084) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13134604253569890156580) (lf 16442245152) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506491) (lf 7453223277486374420500) (lf 3506491) (lf 3506491))) (node (node (lf 55528894308389) (lf 119859250413626) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 9150639002936354357302) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960551) (lf 138001460543550) (lf 7449960551) (lf 7449960551)) (node (lf 3359083) (lf 101165405093914) (lf 3359083) (lf 3359083)))) (node (node (node (lf 109960827576452) (lf 1053928081825431563) (lf 882806693846089776) (lf 109960827576452)) (node (lf 12819243183) (lf 8043735265026314502172) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 1053968763756265572) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 8781397851398063046664) (lf 2056379) (lf 2056379))) (node (node (lf 12013723795) (lf 1008908580172857402) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 819749693805723692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 909808496441638932) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277083) (lf 7969732107153134878732) (lf 3277083) (lf 3277083))) (node (node (lf 103364630364300) (lf 12482723880) (lf 103364630364300) (lf 103364630364300)) (node (lf 141300197695665) (lf 112156897542196) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365787996386) (lf 134701180829732) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3227975) (lf 999880487445512212) (lf 3227975) (lf 3227975))) (node (node (lf 30239724199971) (lf 13422592072) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 9150539925943575281722) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 134704670638150) (lf 958563) (lf 958563)) (node (lf 3424627) (lf 12348604448) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 104458302767136) (lf 548869)) (node (lf 127005875298467) (lf 126457528238156) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 1035930175722520634) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 138004682096710) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 100064618266664) (lf 1044939578966261808) (lf 42334217805837)) (node (lf 12819226791) (lf 1008892085149630492) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 16845283360) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 1044931879700398088) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 918839882200645643) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1008900880973856812) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 1130488178931875862) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490077) (lf 1044926382410612748) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 14630469672) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119024) (lf 1053958868151468084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915977) (lf 134705745002532) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162443) (lf 7969687076654419230742) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7231916400593078714404) (lf 1597587)) (node (lf 12550774947) (lf 136354475212896) (lf 12550774947) (lf 12550774947)) (node (lf 1495254455082893380) (lf 8486511185782886891584) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 2056371) (lf 828739306377019400) (lf 2056371) (lf 2056371))) (node (node (lf 918828892453707908) (lf 819749693805658123) (lf 972885284000301124) (lf 918828892453707908)) (node (lf 106114751766673) (lf 100059182432296) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 1130494775062216712) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17248821441) (lf 1044942874816839688) (lf 17248821441) (lf 17248821441))) (node (node (lf 1252030384766599174) (lf 954875276826345483) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015911276699) (lf 8633995055385167888428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 138004279771158) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457321) (lf 972854491232124940) (lf 3457321) (lf 3457321))) (node (node (lf 53328528793629) (lf 126455380754476) (lf 53328528793629) (lf 53328528793629)) (node (lf 55530505150531) (lf 8043618185729653817398) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906726091) (lf 134705745018918) (lf 15906726091) (lf 15906726091)) (node (lf 3277145) (lf 101165136658454) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221568645) (lf 12482723851) (lf 1071984265669754916) (lf 13221568645)) (node (lf 1351139265060642828) (lf 819740897712701468) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 5302214727) (lf 9150566957436944203852) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 6051207670890045292552) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 109955995041803) (lf 1044953873557159998) (lf 1695879)) (node (lf 12282388627) (lf 1035930175722176552) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1103512759717183496) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 1035951068658057312) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 837769590141796404) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 138004279803930) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 747678904554356756) (lf 3473717) (lf 3473717))) (node (node (lf 12013854883) (lf 105565330604086) (lf 12013854883) (lf 12013854883)) (node (lf 954873085387358340) (lf 8634031089679745056822) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906726093) (lf 134702926594110) (lf 15906726093) (lf 15906726093)) (node (lf 3539297) (lf 855768595756744730) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926016521) (lf 15435874315) (lf 882796791127900198) (lf 40134926016521)) (node (lf 130303739076749) (lf 8633913981795782049820) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758963857) (lf 1008926170010091610) (lf 13758963857) (lf 13758963857)) (node (lf 136905775325369) (lf 972852292208558088) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187977) (lf 1008906378532012043) (lf 1187977) (lf 1187977)) (node (lf 105015777091763) (lf 1035947767908483112) (lf 105015777091763) (lf 105015777091763)) (node (lf 136903762026697) (lf 1130514566540247052) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195157) (lf 7969687071156861091852) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 112160655638556) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 918839882200645684) (lf 1581121) (lf 1581121)) (node (lf 65428391780391) (lf 16443572256) (lf 65428391780391) (lf 65428391780391)) (node (lf 3350935) (lf 747678906701889556) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 8265006138411358617658) (lf 15638012101) (lf 15638012101)) (node (lf 131407344877742) (lf 138004280098878) (lf 131407344877742) (lf 131407344877742)) (node (lf 3539307) (lf 127554354970656) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 118753161953312) (lf 286739)) (node (lf 1035927981061849222) (lf 14227898452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 918839883811356736) (lf 129207314800843) (lf 129207314800843)) (node (lf 13651122103079349665842) (lf 1130534361910591562) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 86321394720901) (lf 105557411561483) (lf 972874282441424944) (lf 86321394720901)) (node (lf 35737416622125) (lf 1116978477548732444) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1103458883646619656) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 101164197134344) (lf 2007229) (lf 2007229))) (node (node (lf 10182836931262867980292) (lf 1008911876090232843) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136352328261814) (lf 7822239236948668891180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7969786150348663422988) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 15704342568) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1117012562409111604) (lf 5033730115) (lf 5033730115)) (node (lf 136355080093896) (lf 101166210785318) (lf 136355080093896) (lf 136355080093896)) (node (lf 3391821) (lf 127553415413782) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 1105931) (lf 855785095276511268) (lf 872488965)) (node (lf 15772115119) (lf 128658296356966) (lf 15772115119) (lf 15772115119)) (node (lf 1495254455082844172) (lf 1053947873035321408) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 9224480056518695862450) (lf 5682263782215928414216) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647185) (lf 954857684640038923) (lf 111063023042630) (lf 647185)) (node (lf 864788446912544912) (lf 119852807651368) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070629994644) (lf 138001058430984) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3195139) (lf 1044953869933281288) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 1035940073541779532) (lf 12282159251) (lf 12282159251)) (node (lf 12953559227) (lf 8634031084182186917932) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457315872) (lf 1130493676758532122) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440941) (lf 8781559983183671934988) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 12482723892) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042086981) (lf 9150422830154240180278) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023324234498250) (lf 1130507971886301232) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3440987) (lf 855766397270605846) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 1044931881713664038) (lf 11074183301)) (node (lf 11879686285) (lf 981870486713958428) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 1053954470105088076) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 675614715594063880) (lf 2040055) (lf 2040055))) (node (node (lf 927837191354318982) (lf 123154362794036) (lf 127556905418822) (lf 927837191354318982)) (node (lf 1387172460461703204) (lf 1008911876090232872) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526963769417) (lf 1130484879725854732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178765) (lf 8781316788803793485836) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 126452897726564) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405495) (lf 981884780365135924) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 137999849668640) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 81368558338068) (lf 3408183) (lf 3408183))) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 8634058111277509328950) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1957999) (lf 16845832262) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 7453223280784909303834) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9740205152082650513412) (lf 16643981323) (lf 999890383050162214) (lf 9740205152082650513412)) (node (lf 4228259887) (lf 864776897073512476) (lf 4228259887) (lf 4228259887)) (node (lf 1008919579920498832) (lf 9150621008329054142554) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 136904835801273) (lf 7969732104954111623176) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1053965465221333032) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905995) (lf 1130488178797658132) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 747674506507845644) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305586188) (lf 10469802012) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 105559827677236) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777123) (lf 1103478676735262756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 101165002440724) (lf 3506497) (lf 3506497))) (node (node (lf 11074289796) (lf 12885721152) (lf 11074289796) (lf 11074289796)) (node (lf 14564270217) (lf 9150449853951027707962) (lf 14564270217) (lf 14564270217)) (node (lf 1076488969238724782) (lf 1103500669115629636) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3441009) (lf 127554489204768) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 127558247759904) (lf 1106053)) (node (lf 22542605918217) (lf 123159932829786) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173398221003) (lf 954868680830386240) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007251) (lf 134705745477726) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 119852807553035) (lf 1044953872617635888) (lf 95118293049477)) (node (lf 3288703017) (lf 864785690750451752) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623812) (lf 1103464381204840456) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986733119) (lf 127555697967112) (lf 7986733119) (lf 7986733119))) (node (node (lf 85771907383428) (lf 1053947873035026443) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115739) (lf 837764095402262572) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756454942) (lf 1130507970141470742) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195173) (lf 909828289194442764) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 102266124582956) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 128649974808628) (lf 13624713411) (lf 13624713411)) (node (lf 61030211084363) (lf 1103489671985922086) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375445) (lf 828753600967917590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 327687) (lf 127555698196516) (lf 1409392645)) (node (lf 128655344124076) (lf 85765396955164) (lf 128655344124076) (lf 128655344124076)) (node (lf 112713566560397) (lf 8634031099575349706824) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 6493920521460625080328) (lf 958549) (lf 958549))) (node (node (lf 647215) (lf 94564711235595) (lf 972888582535184458) (lf 647215)) (node (lf 3691421747) (lf 128649974415400) (lf 3691421747) (lf 3691421747)) (node (lf 14967005335) (lf 134699301781512) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 666609712812425228) (lf 3318163) (lf 3318163))) (node (node (lf 50029859676187) (lf 1053958868151468043) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559197) (lf 8634058105779951190060) (lf 12953559197) (lf 12953559197)) (node (lf 17248821471) (lf 1130507970409906202) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 675621312663830548) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 14227767348) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 864791190724673590) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315742797) (lf 138000521019440) (lf 7315742797) (lf 7315742797)) (node (lf 3211615) (lf 1044942875756363798) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 14227767307) (lf 101166210400294) (lf 73735)) (node (lf 15906218149) (lf 819740900799725596) (lf 15906218149) (lf 15906218149)) (node (lf 1958095) (lf 8634058127770183745620) (lf 1958095) (lf 1958095)) (node (lf 2023607) (lf 828747002958528520) (lf 2023607) (lf 2023607))) (node (node (lf 3288473613) (lf 136348502523956) (lf 1044957173836922968) (lf 3288473613)) (node (lf 1387172460461588500) (lf 1116998268757737512) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272277) (lf 137998104789004) (lf 15101272277) (lf 15101272277)) (node (lf 3293453) (lf 1044917586317459468) (lf 3293453) (lf 3293453))) (node (node (lf 981871590655615122) (lf 1117021358502264843) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691372703) (lf 1116992771199516724) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520133) (lf 16845832224) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391803) (lf 6125057704176870785044) (lf 3391803) (lf 3391803))) (node (node (lf 24741763391493) (lf 109963645616186) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027736546106338197510) (lf 1053942375477182518) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960495) (lf 138004682702958) (lf 7449960495) (lf 7449960495)) (node (lf 3408231) (lf 7453277323980437848090) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900799099506311300) (lf 864776894657298443) (lf 1044953871946547238) (lf 900799099506311300)) (node (lf 7449600047) (lf 8043681221830785957916) (lf 7449600047) (lf 7449600047)) (node (lf 123158994157712) (lf 1117015860944076896) (lf 123158994157712) (lf 123158994157712)) (node (lf 9187586568371679461560) (lf 747672309632122888) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013707411) (lf 918836583665713163) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1053968763756265512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 1103486372243030036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 909804095509102604) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 11543085096) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 981894675969933364) (lf 141300197744825) (lf 141300197744825)) (node (lf 135805324288167) (lf 1130507971080994852) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227973) (lf 7969876226739257507860) (lf 3227973) (lf 3227973))) (node (node (lf 30239321546787) (lf 112163608428616) (lf 30239321546787) (lf 30239321546787)) (node (lf 1663051) (lf 9150503897146556252218) (lf 1663051) (lf 1663051)) (node (lf 24696963120) (lf 1103512763743715396) (lf 24696963120) (lf 24696963120)) (node (lf 3539313) (lf 127555160375328) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 7969741127546529169444) (lf 1204359)) (node (lf 1333091880732508168) (lf 136354072559706) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 59928551710789) (lf 981890278594658368) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 774704907479523460) (lf 126450682626059) (lf 127556101013566) (lf 774704907479523460)) (node (lf 3288670225) (lf 94564711235624) (lf 3288670225) (lf 3288670225)) (node (lf 12544308436063486509076) (lf 137997836353544) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 210014640521278) (lf 1044939576281907208) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 116558702747780) (lf 1035937874518523976) (lf 116558702747780) (lf 116558702747780)) (node (lf 172627285393434) (lf 8043681230626878980140) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101321423) (lf 909809595953266710) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 1044939576550342668) (lf 3260711) (lf 3260711))) (node (node (lf 12819095703) (lf 116559775957036) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7084387493895012302902) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545496281162) (lf 1130514568285077542) (lf 1630363545496281162) (lf 1630363545496281162)) (node (lf 3490133) (lf 7231916392896497319958) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 11543085067) (lf 1044942876695887908) (lf 4630814725)) (node (lf 26941055082509) (lf 1053928081825529884) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 1117002666804543560) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 7969660047360073564168) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 100059182432267) (lf 882809985267433534) (lf 1433745)) (node (lf 3959873587) (lf 864793387331960872) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621060246) (lf 1103500665089097736) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 85231410240267290920763402) (lf 119853479051275) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 9150593961442522431532) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913040483) (lf 1130514567479771162) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7010456383720266088468) (lf 3309873) (lf 3309873))) (node (node (lf 1351843) (lf 15435874356) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 9150503894947532996662) (lf 117111747289221) (lf 117111747289221)) (node (lf 892973) (lf 134705745100848) (lf 892973) (lf 892973)) (node (lf 3408225) (lf 1044957169407737878) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 15033171979) (lf 127555698212902) (lf 1122439)) (node (lf 130304007577765) (lf 7527109337371195686940) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214409) (lf 1035944469373681748) (lf 13893214409) (lf 13893214409)) (node (lf 1693419988264583256) (lf 7969687068957837836296) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161703) (lf 1008922871206674472) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 138001058463756) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 1008908577555300404) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 107598678076771388835266596) (lf 16844898336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 7969732111551181389844) (lf 3522875) (lf 3522875))) (node (node (lf 55528088969221) (lf 123157785346106) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964745) (lf 7379562422871689527354) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960527) (lf 1130514569895690302) (lf 7449960527) (lf 7449960527)) (node (lf 3391851) (lf 882790194058133530) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 1116978477548142603) (lf 101166881488944) (lf 106507)) (node (lf 16040468655) (lf 954848889621086236) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 1117019159478976612) (lf 1745107) (lf 1745107)) (node (lf 25502318700) (lf 828759097586614280) (lf 25502318700) (lf 25502318700))) (node (node (lf 14161207443) (lf 102261292744715) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 864785690750517292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 1103503964429336596) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 828753600296828940) (lf 3375389) (lf 3375389))) (node (node (lf 846763051944411276) (lf 12885426216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 1117004865827602484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071984270166999206) (lf 137999715713060) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3260743) (lf 127553281507348) (lf 3260743) (lf 3260743))) (node (node (lf 88858040197222780681601030) (lf 128656283091016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 8486484160886587736122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 138003205521478) (lf 958547) (lf 958547)) (node (lf 3252619) (lf 118759604551712) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p35195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e4921c059024949062278d9ca47f016409551ab81b6035c65391ab19b548e607580f1247148f61679161063548ee41187549c0b15a47025239a38234c291bc0cb06c948d633d8679082e10d4672523381ba036c64f5231806201a2917cd9f0ad237ea39cc73901191b4640886d0a45b34c4915c5691a7943fe307867f21fe1fe2914c6c10d3d489e87587c8a44b012c04f51efa3de1c72911c6d9101e1b3a910c041013d483e3428041008605fa38cc453241d1ade225844f1bf5077e38c87210d5a1adc361878103bd487e36e80b8a43b02e436c86dd0d5a1acc361877d03bf077c036521b8ffe1df290cc7210f721e0290bc05b00ba367290ac1b50475484e6db92118ad2482a907c67b0cf246c2906c6850d0219f4313861b06060e241ae520b87220f5a904d17d240f0a0c902c0250475480e141823aa403113c6db51ffa3ba467a8fec0690006048a8fdc045223147e604482a30e731b444088738a3ef010c03951f588a6033a8f8d1f1017147ce3ff86eea3e31bbc8f7c7ff0db904ae05c86dd0d661bbc095473f8d6e1cfa0efc00707a1076e40786ea83af075c0ef81db161147b602c803301b247ae03491978172465c36151e7850e018c176820aa3b70a1c8ed46fd8fd21bf26bdcd7b19460f746bf51db8cfa19e48ed41f38cfa19e40f9828723b7071411d4dd78cfa0dd4176835c83e7479c6c48dd723b636ac0f9821723d907ce0f991eaa2770b641b3913aa3d7375c8cf91eb049e370a8f6ccc9008244728f5d1e71b1236ac0db919f047a19f433c8283047600948e08d49010247ac8f480dd1ad547ae33e82830cf208ec01091db088a464c06781a31c3147a6136805b0cfa02e48cc86dd06ce1acc1ae871d05b207fa8f3cdd704aa467a8dbd1b70e3147960c68122a3c70a1c18151e1837a07ba8efc6ad0dd6049289dc2a3227607fa8cec80f0e311be640886f89baf33b48cf91dd1ad603548ce827d00fe08f433e867b0cf2093411d8d89004a00a401c91c11a92058c04486cf0d5a1bdc6eb83610196068c0cf841b1c3234ac70780f109e205026ebd19f1bae477634286830cfa19e4134828323ad476e8cf86850d0619f433c80bd017e0d8415380e323b309a48ebc1bf047547564078778a3a71c2c0d751d181ba47428c1c6850d0219f48c151d1835a473e05c91970e15473633e867b02b1472e34286810cfa0d748e4c36504fa0e228c8c6270c36018403183032321471e05c86dd238b1acc3778124a387037c03951c1833645f28dfc0f3026546f637887e90e3d46ee091806923731bac8dbc80f0d8546d638691b390221b9a6ebc3751bad467e33e8679233d46c621a8416a35f1adc39051ad8346067c26251ab808201ca8d4c8250fbf205c3ef51a785de04ca8d2c0e10559468e39080b90d6e1b828d0c67d0cf6466a8cfc283046d07ce8ce8d6a83d707ac00d81f2a33b060c33e867b030a061c6a48d2b233703ec0ae5199854602e439b9197901e1b628cac049013d464e2268e06a32319f406180c506c9463e05e918d817e0d928c5c063050e06f4105518980be01e28c3c4a50235461641487f18bea1aee35d87f0a30702fc072838906c14606320869d21db43b432d517f808e01d2360c8210d82204e409867ea2fb19f433d815ca1df1904877435f8c4a186c260435d86be03241ae517b899e11da3a9c63d0772129a35fc6bf0ea545868b08754a2f318f426d8674a2ef071c0e4862ea29b0cdc8a651758c76139c2c386708d7b1af44055173827605a28b8c6410d3d45be4018743902e1d0a3a2c67f0a621d1440a516d8ca218ec35283090ce945ae3b7836ca2d3070c01551678c921a7a8b2c6c10ed20db23a6c8230e991d1640b87be8d731d141b686b90ed9458e410916190461d028afc2d1224f19fc89387448ffb1ff4307479b900e1e6a8aec04f03d9456e3d987c50eb945663cb87ab90461eaa8abc6b90ea20b8a8aac67d065a0b2411a47038e06454e4038744a2a300940138554a29f07341428234a29b024c0be514b850608ca8a4c28104691f0634d85f31042208c3f544778cb614b440288070f8111b623680c108ed451e324834505c1451600c802707853c8e791823f2115450e1418234a283017c0728072a27f03cc08b513d822e00940f7513b8e32203c39b5139817a030429351378c9e19da89ac3350d2544ce3bf91318fd21bc2897c0c7005544b62dd912b8c6a1584894c67f0f9a449e4038818838707040e1862ea24b116420d51238c9e19c2890c45d019d447e3268676a23b017c039511b963a0cc45f7511980be0fc403b511788aa11d288ac05f01ca01da889c27f0bd9130e261861f0979444629b8692a21f115423a80bd0a4d44361cb910c80eb017c07383e900e94436218910b88a6104a884c67f06d6205440b876aa20f172c3128617220b0ce43495103866e1a4a880c67f0f5643fe4118812a1fb071411950fb8c6619742ad90f990061f2e40b87caa1ef171487ac24321e719fc39887f31035144e312861709fb172c349446b8a2613f4225869a88c7118c23580cea1e318cc32085850b9e43be32e869d21db2004875c823104143a60818156a1cf18cc322865ea1cb120c242802a8baf17542eb80b8a1c70afc19f8318a1c307141408212a1bf16f421350dd853616fc12150db83f6087232dc6330cb5) (ReplayFast.packedGroup 6 0x19e433e921503fd46ee02b91fd0f721c840ff800f000a46ea8fec0570d961bcc8fe51bda37a048a96cc451232547be8f78202974f19ec33e8343174d4b5e02b8128a5ab4a546a652d38bd635aa968c0bd01920ac2967d2bb19a14b362268d1ca59736bc16e8d10a59319f413e9268a3af47cc37d4d718cf219f48eb8d70a52b06fc94a52c7819a11d2962c41b1b711dde3ff8776a58703cc8d352c1870a0c4a3c1c7670f054afe13592baa57b0dd415852bb8cf219f41278236a57319e422292411b564ade13f85eaa447488c05c52b5837e07a2959c6db01714aae07082a8a54b057c0b1922519bd4a5633c867d049a08e2947c15f03594a2e02b80d3011201ac943d2450da549fe0788122a4fb19f40cd926f84fa0d82936c21d0e4e2022924d28f0171483e319928aa3c31a1433d867d0032013c0259294a3bb0d0c1b5480584f208ea32fc6790cfa4aba03cd27d0cbe01e418486790cfa27944e08805146535ee4128757902e1d5a402c2b90c724a2c401881725551d5602b80d9030e06b40918613a3e61c3a03cc65f00f2468493e86850cf6189c30d86810cfa0e24180923d03360564943818101c2189c30d8079234249f4180919104fa0c0c93791c1004a083401380190cf619f40cd81590c260cf403286810cf227944e082b906361d544118801100a28cc339858713fe28ac15681dd013a0f146bd48058c724a2a32fd26f0cf2483c4f9865f06d6086c8ee89c08cbf19ec33c8a1d0cfa279403c91a10d021dac3b68771102e201c3b98757100a20b418d86010c0e1a7c287927f0a2228cc512865f098e14ea642c04f03dd0b5605e82b080f349f493786850d020b5469980791936086469a8d3105da34dc1c2920e80f301e4677805f008649225dcc04f23c10b5603c8cef05aa017c5dc42d599364acc93692b300f2321493e86270c3619e433e82d506020c244f28a3313820ae4168874b0ee6203494542d5a5664a9413d867d0cf2279403c8c8524fa49bc313861b05fe34c418482171466270494582b922de0b52952c07919de03cc9378685256a34c410b8d2f009e045c0be80e125494ad693e82f11a694ace33e92b304fa0d840cf81a31a8634d493f8312a56734dc907c6790cfa483a958cd2f01c20974154522581c2097491252ada4f21db203cd2b100f24ab48eec6790cfa27944f98dd78686477203cd2ad24de19e433e92b11a6a0c4c03c8c9b0436085c6998d311bae34dc907c9e5068627ca03cc1070c2619e4312805f241e4a9c25484ad09ce011c03c520f80be1a140bf920f23854ac633c89c0a55f0714140823aa55b49f469a8309190a19e433e89e5138228cc956881710064a2a956c2b925571d5c18f52a993824a9e509810d12e54a9612e82aca54709ec10552a18cba4a7e33f8803102e205294ec1ad2537471438752998e8e1c9e3f98726a52f006402092958302056a8e7d1cf03614a3e3f486dea4fb4a3c93e867906922742949c0bd018647da948c5eb1a551af635e879ea4fb49f4947c6790cfa2792946c67d06ea0d7293ec67924fa2742945c6410cb94a26012801903dd4a1e33d867d02ba05643428025003203d40f4825d03014a168d58d8ca50720943d6c8170f5949f632482bf24de19e494292830c720c6c3aa87590ebe208c40387730e821d4441682cf05c607740908c8122ce143c33d861b0cf21894634851124fa31d2941d2850cf22e7494392830e9d4a1e15f864905c60484943916725062092943c67b0cf22e3430d86250a1e144493e8b92a50b1924319865d10064a0e40b875724c54a06322865ca4ff143c33d861b0cf2189450e8511144a49f626f84bea4f70a741b55165a2ca1d5293cc807100949de37080b8a4eb34dc8d08d16a4e7468469a4799902e1e62938c63905720b42937c679131d2ee607291f6975b0d9c33c867d17722eb25f6c6790cfa2ee45f6526d86ea34d25dcc3490cf20d0c5dc4bad868a2eb2935c2b9059d499e33c867d24cd49a60cd8364a4cf08e411b8025019245f28d0c1992341499633d867d01ea05c40ad5263857e0d2418d52618cf20a2c92fc4570bd52086411882122e11b9e37388110d89460e05e9182a4bb115c067525ba3d20d9292cc44d1b39495e10d8d6ca443037c91052558516494e33c85eaa47b03d48e05195817a46528eec63923b9469e030819f234d47a606585eaa3bb0ae491e46ad851a1ab48ee804123fd4776356805f249133c62278445246a1ada356ccf103e646ac35691dd089e32e28eec1f3235633c435680dd0cfa19e41418237047608f48ee8255004a06d492591c123d2020464d46ad843219e441d86ad0bbe263a359d235005e01a2356c21901ba016c138867901721b6436e86ad0d661b0c38e8069131e00142ee820099e346ac0f991db0cf2188c30d8cf1193e08642c28d5f0ad2174c57b5251850619f433c8237047608f40da91e8a49f00bc045524d8ffe1c72925c2150432328a678c05f19e24926073807299e31a1400c8041008a010c8e091dd19ae05f46a68cf11a5a059411f82151469482633e9208a48f1c3c922c7ff0d8d48c602d8219246146ae33e91ab2413067c177828306c946ae8ed92092356343c92281871a9d482633e8679010234c40cd9208a357034406d8ca700be46aa922d1db1a1e01640f9924104e202e436e86b30dde)) (q (ReplayFast.packedGroup 6 0x20406486790cfa08dc95d823d25723382359c41b005208ea2ebc0c901b2036c0698d532576335a0fbc34703ee4b740c180c900ae19e433e8d071a1e348c04092e1259a08ec0df8d0d042e471469582750bae17bc06d80d3259e34422f7d1a304010d1e0fb81a11a1e0d1c10c82171a224a54686434783ee068468781a31a2e342c313861b060e032c0648679068e2eb41a0929125c24b74683808104e603640c180cb00ae17bc39087b90dc21b2c05c83fd089e1acc69045ef84e60d140ff434783ee068468792e10346345c13980cb0192015c33c83470402158c2f78d2b0baf15a468e434780ae07dc0d081a31a2e4b746838d0b01b20204313861b060e060c06580c90d0a1a0433c87210f721b841a3838517da175c948434783ee1c843dc86d725ba068468380811a16036406486790cfa08dc95d823d257233420fbc1f7068e1b1c37847fb889e357a363c27305ba1fec36392dd1a591fee10b821925aa354a378c1f71ab607dc3fd8d65068e4b746968abb0de24b7469680810306032c06486791aae0dd46a980db25a6354c2289250957702f406482191aae4af46a947fb8346356a39dc8170ff6183a378c34703ee032c06486790cfa0d7416c86c704ea4b4a363c05701e2060c8de91fc8bab19f41a18aba868f07dc6a74341868a2e9a0fcc67b0cfa2ed41a48be483ef0d041a381f703f2175416c928d1b2517560fc8341068e07dc91c92dd1a6203243aa81632576336a0fcc347068207dc09080cb019219e46c6920d0bd646aa0fbc1a301b24b740c180cb00ae19ec33c85d5179e1bc438787110ffe1fa435886c70dde1b7c39d8069043207e40fb8d331b7a020407880b9002a11241c592c48e77060c02b800302491bc65e785d501b2060c02b81ad02be1cec37586f1101e1fa436187370dbe1c7c66f8069005a0004002802f006a33bc0c180cb017a032433c826d054602e4100823d0bb6027c2f58cec99df02f466e92bf1b65337e06c92dd0306015c10c81f91a66020405c920124c2370a39dc18301b206b40af873b25ba015c66f8d2f024a03ac0768cef009e045a39dc67d179e036496e80c900ae19e410b873d0d861b1c40787ff0dd61cec66f8d3304da0a8c11e823699bf060c0788124979f175416c80d925ba060c02b928d1a6a03c494a8d7523be1cf22ead2dd03064b9c2ea8d331a6a0dd495845d583064b9c06c805701e249fc3aa86eb02be058c40792b10d861cf496f83750ba91cf602b8217006601a22eaccdf244a35d21a3c34101b24b740c18057068e1cf497385d51a6e36bc078927f0eaa1bac0af8163101e493c67086c300d648940198d768bab1cf41a381210c4e186c183834125ba032c06486790baa01e42f585d31a9117560c180d904e646ec10b80cb0192015c342867b0d0219e404080f124fe1d5437886ef0fd21ffc95886df0ec60e1405c834d0bd604ec97185d5179d1cf61a392dd068203640648d311b2a03c494d87550e7a336a1a3d2dd0682036406492591a62365494d8cdb068e1cf60af816119ea1cf48ca51c581960324929473d847a015c95d82551b1a35b4137821b00660a8c03492450e750d1e94d8cdb25ba34c41a080d90306032402b86790cfa06b48e28711068e1fa439e823b046e4aec0df823d1b1a35b410d82a2a5374b746988081068203640c180c90cf219f40b181ad0e221fa436a8237047a00bc04451c581e202048e25259a5ba03640c1805705ba34dc078925902be4a7292cc2dd25c90d0633e836706820b641ae925905ba4a6c972d24f25ba34dc07880d90306015c972806b23bf477c36152e5817a00b4017803519c24afc6ec52e1819219e433e9214a49f0f649278dd907ba3772927d2dd1a6e03c404080d90306032c05e8057024a1bac40786cf0e164b840d7852908de107421e924f19c14b8605e816102c633e46708049257f10f4050529ba5ba19f416c835d05ba34dc07880d90306015c0af92bf253606ba95fc68525ba05f433e82d906ba0b7469b80f10306032c05e80570a520494375880f0d864afc1ec8ddd07ba376421e846ea57f1a1496e817d0cfa0b641ae812101b2015c038821925c24b2a92cc3670cfa0d0416c835d068a36528e2c13f238a1bea1a0c36701b24b740c180bd0192015c1a092b11a62020493f86eb0de2203c3f486cf0d861b7c92c80b925d235b401980690436363415492bf047a4b9466d52e981b202f402b92e900d200b40178cdb04aa027a974d2dd1a6202041b380d9017a03241488d8d244a0aa466d823d257300bc9725259a4b236940d18d9506d24ae46c652b1a5ba060c05e80c925ce4ac41588d32a563060c97392b101b2015c93f86eb101e1b0c9688cdd25be00bc10b8068a5cf036410c826d23754b960b18088a5c74a546c452df819235c21a0c36706821a1496e817d2563015c0c192b124fe1bac40786c325be085c10c80c91ae24b8606492baa5bf03640c180c900ae46ec034826d00664aec6b852b181b24b740c180c9256246ec13692bb1a654ac696e80c90432085c9588d3286831a1496e817d02be0364090818300ae34c404080f124fe1bc437787e90ffe1b7c37d813f02820d0438c8d9e868302040c186270c3613c46d281a3060e36545d6834107fa02e2932c02f0062336c9328cf4a5bb067496dd1a10c36189426251fd8192) (ReplayFast.packedGroup 6 0x1b7405c8185026e358c6ad8da384fa46f209bc1391bf636146f4844f010207dc90680570dae1ce43be87ff0dba02e409b813d030a1de440786cf026a1a1433c867d1b320214017808b07f605f45334739889e19ec0fb852700ae368c1c58391246a48bc39c83d4a46b19ec33c841aa41b19f413585d723230d841ba80e91c2b46440674da3889e19ec0fb852700ae0f3c1eb83df0ad2368a704c41b005220126fdc4550dad37e613882751b1904e609c80d901a6036c6cc8d529be3018c13d80ce9b334a1466b4c8b87be0f746f84bb58cf2493a370c18f01021b8239cc3df0a6a382238ac0c1019a0ab22b2c3df1c2904e60c786d7010219ec33c867d0272116420b841b083a00a41cb85650cbe464c11d823904f208f45da8e071b3a36dc6f68219006a48d439c8714976b113c6fc8bb524a600d4943808c8acb19ec22c867908360e5c1c5802300520cf402b867d0cbe464c11d85d704f202e436c86dd101e1ffc361877d24a615946458d9c8acb015c1e783d707ba15a46cc41399b661adc32f929b04ee063c36b8139241a37ec0c780811b3a13cc13b8057017215940628c8b8dba1ffc38e86d9101e1cdc13b81f700ae19e433e8db704321c5411e8239004a06d40ff82d905ba04cc68e471584ee0a8c1b48d5e8acb19e433e8237047608f40da81bf0dba1ffc38e86d9101e1c5413b8057191636dc6bf82190066079c0f2820103fe16ec15b8564a41b09dc040818f00ae02e436e87ff0e3a1df49068d9f245e36e410c820100260f5a906c08100ae02e436e87ff0efa07dc33d839119b2363467a80cd0a4e0f3c1ef8da38a6a368a67ac6db10221abc36c880f0d86020402b86790cfa08ec00d8025036a06fc6b680330436005403680ef07be0f7467a8da3230e366266cc39100ae02e436e87ff0efa496209cc08100ae02e433c867d04f24a549428237047608f40da81391bf61b6c40886af0db2203c367808100ae35fc6728033241904e6040805701721b6c40886af0db2203c3678cd9006636046cf8cdb072204e26c0c0570ad2085c2f74cd98db6204435786d9101e1b3c04080571b0233641c8802f027304e4044529b8dae36cc70786b70cbe0cf42eb818f0102015c05c86dd0ffe1df470381f70cf60e4494d83df1c2a115429a8526a537015c1e752918dba1ffc38e865f1b560cf42eb81f700ae19e433e92e304f2085c0db823b03fe008401282d905ba04cc695524f851217aa6f9c2191bc70b748dd4dd984de09cc6c64d858cf24ada370c0f105ba48fa36bcdb31bb238646c28e01089e020432f8da504ea15a46f986e11bc6063c36b4df39bb2361406d924f04f236f236bc65f1b4a37cc70092910dae08646de4df38cf638041ee910d1be54a460fb928d84f246f26c2cdd91b0a03646b2528584f24aea6c2cdb31bb23864705844b250a378c370c08103ee015c33c867d0cbe0a0c6d2823b06ca09d40da81bf05b2361410b81ff0e421ee437080b9030a3592942c65f1bb236946d98e1900ae4a1470045678b3243fa2b2c5670aca43fa942c44b0102063c13b80b90dba49fe3ff877d242149662b483d6a41b48e404483f9027304e400a51fda50a364a8efc36106ea373a8dec67b0cf2114c07491bd0835376632f8db323fa37a490692d90322020433d867924b20334135828304f2106c6ee8d951b5e0e5c2b480db0432477c6ec5259a41a19ec33c867d047600a4915c453083537a60f98de8a3fb197c906922b019a09ac13c92590e3247f292ccdb30cf219ec906841b072e4b640c8808100ae02e436c880f0d861a64929c0571b56381c6e18df9043200d41ee806ca4574834927865f2455493e0fb86790cfa034411d802123e948ae6d9833d0bae483496c81910102015c05c86d9101e1b3c34c922aa47300bc046522b810219ec33c867d046e08ec11e8029037e10646c4841d086a00cc0468ceca41b48346d984f11c1e0a0c34c8ddea43b0304158520d9b6613c470792d90322020490680db01a636e495d8ce6a41b015c33c867d0cbe08ec6cf81b5037e09d46c08217245e17ba8fec0db01a633725e7cbcf0171477e1ee86d6a32b19e433e823b00421a1434186790cfa08dc11d80cf037e46528dec023019d46ae062823aa3470a2c2f5519581c609a28c9c67d0cf20a1411d80290cf6116c20d4db388ae34d633c8d07850a17aa677c45b083600a466fc28504752f3e36e924500d92ed638c8cec974f357c35b816324691b8e37180b895771ffc358412580ae0492378c0bd01920ab236bc057243907de32f81f68d6f1adc70384471c1d1b1e6f181a11a2d0d1e36c80b883ef032c06486790bd607dc0cf83470baf175c13a82771b29175e6d582731bd10d1e2eb834725ba060c06480570cf219f43638dab1a9238648c9808101721b6440786c3047606fc39e8d888d8f175c1a386c71b4a4b746a180810306032c06480570cf619e433e823b005206d40df841b1b0a382c10b844b0bde15a470046c78bae07dc0cf86c70dae1bc434c8d948de3032497086f10432085c6b846f188a2060c02b80810bb217ba36bc1f7033e4b7434c8d368d8f11442eb92dd0d8e34c496e81830192015c33c867d04764aec94a81b519aa34bc03f8217245617ba363c1f7033e1b1c34c8d5a8d8f11442eb818300ae020405c86d9101e1b3c0fb819f0d32))) (q (q (ReplayFast.packedGroup 6 0x468410c8d1c86831c8403c86790cf607dc30d867d0c4a0d048d0815d004e106c22c84c4868337648c9813700ae35246998d31245a113c06d8219068248d41cb8d3907ba37c40ef800b04010d0622c8d2280f3197c66c8d4323421ce43908db319b2175c6a18737234201e43fb8db680f336cc2eb872119b2350c8d086270c360c1c09b807906821e2422583fd14ed0d06933823d010619ec33e81f702ba03ac8e6815f0e6e468402b80b90db21b7440787ff0d9e1b0c3778d2b1a220d04932808919b601a412a92568683020c02b80b90dba1ffc38e86d9101e1b3c11e813700f208648cc85d1068217bc10183fb000a06dc16e808d1a1a09546684d1180ae344469a8d8c99b3197c66c4d5786d206b266cc7211b66175c66c867b0cfa07dc0ae80250c3646843128d571ae2149c29a84c09ae336cc39085d725b633626abc6790cfa033411d4cd98d6e04dc6a48d3f1a6233640c48d2c99b3020c09b8d3301b6336268ecde31a3933d60c98de28fef367c6f98d208e73064c0c48d0a8e6f036406d8d528e431c8413c87f68e43197c390873703ee1ce46a147218e6e19ec33c867d1c121cdc0fb8ae90bae1ce435b813700ae35246988d3f0ad20e4494a83d71a5e1e040db82170f721c84100473984f21a1433d867d19e91cde32f813708aa03340fb867b0cf219f439c80cd03ee46f409b871915d2175c06681f70cf619e433e8737088a033409b86790cfa35246988d3f01064a54942823b1a5e33540da80d31b0134ae02b8d2b1a6a36aa6a1c1371a7934d616e81229a4704dc6a486991a8533d68e6815d003e03d406780e1030131b68ea86c295d3115c6c247f7826e07dc33d86790cfa1cdc69b47399a7a1cde902815c8e33064c0cb8d232342350a36bc7f70ee61dc41b74137826e036c06c8d53026e034c06c8d988acb1be43bd4137826e159436b87190e7207cc8ed87892482086439b41f9868207e238cc6d70aca04dc39c92d90f1229dc227871894ef1a1433d86811bd2197c6d583851ad608641b48acc8f1348046e147398dae1b6e2228d348daf159409b8d570dae1b6c0f991db1afe1cde33d86790ba62ba236dd2610daf197c36b8ddd0dae367436b8dcf0102015c6d985d71aae04dc10c86db0bb2381a36dc0b90db2203c39b86790cfa29dc2f782d9036a0d0411c823d05451b5e30d8db30c46161409b867b0cf21b6c36b8d948db736cc6e7808100ae175c05c86dd0ffe1df46ab86db1b561e2439c86991b491e26066845319ea0e446cf46db8aca36cc6e785d703ee35c48ca80bf0c36188c2c281370cf619e463681370aca020402b80b90db620443c486d9101e1b0c33d9253221a383c70e839107ce36f26b8cdb31b9e175c6ab86790cfa033411d8d71046d373e0c781851ab536f61ff8d75883a11c26b8c1b5047a35d26abc565026e355c6de8db723b636346e1867b0c46186c2b4858515ce085c1418d709b7b49846abc5651b6e15946d7818f0102015c6d98dc304ee02e436e87ff0efa197c6e18d5708aa1ce26bfc21923f935d6040805701721b743ff871d026e08648cc81ff05b20d026abcdaf174f370c34c8dbc8ef301b4361880f0ef20f3a38cc7191c01184e30981b28acb197c0fb8565174e11146c2827d237a1ada5d3cba70aca19f413e81f723212ffe07480ce974f2e9c2b2867d04fa07dc8ef4ba78aca07dc13e867d06c20dd45d381851aad2e9e22b856503e619f413e81f706c20dd46c981f70aca09f433e836505b20d841ba83670102015c13a8569017229dc36c8217101e355c6ba870b254a06b253bd1ef017115962b2813714ee36146ee8de91c2a365253bc5651b2a04dc33d86230c3619e422b8ddd0b0a1b5e6368de88acb15942228d850dad1c6633d844503ee149c09b81350d0a19e435b84170e32443429a846502fa37b45d38dff07c229da36bc1f7251a1ada2b2c18f0102015c5ff84551b0a175c05c86dd0ffe1df42b287391b3a2ffc22a818f0102015c0fb8d850bae02e436e87ff0efa159439c86d9101e1c2c361867b0a4e14a46af81af0e7a057c0b18d7f244a33922b2c67b03ee149c02b8e070a6a159436b4bff97fe36146f0818f0102015c5ff8d850bae373c05c520981d237e26e7c1370cf6188c30d86790b0a373c9488c6d8ad231b25ffc4570bae373c311861b0b0a37840c7808100ae02e436e87ff0e3a033409b867b0cf219f4904856917fe0d2490a8204a413063c0408057252202e270ac67b0c46186c33c85690b0a31b62e98c6c9bf720443c44df984f2033a6f8c05701721b6440786c300da00142f74de19b4a1a646d54dcf9c021a647034ce1a50a336a36bc3cf07aa0e2c1c89235245e383a09cd28519c104de0fb867d0dae04e409b80d101b2036c6ad8d5304fa0d841ba84551c2904f60748df0826f04dc33d86d703ee37ec293813d0a6a186c31284c12412373a5dad2551bd104f609b81391bb904de36b867b03ee37ec29381390102015c09b813d176a37a48ed844f1b5e37846ad827107be0614563c0b90db21b7440787ff0d861df40358007079d04f609b8dfb02721b5c04080570c46186c33e920d1bd2161422787391bf21df43ff86dd0172061409e8d531a9e15a410c8ac6a41b37ec69a4de18a6a378209bc65f1bf604e436b808103ee015c6c28de9089e483439c877d0ffe) (ReplayFast.packedGroup 6 0x149c243850a86ff1ee43b24317870e1a2c1bf42d58ece1e2a0d8c34100e619f413e837505aa0d8203ac80f0ded01ce03a81b100e60d020fcc07f01ae08fc01c80888363197c03a91a10c4e186c18386810d0a06c41c2830a80e7165c18b805f0d0a01cc8e180bd03f1165e07a929322f913ce076812287fb067438e434180f232ba0d8c075036201e41a08cb2836301d40d88341a2820c5e02186850cf619f494b41f9830247320fbc1dd21f506c603c86790cfa2ba46648279047600948be819d0ba101d632f8074817301148a0407580ea02e403c8c9b0362351a05cc0b900ea379c03c81b1196506d632490fe8363039c02f86850d0619e433e83f123f601dc00d804104d208e209bc05f008a01da05cc6b700ea1a14313861b0d020e1405c81371b72383c6b1836903ee382c0d08307068104de05c80c90d021a1403a83850d6e189c30d86790cfa04dc0d08307046e1b1c12a81b51a9e321c6a98d6b1a16353416e82150baa06c20dac23d0c4e186c18381f91bb2063c04081b506d203745f683fd062e0d062e98bec862f36ac6c4805b042a46620dac6270c360c1c6c68c891b864b2c0d885d3175906c60fc84f30cfa0c5c5f6413780ea1adc09b8ba681731a043428075070a1adc6ec818f010201e433d81b5197a367c6dc8e0f1ac6016c1b480dd03ee382c1a0808508aa149c0d887110fd21b7c67880b8868336e46b180dd01021a1433d867919ce05f43638163019a29cc29385df0a52473a0fbc6991c1d06d6340868500ea0e1435b81f7026e06d41a080790166327a18bc5990b2e0c5c5cf43419bb2063c04080790cf60da406e83411b56329c92084550a4e06c438887e90dbe485c05c434181ba0da40c780810cf6016c1a0844b01721b64407870b0bae11540d885268baf063c04080dd00b6112c05c86dd0ffe1df403c921119710d0602d80dd06d2063c04080790cf6332422a852703621c443f486df0172111c70341b18a52037c020805f0362057c1a080a0836b37640c780810d0a19ec0be86c7019a149c29481b51a9e35ac3fd8cd700b6035c05c86dd0ffe1df49088d5e836b063c040836901ba175c66d816310ea06d22ebc18f0102016c0da816319da112c05c86dd24fe33920dac67b0cf206d209bc0750d6e04dc05985d6826f1a04342838502fa04dc6b586991ac904de33d86790cfa0da43758699191a33a40b18a6b14ba04dc53946eb8cf6386467684f102c629aa0fbcdd91b1a354c3c48dc303ee016c0c7808119ba035405c86dd0ffe1df490946c78d0a1a0c33c867d23b208da35bc0750cf20a148f486830d0a19e4142867d046e08ec0df8269004208f436d8dd9031e020436386b700f2329c64f92332496016c1b491988d8f01e465586b781be49721a0c46500ed07de03c80b3195506d60d88a7314d61c441fe924882731b7c05c40b38082017c8e140758cf219f40fb80c9030602cc69b8d3f1a62020c02d8273238a352494a9285046e08ec2258d2f19aa08f400d803900ea07cc06a8d2c80eb01e464d842100ea34e2059c08103ee032c90b8d850d6e02cc6ef8d951bd2377497083910ad206d468b80f102724a546bb80390e4106d66ca80cb1b0a37a46ee85690c36188c2c286850cf604843638d5b09e204e4942816302fa2a0a059c61b03ee032c6c286230b0a189c33c80b31b3e383c9178737019636143778e0e816707dc0658d850c36188c2c292170102032434286270cf219f437583070e724a549428237047605f411e81b50ef202cc6ce8d0f1a9e33846b6839101e2058c01c80d5002a0d0404440b380f20b7464c80b31a4d1de603c8779194e02cc6d447798fee1de40598e048fef19ec33e8bab179a04ec52c477980f232e46488c9f0ad2058c52c47398c36188c2c28079199202cc70e4737860e348416e85d317b51bbe0d086991c151bae0fb80cb1b0a032433c867d03421baa0fbc6ef03ed1c8600a86af10221dec90541f780f232cc072867d0cf209e40fb823a862f0c5c34a90fe8ddf19f433c827904760084377871d81d21c6622a80ce8ddf2ba433e867904f21bae11d85d701ca07da2ebc0791992174634c8cc086832aec36941f78042006c03941f3a446023209bc31709e61a542cc859721fd02ce1f8858c80fb011c03e40ab84fe0ac203cc65f00f207dc33d86790cfa02ac903815c81570d040f980ab016601e409b81f700ae19e433e8d311a6608648cf8283047608f41b08365036a44ea0f9c5d10bae197c0f945d780f207dc6d1873683e717440fb867b0cf219f40f9815d004e106c06685d683e717441a08079026e188c30d8d311a7a34cc10c919303e616142278569113e49422e8c65f00f2189c30d85d10dd6468439b927d25920dd418146eb81b204dc69645d18ba201e414185d78cf619f40fb815d004a19e411d45d1868201e419e81371a6634fc69885d1088a112c5da45d1843204dc69f808324a201e21a0c079026e07dc313861b0cfa09f41b0836506ea49cc181407980f20d0432f8d94868304dc03c92750682061c6ad43418e4201e46d7813724ea34dc33d867d03ee057407a8cf90e6e48c4361880f0dd603ac09240798cbe01e4390813700ae0d0405580b50e32116491a873907160e5c8d084b31a7234cc69e8d31191600d410c877886831c846ec8137068236dc69e8d9d01b6)) (q (ReplayFast.packedGroup 6 0x5fa8e9c6570989473e32b830085c70adc1a282e2a39b1fe43ee85a0a38b11fc25451c3881635928dfc759237b454c938459f8ba6167a8dbc33d065946562058504a3231f543c651798f7e14b28bac14f0a0d450628884f8a27b1e7c405865aa27702040418ddd08f644de3d791238f361262890c28306c1447e401865aa23316f421550e187461562845c115095942260a78f25890e141a70ec3310d253866956836c9c2b135c29d4e0f8536091a705c10d02d938263ee87f89c0f1ecc27d431f90260ae491d831e9c0b0ae418f4e01837e08d26ffc08300fe10aa6f9c0831bc137c693c87e09bdb4a7c32d416b810201fc0d5816a9bd31ebc6f3d2790cb537862a085a09bbf1a9c3494ddd88f613ea6ecc283065249a26e7c7930e091e0602d8781243646bc90f800b0401370e041844b068d36f68a680ce9b7301340504db787a231b40364db380b2203c89981229b5f059c0444dab84de0da41a64da98a9616ba6d2c26f06d249dc1bf834c9b4700d41ee83d11b3f31b40354d9d9b32423c1f090889b330f741ef908a9b2b3cbc2b48f249b1b01040504d898a46361624385049b03066407d81549aff172c2214d7789fe43a26b8c27d055933c60448cf1035d35b60cc81329ad7064c16e81229acb121c28c85049ac705540ac81030a09357e15680cd08e1356e1f7807a9aa703a41564d4f806601b236fc5530dbd35362aa862e9a8f119403b4d4384fa0dd46994d3988aa0fbc23a4d3788fe129a648c263192134d60db873d236e07fa699c0e9056134be030819f019d34b61bd86929a574a1c0454d27834204ca691c1db23a5348613f82a89a3b09fc1564d17819a11ba688c353019d343e13e81a30e3933a60d18ce89a1b136423f87529a170e341e74721833e01843904cf9835e022c678c6d10e1933b61cc83c6994f11746534ce985164482672c6e90da5338692381ae99bb00bc0344cdb85720c6266cc0e722310fae1f5918899af12941e34cd583b63232668c02903dd332616787430ed60daa662c1c303dd099e337859284cb099c132869286ef0ddc1894cc186ee1a4a65ed23b10252fb65f686c2997300a41e24cb3868e474a657c53508e932ae24a8110994f0a2c2f64ca3a486475c0a04c9f804207a264dc31506b5326625283ca992b02f41b24c91887e028a377c19f0ddd32360c680f12485322e2dd87a49913171c3494c878da649140344bed83b604925edc0e3087a028a5e6c02503e12ed63698bada3e6490a5d5c67f0ee20db21ccc39b073218ba5d3c069237229da55dc28b06c52a0e360869a9047206440fc7c30a59205606b8039047e205240ec7951031206e38f91310245205e11e85d6860b195c18342fd85fa1884182481580fe47e20f9c07f03e517be02d85ee83bf01740ef4811830e47b2370c2730dc1203e224920a900f01fc94547ff8c7644da3fec04f227913ce0c384f2824b061c09247f3830e4b9a3f4c07f247101b602b806c80d3015c034406f80ae01ba035c05700d501c602b80708abb18d42ae455f8c6a157a09fc081027d07fe02d81fe811b01fc0464141810205020a1c08102850f4e02e83d287a301741e8408980fe02221e7c05d079d0f5e02e83d687ab01741ea420580b60812100c05b0401080e02d8202824f0164093412980b204a2091c05902450ffe04183fe811701fc04542d38c720b4a168c63905a10b5e31c82d6893718dc24d449f8c6e127a24ec6370939126631b8498859f18e416744018106100232ec6330cb919863198660892f18dc24b45618c6a15822acc6350ab1156e31a855a8bbf18ec2ef47e380c247da3ecc8070ff91f3640387d88ea3201c3a847c5900e1f323d2c81710291e3e40b878e8e5b205c3964701902e1c02358c7ff0d611e1e3ff87a48dd31ffc3744347901e0d1a355c80f0d551dce40787868ee31dcc3b8475f8ee61d7a3a5c7730e951cd63b987348e531dcc39447098ee61c223e1c7c50f851ece3e287b28f3f1f143cf47958f8a1e52383c7c50e0d1f763f987e28fb71fcc3ed47938fe61e4a3c2c7f30f091f3e3f987ce8c1f208c30747d590461f723ddc8230fa91d9e3b387ba8f531d9c3d447a78fd21e9a388c7e90e211abe40886ae8eeb20443ba471790221c5a33fc81f0cfd206640e867e902b205433f47f9903619fa35ac8190cfd183e3fc860e802b1ad400a46b18d620052357c6af00291aae355801494ef03c402c91e48dd706143754a7380c64a8a52ec63924d529663269174913f193c8bc48758c76447a105c0630415084e0318212841f018c107420d80c60832108c06304210cb633e832c8ce318ec33844a98c7a12a2283c67b0a0d142633d85088a1719ec28545058cf61412099c061026501ee02f807a895f18f425744ab8c7a12aa253c63d094d12b631e84ac8b5f19e42d7407780be01da339c63b0ce519de31d86768ceb18ec33a450d8cf614323fdc0e723f51fde03190e08f7301e465c478b80f232aa3c4c079194d1df603c8ca28ef301e464f476580f2326239cc07919291cde03c8c9a8e6301e466247218516497237bc1c303e11bbe03091be8dd702040778161027d1b7e2a8802a8dbb10f423846d98d521a4a363c7470d6f1fcc398462781b648c22efc4e12245175e13780dd06d20a8a2eac6a7066a13f22e8c0bf0bd9165e8f98762870f) (q (ReplayFast.packedGroup 6 0x4cb29e5c64f0ce54f2624b85bb240d332615b8cc8a78f0a741b74da3871a368a80ec06300be39dc80e821b2095237614e88dc903f4c4c16747f5903e1fd29dec0c7018601849de53c5867a0c1a9e1c64f278301849dfc47f09814ef626084870a4d4256699909491cb23944a381fb11314ec641c93b11085199e33393bba592031c06180610a4e193c9d0c4870981212e35286749037206c10247bd803e005c08d46678cce131c42e86470f79199e33386690cde131c4328587113e4e82333c6672776212c327932c9097210c42e84c710960d149de9166a7770314061806300c20bf43288303265a0b0c1b047bd8a5a1ef487593ad8bb21a6a333c85d0cce19b426393ad2776212c18488430c924efc9de869aa77f018c2e785830bb221929dec81f10554eee1b393aea76f0dac3b8882ca75b20e442093b710960c2442182b70c92017c9d69167104a209c3a18751059e0b8410b93b9842a3a1a9d6c33d06924eb442253b79072018c030836706164edc19e8343060e0b0c42253b780c60a741b5876921d61a7c35086470b9e160c43241f1802e00842e581f0a4d30ce493453b58e860b429d9c4db078d4ec60fd8864a75f031405d82b0a75b0cbc1c253aba5fa49c29d4c06300be39cc824821b20354e9e10c821720454e962f793a380260f5a9d0c84f10ba218c8bc8854a067017c747821720654d2600b802103dd45e69a49178a73f031c05d8474a73b0fcc03d4dab831236aa9cdc26d0bdd077e0ef8200a733040407b817aa72f08ec11a939585864e4e198832ca7230e341ed83cea71f09d4100538d894e046a9c5c3d1016e08029c4c04126ed4e1e21b9385872e104a9c1c27101ae487a27fc4ff02b94e068bb820aa6ff0ccc349537d89e2050a9bdc489073e18ba9bcc01b022d328e0c981228807100c6c440f1831a03c40b08ca2a6ef037c03b537582e6047a231c4dd2592118a9b9c33926e305f40c080f502b94dbe3fc87dd0b354db63ee87b0a6d726f44b79369821a283a9b3c063019d4d9640187cb0ab14d8e33e832f0d254d8623f935f8cae18ba9a8c5c126a144d63539134a6bb010c8c4535b89ce1d4a909c3ad2426126c304860d0abe4c4c16852138f3a1e843e7874b24254d6630582d2a6af0eb49aac5410ab14bfe302860725fd4d4e24384c4a6a30eac2ac534d8b6614449a686090c0a166c9a7d1a90d354d3628885b324ea4cf29a5c5bb03ba0b4c3a387490f9e1e7c2ad860909314d262dd84c9075a47da9a3c7ed0bf14d162058442a6871e543e853418ff21e4c217533f8cae12ea8fcd1530f8a47e4168533d8a2213d299dc5c303b20a541255339868a0db2984c63926114cde7399335a0aa0f7482b53338f8a1fba998c6a50bbd4cbe326932d8d4a19ca995c1d90ac14ca62708674a64f4a8c297532589be19d2991d0eb0d394c863cf8496a63f046c0bf531d90064c6e3a19270a6330ee423a531785a21d2c406865aa62b138c25353138f9e1d1a988c2b705a14c3e083817ea61b194c260530b9e8a058c75c5217a42e19fa984d12714b94c1e401874314b94c1631992a0a60715042ad530188f6126297fc49905a24bf63a587a0a5f71204285456f8ade18ba974c7f90d7617ca8abc7dd0eb53d363fc87cf0ab13cfe704859c8fe31fc43fc4ef39e7e4ba47a681651de53f1e8ab88269e7f3cfc7e352f98b7a2062975c74b25d54bde15c915ea5eb144427b52f3890e142a978c02f00d64a1c3f452ef8d2205f233ac64f0ce9448e89186b4a5db481c24b4f199e32058c7ff52eb901a197279fcf3f02ce3b7a974c16102c63b02973c1651df14b9614081c5041946e68dc81228397072c971c1cd0c5d4b860de820ca41b483419c80a08d57016c0db86aa8897112c1c8856907ad4b7e2b483d4a5bb020c2248346a5b7038412780a2a5b3066c1948154a5ab191c34e52d384f20ab2967c5bb24c120864108800a59b0eb489552cb88f613da964c06109854b162a0855ea57f014c67652bda53e439a95dc29b22114ae62fa92b78d7620226cfc391088e0f7c3d4cd9f079d135626a87a90d994ac6351864f09be0c2c33a52a5809e046a951c7c3103132ae01e8caaa53b0a0c067529b87c2125426846e787c21254373806aa52f03b40788eb4a52b09f41b146e78dce0442949c10102b94a463b5836ca38f01648e3528d80a607ba945c05300554a162a686550c5d17ae06080bf0bd547c60c391f1025149fe0cd832905060d6a93ec329229549d63d9882b0f621f742e9859b24e7180c34d526b89ae13741e142b381c2028a155c2b3017e0aaa3b6d1530ed949a604e81809a1f343c1c452658bb217d2930c53f0ab549662b592578f761f2292ac7c31055494e3528692823f03d40aa4119823e006408c52518ba61a72216c3a30859493e2dd8812a4930d0c33f875f063949062408752a4731f742cf523185060d8a917c481094d48b626d91fca44b13948fe522381c611ca90bc70902d948562c68670a4270b4c305855e879718e43fc43c1878200741e552118ff21aec2fc520d81c6028a905c2b70e960b3a903c79f1031481635192018a3214ea8fec481095147ee2da8df2a3f3182c2ac51f78f321f2c2ac8609092d47be1d7842ca3db11fc26b84a88b3f16cc2cf51e9890212b28f2c3430639477e2de86b4a3b716f46ff51d9829e) (ReplayFast.packedGroup 6 0xc9606d821904da0c861a391c70d86000c03442af8d4e14ea0ddc1bb27ba3dec2198321064a0f641ee83df1f62228403c80c50176007c00b837b19ea1a4c40893f1055d0dee7d880c7018a02ec8538d3306f611c2192c1bb27ba3dec21983211d4e0f7c1ee806300c20c9480590a71f6641a46cc80d9030e1fcc10c826d1bc60b649e990c0864b06ec9ee8f7b08660c841ef8ea700c6018401083251f423e7464282191f2a20447e48ed5047e2202408c01f002e3a02192c1bb1ef610cc19083df27e60f6406180630046005c0108811209a3fd464280d9030e40ac39e86c90e2206bc0d98367064a0cc49ba8fd9078a058c21e8f0e864b057c7e4833b1e1e058c1928fd8902306ec7bd843306420f7c9f980630042036c4088fed190a061c80f8033043601a43648711035e06cc1b3836920c6321c19883231f923f4c0b18f04990f0314061806326ea0d6c7e982d9174d2046219832107be3dec0dd8d35083a10c4736843d047a204464380831e5539b62198219037639b477c500f8b86078416b8fb9a6261582736ce6d209534d61ec8d349df30864440481184da08641ef8021083a10c46438ef91e56321422388111df9321e10c80db005e321c0464ea787b20f741ef8fb111423a9a7d8d3fd1bdd3a9e03c83d9018e031405d80210d2639ae7358470864310cc7bd83210376403c06c806320da4fcc0108ea70e7a32148204ea780c23ee4807818701b2018c83680c501861b2438881b306ce34cc84787f306d20b641b190c4864306ec7bd843307b20c849ff93e09a6b031c05d847099eb031c05d93fa89fb085c69a432188660f849ee81bb1ef6228403c93f307b2031c06280bb08e233d48048deb06423674699837b86f613f4156432180c23ec40c380d91bd6018c83380bb018e11c403c87f304320b6416e90bf06420d9c1b881b30d261c3c21f924519ba3c82190cdeb0176031c2388079018a030c010835b06423a9a67ac0bb07b2031c238841d27ba06ec7bd8433114201e401093fd190a10ec21e869319ea39b47de901306722204825c29b1119404e0dd8fd5803e005c08b4fbd851a086480e4cf580f21a4c00f801727e2018c9d7904b1fe63c2c81480d9005e1cf436286d10fd2022c11e815f02c60cec1928fd49143031435388a119ea14dc699909099eb1a9c06283df0a6e4252450c3d9018e02ec031806100aa008406d88a107ba0f7c67a82190a6e43347de8c8508e2410c809841d087a00cc0c3908d1e6133d629b90749143018c450853720dd228613682192806036c67a86a328022282a01c0610a6e3eeaa00c821241d4ffe9ff87bc88674f747bd92c900c6017c29b84331d1e39cc749932510da190490784cd1002215487593e30d3615a4432443387b2031c05d843308e13a1e72d8e6f86620552219d3dd03763dec9648e871cde10ca846c26d036e08fc8464fc98176005c7e4508d83e602341e686d3249a0802737c05f197e32dc1ed8cb488674d2429b835f018a00842198e6f1d4f39ac3494e6f80be39bc0318e79018a007c00b908d1d0a0854736888d05362204740c339022d39b600f801727e110ce9a4853706be031402f84331cda3a048888ea71d0642361bd8d329d4f018c02f8e77042a20e2740c0c5004239ae2e585c7046910ce1ec80c50176018c030805f07b639d47268e631cd63a9c0db8187211a1a4c21985cb087e3a8c2c682ad1c52020c22385631d0203549cdc2152735423606280210b26423419c83330465423600f801727860472743d40103764f747bd92c9087a10ec1ec93fd1d0e4f349e183129d0f14dc1af93631d0e4234a01435f80c20d7a846c021226a4572743c05f211a44441bd8e86a11b017c846878aa8070a34a01833504d1500e062802104654bae9759310a8030f647bd93cd27ff4f8c9e18588a7fb008c00b863d078d4fee21d8470a187007c00b90c2a73f031405d82aca18718f408d508d818e017c011923503613df60a782c3065910ce06380bb086611c27bdc1bb27ba135c3de4f79a186350c8464f7783ba233a7bac3d90b25390630382d09c77200c3a193108377017c0dd8e3d1efa0f649ee85351ef60f847ba8f4f0046005c8f6851907863ddc21e8f4102f238ec76241bb87b24e7c1ec81bb07ba0f7c7204f77818e030c05d801f02ba055c19986dd030139068f68e41279a3de2720d1ed0a6a4f347bb4e3b82c620ca0ddc05f1c824fcc02f81bb07b638ec42e93f987b238fe8f693cc8377017c71f853527b906e60dd81b90c1d4fde32d860f10014fd63bf921b2262487c0049242a7e714a49ee53f1866e045a9f5d3eb0d254fbe314861d09814ee69dc8e7aa7db140429353eb822e4fa619b8312a7cf14fc2ac53e584e6378a9f1c6532781160e3a182d68aff160c30e857ea7c342e49efc3df21694f761ec939ea7534e9c9d44fc982ee027a672c16719c93b8e7718fc902ca3bd2771c16702c23b8a9edc6410d354f6620585ae84c3098415453d7868645c21ffc39107fd4f56061801f02ae4dfc0ae53d3818a030c1b88362a63b200c72ac743059d38be98e86609c4b388c7188e1f02c638ba711ce231c4a059472a4e2382ce058471153d183c2170c2b04ce5811633940884db7802600146db53bba7761384427532b8b864caa9e7c6c323aa0f3a9e6c023002e0f1a996c6510612))))) (q (q (q (ReplayFast.packedGroup 6 0x7a43dc88a11d1a3a4c1c68bb50dea4f7429a88811d292ed602f81750376018472580ed1cc2061c92147b98dba10740dd805f02ea0f642798e27006e018472580ed1cc2061c5da8e428dbb06ec08383d9018e02ec01180170f7113ce06380bb0db905d60ba8067107105d60dd817503d20f7402f834107b2031c06280bb00c613cc6e590550e7a189c818907d055a34cc12f913508e913ce0dd803102ea01a402f834107b207f49a493a883fb33d49fe80c7018a02ec6998475226a0ab20bacbed0d86076c36281bb006207a41ef810707b2018c0308055105e05d47ff8fa920b624e4279818701da42dc223839103f936760c3832381da490a0fec1fd0d5d05d61ec93fd018e02ec67a84750d921c4402f83410376018429485390a6a1a4c1918f891f56062c0d7816702c23b440ba8f82864706ec36181db01da0c8c8008d3b832a490a191c323037507f60fe834697db1b0c0ed81e907ba06ec0308fa501da04947fd49398046005c218910d23fa0f0a3dcc46f23da0f0a1d2c23f0111098614d836e83d309840dd81e91ffa24e47f983a5273e098c6ae805f0f723c3a1d2c0611f1a03b40318feb00620f6402a8023002e3bd403f80d317da34ec3698089011608f420e8c9f1fca1cf40db86c50d5e46cc1d28111201212441e14d3b80c23e3407680631fd647cc6b58d43200d2fb677a80d300c23e3407680631fd6031406180bb003e057c7718155062a2fb4803819304e60b746b58de30de6085c1bf8fe5069a0d9c12682a897db007c96c493984c207a40318feb0943086441c435b8b7619fa0f8c0ed03e10c8e0768bec83e32fb43134175818602ec00f801702ea39bc04f41e9818a030c03081e9030e06140c48fa71f0a3ebc0f8837106460d820f8c1e9030e01840c58fbb1a3606ec02f87b9020e0f649ee9111127212840c0883283d30f6406380bb08ea09840dd80d90062041c05d80171c561c3c922806903e20d6c69d920d1066031405d8017004249a415681e91ca534ee922806300c234ec7cd8bad81da2eb269dc35b01b2017c3dc810707b2031c05d86270e7a34ec3de883308e2031405d9269087a0ab46ce4d3b802e00840f78d7c83e306ec08381f1030224e441941f184c206ec06c80310e1e491438686d107b2031c05d8d3b03e235d40454e539f7a407439e9028993f005c64f4e4f818a02ec69682a883e31a3c348805f0f7203140318f151e02189c0f88f0a9a77031406180bb00c6007c0af81671dc63c040aa8627065e0cc469d4e2b8a5209840dd80d9018a030c05d801f035e06cc0af816706ce0d6c771815512720cc41918f1b06d234ee1548f0a927306ec130835b02ce3c541ec893919ea3c841f08f2704ce3ca249ccce300be1ee488886930a724b221adc16102be030c05d801f002e028421e843506b624e46b281569273017c3dc83d91a763f7c3de83e11fc10d6e05d815f002e096404f426180be1ee40dd83d9018a02ec0308cb71d1e393c07689391d5639940c3924323e61c3c9ee835b01aa03747158e830f7a1284696826086b714a402f80611c9e061c65b87b9035e0d6c0b387bd1c55390e0b380d5011524e649c849100be125475083d9279924e62638107238a215249ac935099e24e21adc05f00c2393c0c380ed00c639dc06280c300aa390c0d7870f0e1a47cc37c84f31ad60b6474d837106b60c5419186eb1cb5390e02f81671c56030c05d805f003e005c0af81611d0e027a67cc16719f1339601b80d519c906ee1ec80c7017606ec23a4cfb88fe12b2670c0c7018a17b2440c05f1d1e113406380c50f060f5c2b185690bda3a623dec53909421a4a0ddc88109ae06ea250c0c7017610fc23841bb910206ec1ec805f0f7a390c26f859289374adc2f9433b84ce394a0f8cd2d1a6506ee44081bb0a1e0f6403181f10676415c7b384a120e10cee24d803503e201e444081bb0a1e0f6473593dd0a5214e47a7818b06763dbc6e686931faa036400b802102be0ce467081e920650cee29c8079003e005c19d8e031efe1a4c3de811709ca4fa219dc0d90a7214a403c80c500c23dec67d8f370d263e4c77c8d331ed20864670815f06753be667d80791a5a0dc47b48f351ee50cee05d8017013e3b140308f371df203640628d3306763da410c8ce11bc6058c7b983231e813e4e0308f371df233ec06c8079018a030c89a83311a663da410c87f31bc60b641ad8f729ef719bc03c801f002e430c9f54f4f9e9e3ff425090109e6b0b743f94ce199c201a2250c66f00c2007c00b811b09421644795c653098939ae1ec80c7018a02ec0108e6a9a6b08fc046449b83e23cac44083d92146099c865447d901219820f8c1bb07b2220479583dd1a6a07c422680c7017611d40ca84c70a52137c26b886d10aa19844018799093611f423d9243108b145c3b386f483e301e426380c70176018c030801f002e3e9468c8f351f323edc337886d08ea1984294853910063e2c3a180d90316045c420815f24e206bc422870f06664914349873d03e23e4a795c881003e005c8c393f927b93c3e9d78d2d86fa34b2782c1b703fd3be60318f6704da09cc7b48f731dab0dd49d74ea780c23a06314861d098939b62ec834525a936663a582d6990f18b431084c491430f7c1ed8e8c8d7b1af424b48818376204628792c8886719741bdd16f05a1) (ReplayFast.packedGroup 6 0x6746bb4e538b52453a728c28121f9393e20b841509020e5c2564e4d8ad2077a725c60909f539260a785089c8f136469b4e458102381271fc45d050a033a715c5690b0a219a6ffcdf31225224e12288930b6237fc3c986390b621fe26f9c1e1049124b60a78a34918f06f41054893912618e42d8892d0b8e254470480830b3d224e2d88e2b118e17242e589311be615043f087c50856224a715c5b100fe07841248e298e6a18e433f48c78b6222b42e388bb1be615043f087c50856220a395c2c305fd10ae0ee855a848b091421588c90b961caa215c8d1048a16c4041807f08561e343ea8df311aa1724395c8a5052e2212122c6890b62221412288d91c5223542e485c70e56229446888c90e5e07643e292610ac2231c4334e298ba638a471588a4918f0eac1d788c714b2232a122c24511091cae2d8807f1c89091671f85b10102020c03f86410b3e23542e485c7114a234446481d9048a1cbc39592790f8a1eac32d932b0ab6131c1d183af0c1213ec465922f119939162e488a511a207641224e3f8fc238b693c920e9c5716c4041807f048e1cac3ea859e9c5316c42e488d111aa37cc3ef87ed0be9389e0ec85c324c12b1e13d82108f532b1c000800d0f51388e0798019004e47141e34e21837a083a6f1c0db03bd36de31683029b1b0e341e94d7588b60a142d585e883bf36dc0ef4d1988ba33e60d1852699eb0ebc96246278c4e4b9c7e54c9f81ca0ac25f6d3330be913fe08184fe976b01041f89376948b0fbc9c44a43836e09cc0ff4a3781be363251ac4810a0d047e0ce811e90bb18bc1cc88338a9e00aa3dec64117691e160e2914884a7014c0f6859304a6095c33486928ecf040c281815c8dbb11649f645e781f6469a2f2c5c70aa210242d745398a72179452181dd148917960ea81d914a114e651a8a3d03c228da279c01d072e4e32250c0f305d604ca1f1c6530af90f362f280cd0bcd0e962ec869d104e1d443e682e10c1615aa19dc53f259e176492c42c18c3a1854311862922ee07f613d820c83e3475c0a141e981ca4e720ddc5c10ab106e6321853f26ca19720bac85d09964eec43640558ad24e3a011c0610046018c02a81e9037605d41ef8f9d07b2017c3b283dd1f6607f42508fa082eb018402f8765020e0f6472883db1c9a33d427981fd1c4239241e692c900c2017c64b8765222239149a481671c8e20cc11f83391079008e01193dc8257059c1d2402380aa05d40f481bb07b204ac1ee81b90d22008a0dcc1b9006214d429c852900c2017c3b280c701761a4c3de8cf51f163ed476980d9031635d467c41b980c24ff468c40238a6a0f6403080230372062c1338fbe837301840dc402380c20f6401181b984ce3e3a011c3dd07b2018401181b904ce3eda0dcc06109e6099c76b402381b21a3c018852900c2017c3b2806302ce33e40d78cf1083a1c3c11e924500d2393c64f80230432086c7c8402387ba0184011801724d63e7a095c06100be01540ba83d9067501561ec80c7017611d40dd83e303d20f7436e805501da05d41ec80c500c614a429c85350f0a061c06c812b20d607c416081b8825714a40dd83e303d20f7402a84c701da041c2268d3b23da1bd426f88550ece21b409585168f0b099c80643e3a7ba01541f184df10d90f8e02a84c70cc220243c281bb020e47b442a83e3075a218a405c47b092d1ee640587c30a651b7602a83d9018e02ec3dc852917da13ac98c86dc97db0f6402a8023002e4eca3dcc7b910b92ed6876869a927300dc67c4935836e4e6a450c10723d920be9518532902314040ab46bd8c2e184426246ab830e22822a4c5390d2514de16c927e8373061c07681b923e61c3c0d781b302ce0d9c6998f08858314a40c380d900f2031405d801709e606e48f991310e1e1b240d781b30e7a057c1b3809f056236c41329026837334ec6b58f788257198423d86bc80ab4f740dd812b03d20f7401883df01da041c0318055105e204429b91ed0a32215442c863708f6125c3cb87ab09ea13dc2238391031a490c37686f50df21abc3c183d70c8e15240dc860f1fda0b04375462782ce0584773453787b207a41ef83dd0376041c866893909e60abc0f481bb00620f7c062806320ea3cc4869909500fe0e4431386c30d564d24821435f80c2130c06380c323fa149a095c1bb02560d7c0f443cd80c2130c8e2850f0cce24d426484cd12990d7e1ed80ed07b2018402f84c30a1e0d7c6f185370a322fb4731818724861bb437a91f30da21e0c38783cd17692fb69fe84f319ea4f545f64de390ba199c267886c97db041c02f8e2302f220ca5dac3db07b2031c062806300be39d45da88650ad217b47544bb5818e02ec02f856307ae11c40038391083a390c75184351c510f3603084c307b60f64061805f0046005c05783cd10ca4f8c3298855098213240d7815f02c235dc1e38e58825706ec07681e9020e0f6402f8e67030e04ac1e6844710ca490c75693e30dda24e442a86d11d4a0ea401e88511c8610d4716412b80be06ec4178e6700c639e40ba812b05ba3a740c3806300be39e40768d431d0a09b4450c0dd238d04ae417818700be03b406280bb00aa228409580d501ba38b4742824f05592286031805f1cf209b41398e851daa3a72440c36f0a661f0c3b747b983760f640838e3e82eb017c0ba80631ce6)) (q (ReplayFast.packedGroup 6 0xb24165802aa2bf18e48af4feb882e3fac262522ba456110aa01c0e308e94ffe13c82349ca7394c31751b5822246d40d753fd872e10529fdc3fb27b94fe61fd8e788937126c33053f38a8e17742ce4b278b662c9a9f8c6c127b54fb632b872a9fab11e43068fd4a7d7075416753e987f6382295cd2b9241d4df623f937c9e17041c78553e18192068c8aa53dd90261eac3fc87dd267a18242d04fd59faa12b29eacf8d0e5d4f4e2e9859b0c061a729e6c10d1d594c3e31c86b50ff2454c35b82d30492021498753c383aa4312831c64520c54eee3d2876b06dd4ed633e802b059221729d9c1e1225527fe26789fea75f4e7c59e8c75275b07849cec64127394ea61cb8418a73f16fc2dd8b4099930a6c0f08cc8a73b483c87d88030c1639529cdc51124514e3e0d5852ea71b041c8e253258cfa4c92990c1e126414e0e0f081dd15394dfe0f092eaa6fb136c25353779672432c5e85375a2a64d629b7cbd1068a308a84ac1e121294d863249360a6db19542a7862ea6cb07840ee8aa4a6c30d149145143a2860cb267fc63319fd4d5e0f08a9aa5bf183496f534d820e4ed29a4c6331bd94c961618e6ea6431ad496fd1530f8a0b4c96f855ea63f07dc54a416d820e05b298ec481094e47f498cc39725ff01441e24cffa0c61ad43038cfea5ef0e8c08392eaa5db075457652eba2b235b2973c65310b94b7e1d18107095945ae383916aa5ab1204962c053009e12b28dbd171026a46da84ac63921294ade31d867d0586194431752a38c721e9285fd0bf2352482a94fc5c30f4949d60f08b12a4d74d54930d3210fa12a5e0f081dd152d49668949354a4a719f49bf520d83ba484a905c5dd0c8e1a6a903c47b21f947c615b93f6a3af076487d51cd8996453a7d0c1ab1f4146ae0f090428afb184430a857ca3270754570518785860d3c32883090f0a0bfa8b7c65106120bfa8b0c1d91559456698982d6a29f19048315149a76e3efa87ec63725d943be049931ea1db075416b50d38bba2e6a866c1ab1375432e0f090c5856e0b3a861c6371d5136666cc867ea1830cbc79850bf8a8e17742cd50b7a352166a84ad20b0cfd424619782c3069e0cb2593d0910b861704593509196821714627508f899642360868eaaa117008c46f507583562eaa838d31305a541b63e887d30e961e7c83682d2a0df132c755d2ff1d553e861a28fa0a0db183424e439f873e1552835c64325d541a609a8f24a0cf17040dc50638c7237b2826d207093d412e33e82c32509410e2a085b5208344a42ad50338a8216d49b750318ca618ba70ec67d1c3940a62298474a04f19342c2501f835628822c1c5830cb5407687284a709520e5c089802aa0272884808c4cf13f94036302869e92e706ac4b9500ba3f21ad2804c5bb0371401e1df908a9bcf1d643208de6a0030cd47984ffb8fc21f149aa4ff58c6618d45cc492580462492482c02312093fce01189209fdb18cc31c88d69fd7032c0994fe5804a009c11d80cd08351ace06480cb0d653f860cd83609c0b04d47024fdf8b763a827ecc027003a046a7eac10705a13f4e23380ce9f9318ec35186929bc316d46f04fbf8c920d1434e4fbd820e04d40bf4fbb8ca612ea7dbc6530b093ed626f864f09753ece31c92f69f631e7c3e84fafa4e23e268b7920e9c97392c2fe85ff0b424db427d4e4b902647343d58e4a9bd319042658de91f113eae7c98e2d9c5a209a7d4c19901f6055a755c65b10061d0c3cc8eaa9f4f183424c4fa5a63a19827d0c6b9262139063d286b51006454c720865c9f3f16ec7a64f9da2b212727cdd20709393e663ef8f958fda17ca7c9c64727593e4696785f5042a15aa7c7c64f09c212ea7c6d15305ad3e2e1ce80270c7619f432784c526f60b0c09945838b06200a7c4c47b26793e1601582cb1f07122c3174f7f88f637748ac84969ef7122c09791d29ef304344b14f738c5204bc0824f69825e3d9e24581049e9f00740f74f41854e09a279bcdf907093cc631d92529e5338148b08a5c9043208432d4f278ba61ef2790c5b324213c6e1a18cda9c7738ec873437b856e04341bd90e69e2b167c2e987dd10521a72682ce1921cd33fe8a982d099ef33fc67b86991a092e26319863717113c3e2ec92d49e17073c16b4f098f4a3c06401920e9df301648f84ef5821a25b2462c023118930fe26484cb187d3b8e2dd8ed78c824c12704c59f0b66382276ac29d24213b4e327862e9be337c42cf4ed18c6a3aa2756c1ab02d13aa62da8ea89d57126430682d09d5315048e64ea58c6e043490b4ea38b763202750d29f0cc13a7626589c29d3716ec2d98b969d3306ac4174e879cc63c3a678c0d519e104ae06e812a9273035449c4e8580fe4e0a741c0d9035d36ce0ca8db2885716ec2154cf58b6a33d269ac0391a6939e62e9934c9cef06449be4e758b6a4d5a737c63d26c139ae2d992749ccf113c96f4daf806e36ba407c05d101d201e01788069c8718cc87746dd833a1b72408c19d10210d7e8f6835e9c5700dc7214d6d8b6a4b126a4c34522cd2aee0d18aba9a7f038c9064d3d81f635b2648c0e319211fa606987e89a6302040418d3f1a7a197c69891931a92188c30d8e2a9ccb19ec33e815b004e19e40ac80cb0836066c0394e638cfa008433c91aa89ff067427f42c18ae20b0272dc4db2785396635193249aef) (q (ReplayFast.packedGroup 6 0x11ec199854121fe19249878b56a1a710e4a2f8635285e204c3d5867f0e961e9441294790666434c5ce8c712196144497a8bdd026a50c2869c439285e517ca3c863510261eac869813525ea287a869c43928f20ccca2f91430f0a434a67accf503c22e3a869c5410c6a204c3ea83330b3a173c196833d039a4fcca3e8511245218fc303930f0b0a434aa3ecfb718dd51e67e99473829e0ccc16594569fa7053c7e954698912153481851f18ba647c2a2fc5c30b6a2d128d4c5d3287646a42ce542f88723194a03d0f928e94af631583e29bdb170c31a92bd03c237b29bbcb9d21962f72995c5c30c6a2e3c8939376a6472e746198cc917b94bf63d592ca88fb1f3c23e51f18b8618d440987d528413fee7fd9420a30f19148f851559ada452624a82d6a1f3170c2da8b2ea1b7196c87c930298cf4bf424e4c29a8921d025eac7d30e52436a21cc43917aa31d459d85b91852461c5e98b910c720adc35a915327d62bb2614c43917aa31d46148c4928d2319c5c8863927d1396e0839440985310e45ea8c25128a30a45e98e5b18b611fc992937d200e0e6c0e694088fd74c8c3f54e5b88722f5463a8b3b0b7218dc3fc86b717222cec57681d521b930a65ea8439184a2cec14d8c75068a174c8a44bd59852461c21c947717262cf45ea82b703c2170c16787470d6e090c14b8aee985310e4a3b8c29167a2e4c0f085c328e52e5e2da829d17da4c0a5aac333004a501a55bc099030110e655b843914552a6e083915e88732adc54d91870d4a18eca3e84391cb62e5c5aa4e5b8d4a18ec72d936328f217325cbc6390f4a209450c8511185a50ec5e24b55971614445cb4ab795361a9431d8ab721ee51f431a91870d6a454ca2f4ab7887218d454d91870d4a18ec19990f7171a505c5858b5528fa19243fc92290f9e0cf48aa8b8726fa0e8c9958ab6a2ab204c3d592f5026a50bc8aa50f78b6a51d221cca9b0c9e461c352863b0666053c844848726c6148c292850b25c60b2c09990f7087205f29abc1dd26ad51f62d89252a8a304d40bd4b9796122e5c5a985d3287620a435d9451156551e631d864f1a1a11fc26d937d200e19c48e283b70b1a044c9da5179899245e2634caaf0c920764634544189b647129fcc5870bbd43de32784150982007426d9440979b013c5e64c698ba61a6c9139302953751a454d8b2728f251f4634947f27f22e5c5a0863915e6075414a90f6a8ff14446278b7d0c7250d63d28813104a1f542e9943c98d32c9c59a8c69171618e4a1a547d985e303c60f93fb0c722dba861c3fb218551e654d8b2728f251d44d486350cfe1cd4a3e89c0a8f7181427b5479964e51d44f94c2d8ba649ca54dca9b273e51a46168a1928f22e5c31c947ea8f351a454d867d273e28642e985110cce193c31d9273141e11fc26d937d238a04541db81cb281130b6327863b185e307c4888b6f0a22174c31c87a524e6209460b943b1f2611fc26d937d238a044c08a8bb7185a412c9da52738a2218dc3d28f3f104a49ca54dca9b28f218d49cf88130faa51eca3fc511273e1e944128f931a92204c3d5866728fe284c97a81351fa60b0c4e8547f8c9e18ec23f84db26fa47140898115076e4ed4517547b8a82174c2ce4a9b8c6a4e7ca34947b160a2cdc2a087f90f9e10ac54d4fa78d6a457c3cd8fa6a8f751e431a939f28d219fca3d8735171a51f60f090dca8f718d4a1a547993e651de9cf94758c6a15042e98f3e8cef138433b54738c6a19fca38c73521b951be3d2876b04c14e7e2d9939ea8db1f2ca35c3a30abd1b5e14e86d6a61f078498747e18fc250862a0859c8fc31f843ee91531052508416853d583c24f5412454698c760ccc0a794690c9e422424385230a164b8c20a82cb003a0e5c0bd937d023551a60a7863b0666193c84484870a1e142c333840725c6501404c817ca5c719f49719142a8cf07644bc481f83c2207c98146d78dae17e2a32d3330bf1518e3b682d0a8c30134a04542383f615aa7e9c3332846450a22fc45f1fa5511ea2392caa8bf26a486589d0a5f7053c97d545d875a481aa2dc1e1242551661fd83af10161e743ee8de09633305c5b48b190c6a46aa894c63520853ec61d7880b1f62158267ac637225233d2a2bc17b02fa012408d4e538cfa394aa2ac0cb08dd0e8624483a0a8a7116420b5451852e17d2a27c4890c5d513622984168ef746cc3bd544b85361fc2a24c7ab09ed511e3d7879b10152c3ea098b0ea88b01340bf54438ba63efaa20c11b02f548c6918832ca847006c012942285330a641478138a87f0a6c14b8acea87b1a6c301859ca877174c324869aa87319242e98a82a86f0d8c8aa54358536174c3f8543388b210529f8c5110ba64fc2a18cb4505860cb419e869f0c0e0b3c0ea8afaa57b4af45a7542f84f20e1289ec645227a202a09fc13f0dfa0052880d10125954fb61a793eca85b12dc3174ded8cfe1d2c16786071bd94bd623d92f4a857132c26689faa853174c9745427852e090aa12c5110f810e9632483a4a847046ca0754218c0e1a72a0fc29506d550765138a0109922852a0dc29b2421213e011884ea833008411680cea8235044a0454178a222e32a0ac6330f49504e2e986490f8150460628234a81f0ccc0bd51a5870a09e48d2540d8c663a82a05d4050659502619994050056501e0a59142a80b) (ReplayFast.packedGroup 6 0x1e943fc8c51104a1f749f98d4908fe31fc6378bd8827f04fc0dc8b93087231ea0dcc13f03720ad431681f71bc2131c25484a7020e0e8c1648d6d13450b2609f89ba83ef0b240fb813f03720b0c1d8813f13450ec62da9155212a2f0a164c567027e06e41618b0716a219144d041f7a3ae159a09fc1b90c5a10e40fb813f0592131c25484a7022a28cc4ff83b510d25012164c1b903ee0b241d882c3056a4e7c31a867f0e960b3c0f090f687630b2409f81f7037218b421c945f21fe2d12164c1f70c6a10e45ce8b0b0b863a8209fc1f703720b0c2b3813f09962e1c87c8bc7212a2cba09fc1b90586159c0fb86410c6a057c18a82c925ee473459b88bb11722cbc589847b0a22461c32d85430a8a200c40087990f5a43ac405849925ea45c41d8810b027d0b260dc856703ee190415a863502be0c5446a88d316162e1c2e192f7171a505c23d8661100620043cc87ad0e7647dc875849925ea150c2a283b122e203bc09fc18f027d07de0dc82c305960b2431082b50c5a4ddc55781f7167a131c26793c10952129c0838115074635b4727899a9adb07848388d6c967b2cf479341f7955e4ddc2a085b51bda132c80e864103ee2a6280ec5b5275937b6557937703720b0c15a8ded1e4f4b7c9714ded8b6a207a557d37703720b2c16486210c5a2abc8db8de1a3ae4dda557d377155e132c8778b02955f37849bb81b9056a2abc6f68b04955f150431a86411e4e2abc556847b27ed3faea298fea9bc34ddc0dc82c90c4218b4199814f2112142c29192f708fa04546f084c7278240726f0c14f0a160fdc6f052f7a8e606e2971c5410b6a190498f4de18c82378432d50ef8c8243ba6f0c8030fbe378296fc5b520c549ce2638a9b0951475e2da91a8a36f131c26793c10952129c4d981151c9f0ed4015492d925a51ca59ec5410b6a18d4990492d86660b0c16582c90c5a24b40a7850b0a4a503ca1b8115018a02fc0158407014605f223ec4ad02fe10dc72741b9887206e423e8b3d18f74ebc63d4b3d8372268c59e847f0b6a43fc23e514f8ca618bc419c54d10652cf623e81b9229e2cf40f085c3273a159a8a7d14f0a8216d42b3847d037219040fb91b7153a45562da863503c21ad48a987c522a946de0fb8adea29f11f42b385b5229d31be803904b26da00aa62bc63d066612040a792e30cae31ba23ec1b9172606e4583847d0c82268662b8ab08bbb0edc256447d837210e45ca41b98666177423e8b81037214444d486410c6a170c8db41b98bba268426584c7170211f419985b50a22475c5aa867d107a267c31e847f238a129c08a83a303724b9c4d351d78c8216d431a91b783c248a435a8819067a454c3d9832d059e04d48a6c60d09ed1f8608387e0a1ef418c58950dba1b6196a877cc571559436e40188010f5a43ac8db84f69e4f16d40ec90da9bdb14447934c578a8216d48eb4b81a1ee27024d0c5dd104318d47ef45838c82208223ec58306a62e0423f8c5708fa131c61684a71342287408383a326fd11f662b8583273e0d4c2ee847d275a2cda23ecc570b064e7c1a985dd0a824d5c23e855a98af160c1a989b88b0717741998ded0cae2e0431e847f25c6053c62b89a108fe07842c184c7185a129c97b8a1c8b0719042e1867d1cde14f40f0847f0b06196c083880328da12b262bc33308fe195c31e92e3029e26e25c0c5dd1fa62e0487786410b864734265914d18ad47362e191a98c6a3a828a6c54103ee2b725c0c635160a2e042e184cb1d414116942936d281137b62ee904518de37b44d0847f0b8643fa6f6cded21df2cdc59585b5239937b62e18ded212a132c5e05045937231be199814f229a42222eec4390cfa517c2b3863d0bba13b423f927318de424432b81eb028e072c7298235019a149c28890ef21fe2d1455281dd0ba6411287fc63521fd43be5ce91f1161931be199863d08fe517c31a851121de4b7c09a91a903c21ad440c87b318de13da8d4d45f168a46a458a52dfa8be18d419692e3067a18fc91450efa8be144487750ff83c243fc35a52738ace11fc2ee863d0872517c19986350cfa49cc32b92e3026a14444e186b51032454c3d984f70f0a072c194860d060e01847ea82d10732041ca308180a4e7159c23f85dd0872517c31a851124e61ad43d290ff104a078458e8d49162949ce5ba936116ad43fe3e2915305ae0b3c083860b28d612b2877cb9d21fe2d5a637c60925bd1f861d184ae8bbb10e431a85dd06a62e3c59c91ab18e117762b3863d08720ccc2ee847f0cae43bc97145dd887217740a7932b167117762b3847f0c7a10e4a2f8333065a48c4a0792e3067a4f840838653125a31bc5c78c710bba1f828a6c525246143be0a78a1e985b131c8e24b3f89b247122b3c439167e31dc5a18c63190216e431b8c2d0c5a0ad41618bd90c921e9441290d318d611ec9ee856724e5434e5ec8c8122ea143ca1d4c2d967e10e463b8c6319022d0c2dc90d3185a31aa869cb5512a60ccc0a7832d2286006c0149089090e4f84291850b253a43bc20a4b3f8872434c59f8b9503c244a463d47d9856e19243ec43538666053c8a18333029e00a419683532112121c291850b2832453420a537788724c3ea2f9474a353144487fc5412351434e21c89ab28f210e4a17945f0c6a19fc3a590d3056a0b0c9bb932b0c6a204c3d592f5026a)))) (q (q (ReplayFast.packedGroup 6 0x131c353853b0ace143c2308469066613bc1c282790b3237e22a2c5d30f8113be19e9400844304fc0da84c707624e7c2328b0f09de08846328b45173a2c4c6204221827e131c353853b1616159c2878465161e18d4199867d1f9210fc0be81811fe604d408381b906a20e141468545138226a40f08ad90e8e1f3c39393d1075a0f841108ae28a8b30dc8808c3889df04fc0da84c707621a9c29d8b0b273e159c287846508c211a4587833311a6151415a861909de494c4ff843f08f605f40c08b03026a041c1d68f9d09ed151609f8b0b06661514a03813513fe11ec58184f70f5e1f1473a48d3827e131c353853b0ace11842348b0f066619f47e4843f02fa06040a5811b002e23540dc43b1836a131c1d88a130c7a0b0c09f867d23da11fc32b8e6f022a129c9e088d3076e1e6a509d477135206d49cf947714262a649cf863528352a6631a8b7303c21ad4895915322910ec61d8939f133718d478448b9933e13344cd43b1a73e18d454c88b9163e2c741d88b14963f47c445c43b18ba60ec2589c1e125991d4e1d692588a8b0cb43a99142836b04fc199867d036a18f42a286a70d262c4c2e64b199f720b3a589c13f036a151426b8b0f8cfa04fc31e83330d4e1a4c21d8d369603130469384ba8a8b4e7c8d4854495b30b4416b82b724e928760a7850a8a8b28740da863d027e19f42a282c316aa47b423f86571cde045425393c107324ed43cdc1cb0aa91d4e010929c8a8b2b6450e81b5027e1d4c8f6847f1616041c25383a3117218d4580854525d61e6c1fd8ea896032e3c9f48b7e8ea722e431e813f0cfa1d4c5aa91ed08fe343408a84a7061e249497383cd0ba642ea3a9c62d094e1d4c80383b7124a501256cc13f066619f47e485cd036a10ec9be4a1d836a135c09f48b997ba30cc1a288b893430fdc2d0492d817e02f41b148d38cfa411245cd3231689207e18983028f372c7c594451d858614722ccc021046914765aa813f0d4e0ccc1a7838504f208d48d2851b8036046c0c0447d8a1e35220dac82103690d4e1a2836a836b0d4c23e945f0586186415a8635027e0ccc33e85990b9a1a4c353851b09de14742a2847b240e0ebc6298bbf0a8206d228ecb7f173a430c5c7451b827e1a9c161862d0666053c8ba850b0a3a146c20a817d286e007405f80a28b33517c16182b5027e2c2c27784650b3222e46384599a8be04fc5858ad889df517c31a8c65179231642a081b50ba618d43d29033104a13bca1d454598462ce45e8936f199111f609f83330cfa3f242e6813f066619f47e486a305962c2c26f847d0a8a14ec09a843f0a1e06040838a130b32287223ec13f05861a8c26f8b0b066619f47e485b105960ad42a284650a7604d421f850f0302041c23e879b103e26823cdc81f161d11f63cd88d308f624b423e48d3960a31a45a7479ba8262d3223ec47d16010d4e31a813f06a6234c5858b131632314c63883af10161e6c59386b496330d4c4698b13027e2c2c59386351632516459486b50f8a4c0c58fc1d915b52c6659c8cf5188d2c4e1a988d3027e31946228b0b18b218d49f44b0b8a324222469c13f066619f42e68fc886a7234c1a98a3291735174620435391720d4ca2f813f280e2b662328ad908f611f4581d1f116452b6661d83ad155f174c7fd49ff8ba6119461d8e750f963e5245cd45f027e3f4c45c930f18e2481c1d68465188122e660e8b3118ca174c45c8ae491a72d54199813f0cfa3f2435184df11a6151429d81470a3e11a421f81810236006c00b823511ab0d4479b48d3827e19f4199939f1f923f4c46a88d308ca10fc0c0810713fe2c84585920d154527fe31a941b13e5234e09f81eb0cfa0ccc15586a309be4e7c7e48465087e10ec29d817d0302143c09a810711a626864d0847b13fd26865828b1f26ae484a469c92d13422abc1d688d2955f3c8c81e48d391a62b62496c47b12592a66958813e93ff49ac24c83ad0f2e512458f49a196d6516c606492da4d612641d6879d0f2e1f3c3d5930309ee07845bb48d5827e137c46a8c1b165e0a6c15581eb15c6076481548d5963223545818a990ba607745cb48d58c6a410c8d5916091a7174c45cc1d9172d166623d913709ed159e199814727c110e632684388a8b0ccca2b447d875a49aa21cc6a309d2161c33843b18d823efa0dcc46908c2033a09fc13f144204fc51583b10c4218b40dc813f087211f42639011238a129c9e08115076a501223ed39f281a06e221cc3b1273e0b0c15a81b90c6604fc2b3843909964fc462a4439887211f4288847b0a89159ea3983b08a8b1904319865b1bd2200c40087df0e7643ac2cc943c87630ec49cf81b9027e19f42a2847f1cde0734a0684c72022129c1da83bd282115161d8939f037204fc23f89cd03ee26f223ecb8520c62f1221ccb350b722f2c8318b8a876306e409f83331fa60ec42dc8b2d166a132c23d86410a22436a1d8d40d0593132c50741f7856e49cc83141b9827e10e45a18b990c7216e40dc862d056a0b0c5ec81f718d61444a1c41f7827e10e42b38333029e45d4869850b0a4620949a6847c837306e409f843916862e6431c85b906a631ac2889434837304fc21c8b43173218e42dc8c3103720b0c5ec8649068a24b49cd8c6a837304fc21c8c3116862e6431c85b90ace18f44a9867d16aa315c635851127f6) (ReplayFast.packedGroup 6 0x473610d8068a3831b243d384d0a36f00bc03551ab817a032c23851a988a64ff28d2c4c72691458e00c9162a30f0afc18d5175833a05528b1c02707892c4e01480271625184e0c38613024545860db82009ab7039c6ad5155808a07ba8a4c3390b923f228a1c0e707e211d49c4846d08a6110a89bc1c50502082a7bbcf77042203fc0648132a25f010c08d45ef801a004c2f751259e1e0a749db5101872e50ca87fc4510a5943ee205850aa0c71a8c83146778c9e19da87cc4590825268e3168621097d1ede4d184cb133d145e28b81410df21eda87bc5bf275943be33c85c71e61436e600834917a5435e87284a68fb71f6c41450d38822141284cc48b09813e667cc859aa013449425d4fed886a488a6f1c26d1bc53f1e3248fc722cd3e461178223027d2f3e02b8bce9eef45dc1074ea7806203bc0b080d902823c8c0354e83889a4e4273ec281019d33862238391079d08de07781850281073611b8233039a16ba4a9c52b03163a0a4a7c0fb10211b9e01886e6929b0654091494987de039c29a8b4c928f16ac683494581c6114c21a80a1003a104a474c8e90ed524ce06d806c925f1c1c7564925a2c649c248dc64f1231243619f88d691fb0ccc19648ef87ee16ba474c75711ad17a606380c50b9217a2472c10d26212386833886291af0ae418d48cf8ad21ef231fc0d9035a491c035435f826a498a0fbc64f119e07dc46b864f0cae23bc15b892509b234341af8933020e254c2e0915e83ef233c32986570c3e2104011863f11da247c686892f129e17040fb463f8c3e195c4678841004618fc47088df056e239467d8107094e131c98b48e591c20e8c01190091239238632b80c70186136468692c906be149c083922f074641ac470906711d1233e46786530a8e239443292c90a1e215426585d90f792396327886c919f193c436864f1fda131c7ef88629167018c03088998c56187418145478a8e2262413c4e1259116763ef90d28a8f233c4a281dd0b76151c9ce894c8a8f008c48d854700c6199c32685870a1e3a9c2c0454799c224342a3894d128a008c48d859d128e191c2ec87cd1e1e0cf441388e51eee0cea413c06300c20c2417e47cd8a7e16ec412882710521f2c3e686bb1f21167603185870afd151e73e89470c86197440187df0e8617648498547119e29740ee89448a8f22cc47e8547045625222a3c5d90b66151c2ce5093852e16fc95c4e7d80c63edc3208063128a16ec02f853d0a9643ec4a485d32572086c10a8e7c921b243414e909300c615fc011891b128a16ec2c3894d2572174c86b8948a127243414e80bb018a0ac44a390932132162a86cc3070c5a130284cc29d2126199c28785d9210a19bc964509380c642648498569209d435e031854b1f6d0cee323833a825700dc09550638c9e418a6bfc09d1afd434e2da942099df16ac67750c78b6a4d5269ac0d71a693fd62e393449b5f03546d74c418c723fd2279c67d18810e761ce84f284a70f9c12950c38c664a026d2c1891b4942ee02c93f4889715a4225921904051c7e38f86c900d2001410050958c6a4a7a826c6372099420615382a5019d418e26f8670a08b010c03b5043853a442281ec10d24e11c0e38192709c33386432e502ba8c6303280ec51122cd3d060488f40a023011c8c44ffb9ca216127f9c12f27dd3f4e09784c09f3b04bc1814f95889213c41ff4f8396aa2e2a79bc62d239d3c9e06f80a29e471be43624f098af618ba754c33703013a86287853a9ceb0d0c4e24e698a0a142c6c4819d019d393e32a8580890b1204242815c9c5b44840cd817c97b32f640154ded830205f407a92a49bd300ac0a5940a9bc3195ca274d6d8a323c92688c2b918d533d6303869e99931a648174c7b8ca63e0a5f7c34317dd31c6345818098df068c1964c6b86860c6a634c31305fd14760a6851c98cb121c9af4c5984f208ca62bc0bd28a9314e0cd815c988f398c0be8181188203d491e805100e631161cb802a988300a4012867b02ba47040658c3ba46a01ca61cc39d08251ae635c82ce986f3a4c840821920b52e2631c8b8898670a1c1064c1b8c920b8a606c34306d92fbea0f876d14b92f76247814d17ba50cc2854bdd8a0a141c20a814d225d2f6e0a4850697b3044c0a5940e967b19545aa862e96072c0c59e4ba186862e825e5c03100d52f1e0c391c6962b2c5473493a720352eee0ea821c9767075452e4b9d8346130a5c9c0bf017a0d825c6c2eb09812e2e32b8f8296ab0b145aa48d580c6031446a4b87809a2f6a5bbc2eb0c5d2dce25a8b35896218ba58acb3516292dae86c90c70d32435a5aac2c700552d3622a846e93f727e426589fa864b016c1924b4586260d0259ecbef06922eea59bc3430d3e35ec18e4b35843608547394b2f9d2e420c593c21920bd2c8e32b848b058e18ba590d0e50056044c2544b1f85723e9218fc639063d2c5682493a71cfd2c4e16683988f5301743d44b0f80a2046a585cbe306922eca581c34506862eba56cc13123a503de07b80f90c5d2a66983920e942703d40be49ff8c5e03f426049a986863c3a46ac06101860d8417e48d38b7a19fa448c09102f91666067809126e5159e14e88908a3b123c28344ef8b7a4842234c29d0fe1118671693da87630d4468842218b9219e489a41b5836a131c1d88b0f0a3a06d41d88221027e)) (q (ReplayFast.packedGroup 6 0xfb4764545f94863acc75b80d903323ad404081a11d96019c75d827300b6060c385944fa8ba0d1a9f2c5bf25d1290e0338ebb05ba060c09480671d76032437991af1486085c10c944e9487019c75d82dd030603249f28a4301b6513e75c8ebd049b09346a9542181b23adaa0ec1cb0475505e2188470a373037475b457781b64732033d137283615dc0334ef9a8223b02033ceb300ce3ada5d3c3df1d89019e0338ecf038a517a033ce1f28b2019c019944f1d71019e033944901b2060c5d38069001246e25d3c05700ce060c06c9449174e47ac75a827703363b02033c0670aef3b34096c0bd2839019e0648e1f00ce4b841088eb928423acc75f82ed1df1019e7668e1f0ac615d42bb8ecf1d8a113c0338eb31d6e03646d18ec3226e030c6678ccd040e508417b812d25163ae2033cecd0aea3b3c762844f1c3e019c70f80bd0192082c0de8eb904363af41588e1f1d7e086c75e83751df33be475b40679d8a3b3c2b1818305b204a437a878307aa0f5c033800d002248fc13b9416a8bf032410685751d992e760cf8b9ca8bb1134762545b8dea1e0c1ea5459889e3b1277cd4491d9a387c06c8ec128b23b3c77c8ec4a8b315d49724ef9830609dc22790bb1df2515600683d728a3158c972544f9d9a387c06c80c9037a4b8476285630aea3b3c2278da3251a3b0aa24c2d9226d50f616c820aa82f505c760543b8e461e0c6c654398326016416e881b243e48fc926800f0409206e004800b1035458610b9160a86f3acc17c8ec0a86b04cc759543183163adaa17c05f01ca033aa15c31502be0552a11c18904de0d1a904c26d24123af2a10c2171d7e0bc475d528b87324a2aa0fc4b31d9150761f8807aa8370bc475f5419889e0f52a0bd13728230bb475f527fa4fe3ad23fdc21504323b3475c87fb1c3d503e2b4844f243649341e8801300a946a621891a8a8130ccc0c054079d6e061469e8eb4a7fb15a41c6844f07ad15ce8df88d68adf15cc2b753fb867202440c0476da83e1db49f549fba83a27eca1593f7899e28329facc1706862fea9f9d3f1176e0d245f453f1868a0d0c5d453e981b206b29f0c4cb16da132c0868a6c983b307453a810d16e91ede3db89aaa7bb2d548e753d382624f4632b84bea777267c4ad810d13254bc606992f0a5bf013431e839725bd4ee60ee8958a76f25e44c2810d12b14ebe65f849319254eb618991cea74f18ec1868dd2a73b471c85d939180220f3a9c1d03720be085c74b4e759cea271a813c54b204d4dfe4c4897f035625629bbc10102a92e861a28ba0a6df2aac54b8ad0a6db193c26d867080fb039403e536181ca01ea985c01b00520f1a95dc47f20613cee086915e8c4f189c79d50338c6a40ca882c5cb220940ae2df92ba9f830ae48154f39a6163ce2776ceed1f8205947a2535f83564eea9add21b19c13bbe0b28eeea6af11fc26b84c0901f058c0d74565901e159473b5355804e12348bac50b22ea14129a6c0950662172c0748268a5430ce495043b9a6b60ee4241922aa68b0cc4113802b02a6502a474c34311d230329a1c24f24414a1e94387e8a65726b44e4810d12bd395672a860b0ab9049e0768126960f2ac45c881d9160d33460298cd1078d4bb69c192ed16754c8e0ee8a40885f170421793430ac14c8630582cea63f18ec2c551c1a38201aa98bc63b0b254c3e8ea87a2a60f053c8484493892618ec4e1863d142a1254516899103ba44b2981cee3137918c60ee8630a54342041c246318b764e72249c4930c624a82249c4c7020e1a3c31e936b141e124c2658a21241e200c3d693030a1e146450c945109ed4c0e308861709754a8632085bb254131b66368ce0a5ef10d4071845308e1118e23180cea5eb06dc1368200a5d71b4471552e798da01ba971c52908e54b7e21b83c89b7310f46dc52598a7e3d3270cc5210a7531de2da925898c7191470c4c3f98c630fc63b4c3d899a4b7a61acc3d187e30d296fc4cf18b5118e28f8462a59b270c0f08a2ca53319541834a9983ba2a6284fc64b28453eb682f8fad05ba427a5ddd2991775394e1958d771ca547de285811f0a09447e8fb911e9973006c65c40a78092029a8d1d1a323894ae60ee939c9f073e0c0155021a8ca1582724c40b1c9131be0ce8c6e9ce3121c61c466d8cda4ee4738466d8cda086410b902c8cdb408410d904e85770aec16843778cda0dda40ac36904de205294fc67b0d254a0628893daa4eb059c01b80d50112171471551b581da061c8da4f2780823c9a935cc3b072e01ca89fc47f238a129c028913ea27b132c89e5223a3da135c8d1c051094d3b761a482bf06313b6e22e91a2973318dc31c89b6874f3b6c5cc8edc83cf08fc00980070e361b4438b8d3503ce16ec2a183a71e9943562ec86470f813b6e0b38edc9c9b059c0b08eda8d83113c726459b8b6643543ee859b27a617f436050d590521fe42fd869ca10740dc841821520bd1a6e28890eb0f5651ec34d50cf8c6e1e92839c6a309ca19c27a3d073219e15a486a4f439de23aea79dcec91e86058c7a84ef19e76058c7a34edd9de2058476e4b9982ca3f12588c1d503b22e6257ecafd16a607545884afd83ba076457e51cd8066473290cc03300d51c7e10c871e85e7084410682f322ed484e19b817ca41b072c119463f830e18fa903c3df1f01475e1e28027022d) (q (ReplayFast.packedGroup 6 0x8d40c78eb317161fec2b782de85070bcc75d8ec5031e3acc5c582db050a3b3c2b4943905050b6e8dc82da85e70a040fe8eb50206009c00c801f004a333c666820b041a3be459e4235803e019c0688718842700941c98ebb05e60a1ca1e83931d760bcc143818f1d66065476281fd1d6a040c0808b8b01d600946678ccd129a1bd43c18235247e020c0068ec707ae0ca42b192af042616b417d862e846b009411a42f387263aec012840105e646e475e827b046b08d42b1820c85e70bcc76280eb031e3acc200894d0dea1e0c1c98ebb032a07f475a81011716009491f800d07ae0a042b191cf04250bce76280eb031e3acc200894d0dea1e0c1c98ebb032a2e2c1799455247d0bce0fe8eb50206333c66691b91d7a09ec1798563046910061c98ebb05b2063c28781fd1d6a040c0128f2b041d0e4e0c78eb307260b742008ec08727143475e8ec507263b3c2b48279031e3acc0ca8b8b01d608d440d923e8803143475e827900ce0b642ca8ebe85ab0b5476043938a1a3af413f8393072b07f475a8027004a020c2008ec68727143475e827f07260e52286c18f1d6606545c580eb23723adc2cb8ecf238e00940418ec70a1a16ac66f4597a372063c75981951d8a2e2c2b2c5690ff60b7a286c1fd1d6a063c75980eb062a0ca476082dd129a165c6d5440188b616ac11d815308350e560c78eb31716065407591c685bf1e042f783d683fb100416f8ecf1d8a07f422389471d8d07f60fe8ec1072a007c033818f026a009c00c850d05b20d94a028f668a1b02040c78eb3031a143475e91b90c1d07f628681fd1d79143616f8ecf003e019c13f8bff08030b7c22b8ece83fb0e548dc81fd1d76063c75986e1031e3acc00f8067088a033c0738e1f1e6a3ada1cac40105bf07f475d818f1d660b7c1ca8ebd2372143416e828385063b021cac27905bf3b140fe8ebb0ad2063c75980eb003e019c1ca82df01a246e411a80cf1d7a0b7422a84531d823afc7658ec706ea326c2b242df9d8a113c0fe8ebb0ad2063c759818d010201645c592770dc646bc3c1892d1d7a1fec16f492d831e3acc0fe8ebb0a1a3afc16e8ec1072a019c2ca450d94623b121cacec5089e07f475d8569031e3acc0c68081171603ac16c923f046b3b140c78eb301d6007c03380d1019e11542298ecb1b663b1a0fec025072a08d48dc81fd1d7908d609a8395046a0094286892c846b3b140c78025089e3b3c144823504250e567668ae723723af485d839495cf3b342ba94491d8a3b3c518c44f125b063c7598081031a183e0758b8b247d16561ba83628adf061c75b450d85b2083a11ac2c71ecd063e0c7823508030a147674235831e08d416dc2791d7908d611a8ebb1d7e03f407f802505e23c2410742358ff646e411a8ecb08a20b6c02d80fb1d6a02045c5921f243649dc8d78ec50ad20b7e9d18054846b51648dc8019046a387c66c8ecc846b0b6c02d80fb1d6a02045c5921f1d8a08d4a0742db81f60b7c75a423587be507a0c7cec505b63b3c0c7801f00ce08d406780d124123aec07d8eb501022e2c2b4844f1d6e06143c093a485bf061475b418f803e019c11a80cf031e3b049048ebb0ff63af475f82ef06ea24b216dc2351d9a03fc07e8ccf199a15bc2f64235846a063c76092091d7603ec07f839308aa114c28682db05be0e56a108e1e85bf3ad42298ec708aa3b2c2788ecf1d6e037475e82df217615fa16fcebb1d8a15a457342db8ff63af416acd431d7d08d60c78ec1046a3afc1779406846b114c07d8eb501022e2c22292091d76016c09c86fd01d60094763823504760c5473b82da846b3b1c22280811716016c37182d50b2a08d427882db88aa3b2a11ac44508020e44762418fa4123aec02d80fb1d6a020407e8b8b004a0cf40c782db072608d4222845d08b61b8c7628ecb1d8e0b54278839105be100211ac2db01f60cf407f80fd004a333c6668395046a16a481843958bda0b6a1c9c01f00ce034492e42db803e019c76782db01a2033c22a86991d950b7e2ca823485b73b3c07d8eb5031e482475d805b01022e2c665939328b249dc90f91af24363b142b493fd1cce0f5c76183d900260e541c9820505be0b6c8088ebf0c1e387c40083df0cb63b24766866f14614e4e32980fb067a03fc07e8025199e3334317854b046b08ec9c98234a413506ca2f4f09999a333c329862f1df315c47664b8ba412518477c82c71e12333c66682771d9e16a45c55461a41209aca2fc02504153c26904826b004a082c9048f091d9e09dc77c4f0984d6009411d826b003e48240138019004a333c6669405091608342bc8f088f0b4e4c3c25209803e3aec13a8ecf00ce115c904424d84f20932a27c219126542ee1f89360948709fc92e47239d6e01be06c806a800f1c8c8ce87830d860f44003806e833f42ec1e7418381ce01ea033c0671d9904b61f880cb017a03241568d3308ea17548d5406780ce04b470f40679d8a290c760819b1d6a020475b80d903463b2c0cf8eb3252e019c75d81830192113469d832522623af4364873d049a3ae2521cecd00ce3aec0c180cb017a03241398a431d6606640d08eb51d963adc04080d928be3af4a31944f0e165182a27c0671d76016c0c1944ea8c70d9c699545f94863acc75b80d903423b2c7668183019602f41b4945f28c306cc294852b08ea) (ReplayFast.packedGroup 6 0x2a00fc0e1049e4b4a007c4350149002e04c8de88013171c6d440038006002475e82710725002607480708007000c76281951d660bec227844d016e3b3a001c00900163aec001941100e20bec70f918b1d72086c0fe4003832a3acc2b7800900163aec00781951d6601c406882fb1c3e015c8f58003006648fc75c82d90245003e038801f01023ad40e292d927f649f2005c00b032a3acc03880d105f6387c02b8ccb001e3af4033836701621b0c36486cb0e221cfc75b82a3030e4fa42df83470102485a058c00b00e2034417d8e1f00d206f400080b080cf002c00481951d66019c2b780b0837b06542b78eb28163003c75e81951d660bec1928e1e80cf0654759807101a20bec70f808101623ad429b91ba801f002c00481951d6601c406882fb1c3e3adc0c391bb1d7e0b641ba800f010249fa007c1951d6601c475b818701a20bec70f80570641002e03882fb0402387a004c07103fa002417d8e1f0016086c10c82131d7206f475d400b80e2034417d8e1f00ae06547598ec10326002c90f924d23e6019c75d82dd03fe003c651406780120bec70f806700663ae4091c1bd00e202fc1054067832a3acc760819305f6387c02b807101a247ac005c0091d8206547598071017e000400580671d7206fc10981230d8646740ff88c71d7507fe16e81fe842701c405f82fb1c3e08641058eba824701c406882fb00d2387a033c009032a3acc76082fb1c3e086c0338ebb05ba2222033d13700133b0403881fd0426020475a800905b20654759819305f6387c00f80671d6e0da409187550de6057c1bf823484270b640ca8eb3032601c406882fb1c3e015c1a3921f0e1647cc0ca8eb3032601c406882fb1c3e015c00f806701d23adc75e8a7706d2369475a942b27d1080610c81fd81d23af20efc4e10625065603880e91d8a3af40fe8ebb04da0bec70f8219032a1b0c8ea919d03be0fac100801307a5077e0ca86c31d7a07f475d826d05f6387c1ef8ec907d612cc0ef8eca832b007c033813305f6387c75e81fd1d76086403880d10176007c6678ccd0cae097c76584b709663b241ef821300da3ae401a819503864a2c761425f84da0bec70f8219089a50c403880d107d60b7a0fec01f00ce506c09941df889a475403880d105f6387c02b83d7001a50c41a3407180e23b120cac01f00ce04cc1758ebe80e301c405a825e80e3007c033807105b250d42b7825e80e30bec70f81fd2372065475d826d04320fac0388ecf03be0f747618ecd08963b1c200c45308010fae2b4839380e23b3a12fc1fd032a3aec13691b900e23b3c2278564816f02dc76541958502018c03391f51d8e3b140318067032a3b2c22a8e7c832b07f400f806700e23b3c0ca82710722111c04191b905f6387c02b921f24360f5c13891b905f6387c02b8dc30d86158c97091cd1d71065612f8195286907f675e83931d9a333c6668ec507d601c476784fd08e209e40fe44fd87ce3b0c1c682fb1c3e0f9c761803507b2113c1e887830d9a1c8a25ac4710baa11d2200c3e7282d0fae06682ad04a203341588ccf199a34b475f4393a8a20e4c75d439598da01b21c9c0711d9e15a47624365a2ee083217dc2d51d990bce138921e85b706f48aa4235846a055216ac3f103050a0e02383ea84bf06540cb9436846b0c546d5421380661c8a101c133096212d45bb40719d9a3afc14180711d9207c61f6826680e33b3476285630426039c70f81f11d7a115c12f8ebb043209b475b91b90b9e332c5d380711bc61b0c365945d233a1cfc11a8ecb04060d9c1b482d915763b02141c21308ae174212fc0bf0aea17b2109c1f11d7a084c22b8067050a20e40674235a7ca0a8a109c45700ce084c3fd8eba84270a249b341f19d9a115c6678ccd01d209fc0c781f108e207f675f80e91a6634b42e582ac83e315d475d90bb1c3e158c1ec83e71d8600d475f8d431d6e3b0403782730d8609348ce91611d71063e22b91128287062c96e412181d2290a05bceb71c3e04840a18ebd05aa02bc05b80631d763afc06280bb199a0b7427e8eb9055a097c743412180ce048413f871c8287063c05780b5003e019c0318ebb1d8a1fcc79a8219088e008c16c8ec11d8e01c455d86c906ce07f41b28711252e3ad418a81b30a5207c2090ceb71c3e3af40c780af016a111411a8ebb02423b041b4828305b2050c29485350c2606cc2f680030e1e15d49228ec5240e01ba0a1c2d91d6e387c0c780b5088a019c6678ccd0a4e084c32b84ed090e4a5c75a92d722ee1bb437c8143062a08ec2d48c6505d23afa141cecd0aea1fda090ceb71c3e08d475d818f02420a0c109c6dd04250a0e033818f252e3ad40f8831528220d92090c121088a019c29a81b9194e15ec76284471d8e39c42604235831e02bc05a80b700ce1fcc79a82d91d822aec1b28367062a08d494b8eb503e214a40d98ca70e22158c38f41f1816a346427681f1024908d600f81fd04273b1c2238ec483fb3aa4408418f85120a2c75d8f351d81007e033801f004e063c7598ec503fa3ad41098445089e11342238ecf1d963b1c28084130dba3adc0dc8465051209fc1458ebb1d7a3b040c18f351c3d084e75b828305b63b3c1ca82131d9608d40c78eb3171603ac5e342db84263b2c14181fd1d6a007c16d83fd1d790b6e76282f31d7615a41098ecb0506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc15f80f11a91282628c90d48e7b04142de833906620cd4345873c925f360425f47e98a1e41a239ec5bb0b661cf45de8a79181e2df4621810d1f424804624473d8e7a1fa42058e9b17ae2a34630810d1f42480463a47e9890e14142858d650a1e04d43f48b53178a295c5d4892f17a51fa66a488250e861d5c9318b6117f62394532473d890e305c66b8c2f17d22edc5b7810d21f604d48df9262820b121c19c8105038f136c5ad4105866a071c19881c911aa1a143478339141216e45268657090e1cf43f491c50726411c0158b5527ba0c0c08282091fc11fa61988339090e47dc504840b16fd1cf60e3833103921a1434783391412195c2438b4b208e4d4c58c852526ee43ec5bf41c9866a0c4a0e3c335061a28242de833506620ce45fb835d090e02945d187fd205e3fe40e38fa31b0203cc6938506838f34349ae8e8b06721a1411e80d9038e1b0c36281db0da204943f480eb1e26026c08b41c78aee1cf483d9053158e29cc0e381c920612e8e2488487238a12b4823843717452fde248848723ee142c2568d81087a2e8e1ae80a51ed63fe47d18f1301da33925bfc5bb0b6628aa526c657090e0b148bb8303208e2d2a504c3310b7a1a2c526936d141129ee2dd8a0494bf16b43174a09936a281450489d91532260a526c68b066a0cc419c85bd149a136426d8592949b121c8fe9201020e2d2c5ad8a7b149a297a5adc64f227e13025a5d1fd090e195c26080f31d85297e5b38faf17c1293652f8a4d16962d6c5bd83430356318a52fcfaf17e62e8c7d08a5e94f72dfc53d8bf718223f04625510983ee4f0286ac4871e4a360425e4925924a4f5a6ebc1cf1bad431e0b08c0ca1770d0c2c1509f94de043460b507992de3f060d58fc0a08f12cc6c08f2499032a344e08c751902423c630492f9a220434497875c98172d845fd8c0114ca423c605480f830a203a75cca311d7113f616384fc9d4f061475345ef806a17ba818c63d257516e62039354848716e41214fed8b7643527e3c18727d12f760128bdc9e830cdc7a04c478cfa311a1ffc44707fd3ec607481e49a4303a46904f678cf2452279ac0d3236d3cae2298fec928f116c4a3423782c208da787c3ef26b93c2623f92229df306648cd4db981c636e2129c1bf04a537a61998de89cd3121c7344ecf8c6e449a5eec01917b9311e3428c469d9b1a2c9004ecb8b823ec23ecc6390fb137ce2e18df29d93170c9ea4c658cf63192422c84506453b1e0df81ee9d8b013c8b4480f81aa203a761c117023201449174e01809a0e5c21b83c49b6f066c94e437386e60de434945ab850a16ac700461f8c3e36da760c115022620ca4b9c97313e53afe1d784cb223d3af631986b526921f1430193509d7706ac44044a189b6128444f4eb99d6a04fa3a7c74f0f8d3ade92a938e9d6b172c9294eb38bb21faa463c289118d3ac62c3932e89cf139c9204e878b9e118273ecd77098139de2de85f29ceb191c738c5d90f9a3e4a733c4e50951343e35383371a1e0b7270fc339013a378e6f682689b67194c23f84ba9b4b16fc76b4d438be20daa68cc5cb1c39336629f909e990716fc35a471ba55a303238bc5bf284d156e0868168857b156c9898b7683cf174c2ec8c8283cb115c23a4109842a06dc02d823f007201fc38d81e70da21c5c35781f91a6a079415e85bd0212457a66bc5bb14dd333e734840f019e33362928bda8acb0a5c2b2454f8a96153c11d4aaf8b762aba665c5af19470a142f647eb8fd617ca64dc5d9046932660288cd697ff46a46b24bc7898203cc5804ba78ed647723edc5d91e1e1f6c2b54b8b80a232625bbc2b905a52cd60ee915908552c661808303050e0d92573c29d26bd2aee26d916c94ef14fc1f54a438c6e448a250c47f238a129c02883c5004e0e6c1cb84bb098206848d38133094201cc7374a318b8e494a4a6c64526091c96392876b043a0dac0fa93c4925b07742dd86370ff21ad489687cf22a612549ac842a911307743fd481b8bb218dc9744815890e46523fdc6390ff219fc3e7874b2642156a3f9c2b924e51d3e3b88c0c81e33f1c412882d0e861d5c3b880f124e10b8e3248345056e18e43d2867f2452457c3a7876b0ebe144417180f1981a03c463547a3899e19823c3c5d3269d1e068c286a08eab0fb42364753830e06ba391c2f30aaa45449bc471f85722c6238cc5b50ea51bce8b886e7904a0c6e3ab87ad229a0c6a17dc45905f51b8e4b88a11021a26fa370d227218d184e3539362815f13443d1878723aa1c3c1e780b5015e06ba307c44d0a560f3c98784d08bdf0f844a9924700dd175607786e68ba3147c261459781ea055a2cac049014115ee2e393d8847300a41198239050a17922b7c045231115962df85d917da389a29bc6392211143683c9047042e3ac227ed091069e03ec225d2e5060d0fae1d781ba87270efc25643818a960c9689b858486430ce40bd42fb872e106a179c027003a045a175c45323610b7e0ce815c85bb1a9c19b8382858318ec32886a5265a45b48b7830107020b0459a425f8b9611c211ac5bb0a7e17cc9998558842703a488b4201a24e4f0a0ffcff5076e07f6118802a837b171c2e5813e813f038c04f4195866619f4091c63d0d2502de315861d05fd02c606e82f2814b39d41a2834913a901c60b3881480cf0cdc1c2400b8666) (ReplayFast.packedGroup 6 0x2e242dc46d797121ad48a98c5d172a301481e8a8a82d303c476b411f823e03c432091a502d114be9eb8d7b1a2105a619883391b024e8208fc331067214bc08f850f026a025419a80f1047a05a2303c343102648a491d860718d505a63c091fd098e05540b486d716e905a60b48b9514a64e3c0d5874e82d30d0c31c816882ab301488d8a6916c606ac0aa478197121e9435a8813103220948a9923b0e0e1e04602911b14d22d8c9e68bfc8f031c0c38cc34319ea31aa381cc1d24e22dd236bc639102648ec4fa8d1113cd180606a808c8a5f121c19c83311b0213121f5ccbd24c50d7e19f918682d332f446b409586720cc404a864f090e35b428c84df125d02561988339012a1b5c07883350a5e05a45ac8a4916ba2d7c86781ab0ed60dbc14e8aa882d30cd4198833901e20254297896106be18e419c83310dae03c440c87c30cfe1c243b8833517c62fe40d5864f090e1a3c3429339174a04645268f4b02d218048af8135098e0ad497985070c5e16b44e3435f8d161b5c29789610c720fac5f08be70cfe1fe4381874b0d762f7c9fc835f0bb239da1f5c52f12c218e43fc8f3b0f9e182c38c8bf307d6300238cc6390cfe1dc40d593c712f914be345852e8c034e3c3f48eac8a5f1b5c297895d0e321804867876b219a3032300cb83068606ac6068bab0ed61da42fd86010eae43ac34f87e918d51c665b38b6d16d218dc3fc87cf0e062d949fc8b6f14ee2dc2381d0cf0f7e18dc1d484c9209a14cc0b393408a5f14bc36bc487038d14be15c86390a5e3cec36b452f8f0225a204ac64f01e20ce419883350d1602549b6867120c6131c29787030e321e0615c8f3b0c6e4c2433f915f0ee2258c9b58c0d03ba4dfa38cd0cf0ed625744dd86a113611c0e4db86390daf19fc3b8896913d62834350c1ab181914be4ed89af0c6e29347d341558c724c9a082c62b1631025619a8331067203c4082852f012a137c26d866f208e193c2438d5b02aa143c2624155820a2e6436b858d0c9e121c34786850e06055435083f70a0a142c8ba852526ee4a24317857104262c52381c9df13120d0c3c08a248d431c0c5cc86d702aa1a84573881a8e0726cc4de89b722f226ea36bc9ef13d227ac38c89f282ab26144c0898f0e32262a04ac4df09b6100c327848706720cc43478685232a43ec292937702aa00646768ff5012a11d2297c64f090e24e487d84870c9e435449c92f307ee2824287852f138225cc7688ab30e061b5a4b9c97316dd14be31c852f285230bc4448ad48a5f18e4350881b139614bc5738c74939716e4576452f8c7214ba3c0c29d0ba61e0240dca3d14ca2a3414e85d306861e02350c6a1103625ce2a085d31f31206e51f8a671512077415c834312e61ae2350c6390d42206c0d5888917560d0c564481b91122bba350c5411036222456183430ba642dc350481b8c7216e60d587448a5f0a74790435f97d6306481e8a70820b193c243868b09c2177c504835f13960fdc082850f125e3c92082d3f91a1a041429785b914aa2bdc40d8ae294ab174c85f903315e1272e243850b1273360426045b98c720a743f885d90ba631e49af8a908a5f2704297829d156a206c556452f8ba61e042fa83430fda433c5ae4105a7f204145558b711cea2dba082cd0d27f218e4409867f21d61d2c082888926d649c45f4410595a6482c56a40f186720cc434585bd01e2195c2dc81050bbe29ec1af8b7e820b0414486435f890e43ec6c083ed09810416347833506620ce408280f10a5e14642928939090e1a144e590fb06bd272e32b89ca927324e41af4a518b7628b24e5cd8126ee0c4c58c49c78cae1a3c3429433171a4dea2dcc90d0a5e148c28c8105090e16e45bf4939890e152c87d937718c924362de8a7a908b163433945b986720cc42dc840b22ea00641e394031fe91d4614e8eba8e7b379c688452f81e20ce419881050b7a0cd42974703972229440d58b6e8a5f121c2828f251b024f4429784df16fe102c2dd8bf5181e4dac5be9079189114be263852f081616ec9b58c5118863aac5be452f898e3a6c2dd936b0b663a8c7558c6086bf16ec2d98c8081e31cf4082833906620cd4539870306860cd419883390b7a041439e8a7306be1c0c1ae9047098e14bc07885291ada359426f8135061e046446b8fa31ed61d640c3893924f23c4c3308845086a2efa078c52f06be1c0c19a83310672041439e8a73090e13b43a881ab121a235c09a85070a1e03c44af490d86721c0c4af88458eae1dac3af882d1a863efa3a8c2b909da272c078850f03163c9409a890d0eb21d7c8a98751105a0b4460d8fbf08a22112297c33506620ce4082873d14e60d7c15c8703098e121c276836d0ed61dbc3a187570f860b4446b81351ada141c287852f138e04340788a54938f03c45e1435f86be26b238dc71b0cc10d7e19a83310672041439e8a73098e0d7c39e89c709be270a4e3c9bb0672257439e870303560cd41988339020a29cc19f835d06163fe2381c3350e0626c21afc6490692160c32d850f10063c943ab835e8e070cd456389c68ab71c0c2ad4ac78672041408c833506621cf4539835d06160d247b58a799ef227aa539c9d514e626bc52689c513be3e844b04a7386ba131c26f830f14e62d1c5d28baf149a3aaa539c9af023229341a28f6a949b258408689da81e3)) (q (ReplayFast.packedGroup 6 0xafc0e482b912de0ce49dc8fa4857f0afc0e481ab0e350afe0e480eb012a0ce450b896d02761cf20e4c331039218cc7ef89e083930cc419c8107098e471407581c9149a2d720e4c4cb14c604345af40f186620ce40788961066a0cc419c80f113aa0b6408380eb0a0e277c8e281ab098e029468240f18c8a18cc0758339066a03c40e493e11fbe4d2415f810d16dd0afe19c833519ad072604a8335067203c4083863306620afc7ef81c914dd0afe19a8633098e471429787a5057716ec60b41c98c8a196c401875705b207240529186839304ec4f640f188fa14ba075c33901d60e6c3ac81c901e20aec1a582be8a5f200c861434b898e0d2c23ec75721c50afe08391ed02a90aee0e4839b01e20afc34580eb098e1d6404a8339057611f416887412476438a23ecb8f14a604ec931875f105a3a846a442bb83920e6c078868b01d6131c15d434b8d16209475093d68577191432e88010a7643ac28793d681e30724198868b01d6131c3ac839b01e20aec29d850f068a500218cc51f0a750aee5b193110e8214ec875847c81e30cc41cd80eb0eb2072419c810723da0aec1a280f10a1e500215dcb63057629a20e4c0eb0d16131c29d839b03920cc419c809501d61d6418c8baf0a1e5004907880306622d1c31c87a50b764fc218cc34301e2143c1a58319124a296c5e8813b0de6344218cc3430696041c8f6831886972d3c523834b16ad0c6618c810d0f022f240b0852e86330ae41a18a5b27ae20943ab83188f0304345e0813b11d11d660e4833525611c0e1f083db1c791bce3ae875f0f6620b480684f68daf0a748ee45218a424f4a303c29d1481072619c839b03921b5c379860702aa1c0c287874f86865002381c0eb01e3131c078460783920e6c19c809501d61b5c263868b1d421c0c31c8925143e29444ba813b0c0d1c0e1a189c312ba0d2c4dc46f39e1247b408b80f30cae4d5a36bc0eb098e0ce42358339012a1a2c07584c70a76143c0e4839b06862e6436b8979137a16ec82146d78dae25a44b7892d12b11b5e5cc86d71432261c4968a0a8daf0ae409d860718d616ec3ac936b23791abe1a1829d224a477437189bf0d3f4c6c3b541c9866226bc0e480eb098e0ce4235833112fa276c49689e08c4f18ac7b944bd8b7616f45fa41c9839203ac263868b1c3203ac26383390d1e1a1425e8f0923da045c7f9869e897b0ce4198809502b204642838f3d06620ce44b0850702323d2c0b1825900050e6e3428335066212f4313839b0dae1a3c19c809501d6131c23591ed020e3c2411e82d10e821d2c91d880d0de61c0c3578a748e073e2416846f3a41e446a36bc2b5056e0ae47378b9e8d5f308c09d88d716061a7e591811687371a7c2a984bd01d6131c30e93c11a6e0e6c8f68f09005603cc9f7469f8d3e12f419c872323d91a7e25e80eb098e34dc29e8627066a0cc41d191ed0a96041c34f8be9185e0ae42d9915e8d3f18e47cf4627866a0ce407584c7097a11ac5ba8ed70b762dba300c5bb111112f607584c7097a03c22adc13b021a156a2dcc5e31b5112f604a833906620cd428789ed13d6258c4ea847b027613dc3d79153207a26c21fcc13b185249c21a5c13b0de50c3e79b82870c3d05a65aa8168857704345fe41698cae478c9ee412581a63372075c529012a0ce4198823d02d212f478491ed1a6e045c08380eb01e603d41878d411f0e016420f910d22fe36e42878fe31cbe3b9c7e5808301b200bc09281870dda47cc368870f0c0206cc21186070cfe26bc4ee874b07f20aec357430f897a0ce40b4834b066a0c3a28ac47f26190c3e69b8db923da3c2408b80f308fe2d6c9ab8657061e3c6227aca0b021a26e225ec4bd0a420d2c0b484f48a0f29344d744f58662025419c815902320964313434b867225740b4809506720cc419a868b069512f634581690a75107e23f84bc869725ac4b089630696107c235c47f16b5107e31c896908f614ec28785070f321eb43d2846b101613d44b2841f08ca259a283c76b23ba0a744ac446b92d21e6440583ad12dd0d2e4b189751d4242ea0b4c09506720cc426f84d702d20d2c23585070c82196c40189610eae3c6a283ca8502aa2a041718a6888d7294c52486412692196c1a1880d23021dc42f891dc869705a426f84d7012a0ce4198834b137226bc4e1813b0c820d0c32d88030eae0c721a5c34b02aa0434526873d0276282a1a5c34b142a38bc4ed434b9d56287c4f39301057204ec3cb923b18d50b8e9d5930082d3135c26f8095066a0ce4198823d136227d44b18b890c8227b442489eb13aa04ec23d810d0932448c3cb87a121d61eac91d87090e9613ec27b846b11ae45cc7058b770a2a0d2c211803901aa07ca078c68b0a7502560b48339012a1a2c19880f1023e35b46c08519066a121c8e9811906ba0c3c5818f6b02ab28544ba810d1385047e26b920081e30cd41988339012a03c408f86571dae289c581835d05c6141c4fa907502a9141e529907516e90b8e1878dc482ab29a41718a5a823f047c04a8335066203c40b485b913ea055424389e70fe6270a0aac4870a0e143c04a833506620ce4078823d02aa0d0c36b85fb0c721a7c5ca8eb714a51b5e51387a50f7e4e3c4ba45b9890e141c04a8335067203c411e8b890d6a454c2dc8703223516e6198833901e2025428786d712ea) (q (ReplayFast.packedGroup 6 0x2a3a0e3ca8f0c721ad43e28a93153614fc23f90e1095903ae0b780f1067212440aa80f1067205bc04a81a7066229a415e92710e861dac30391dc812b03ac078816f144e03c40b7833113ce05bc0788095143e069c19f82bc82df0af40d3833906621a2c11e81c7057e0d7c1b7816f13b6069c15e82bf06be0cfc1b7416f8356156c086847b0356193c31c84330e921d2c383879f0cfe05bc980849d098e1324212867125e2046416a8e308867043416b897d03ba27821b7c2bd06620ce40ad81c712b21abc4b0435f812a069c171c9870c02286215fc09501d60ce4198815b057a069c50b81c7057e300c5318bf9021a2b0c600853f16690afe15f8a870c0228ea15fca0d027613d481e42bd834e056c07880eb06720cc419a82bf17ce29b46158c27038e30540868c250a7e0af456742bf812a0cd419c81a702b603c419882bf184629ac6108be5038e304c0868c1f159a14fc15ec1dd0b760af215fc33501e227d419a8339057e071c4f542bf866a0ce40d38331057e2754219813b0ab640f429592fd0e810afe19a83310672069c4ea8f7905c5069e19a89b10662056c07582bf034e25e218dc9b3137613244db41a7853a069a0d4c6351915069e4d789bb137e06ac1b7876921d626a20adc0f101d602540ad81a7172a2e3c28880f102b60cc40d38b630d4202545c7813b066a2dd40758b95035606a418d929083532d8c1a18b74834f0cd4078815b047a069c88d86a1012a308c09d81a90b7630c215dd15b228106a619a823d063e446a0d3c6a1012a03c40ad8a1f0662279c09d80eb0576289a0adc6a101d6025419c83350d161ae41af81a702b606a42978107021a510423e84f798b6180456f447d866a0ce407586a10d720d7c0d3868b02b602540d4833f82760aee0d588e88353194c09d82b927f20cfc93887410e921eac383917303522b3c3008c248353131c295915f259613dc23c82bb227e443c25f415b834e0d7c35086b906720cd40ad81a9067f041c086944113d506a6171851513d5056e35c86a1034e0d7c29786a106be03ac083810d28822834083944106be1a8408686b9034e04ec04a8339066206ac19f815b1391069e1af86a101d60cc419a823d0c4e069c4ef81ab0c723a6423e85bb1589069e5f388f311ea18e45f485bb0c02206441792e924221f0c0d381a904e243fc8cc462786be0cc419a862717d2180455f462786be03ac19886271586180460046278d160d7c35086b927f20ce41988685035618e43138ac50b7614443a24627898e18e414e93c724221dbc2dd85b30f862fc460484c90a962fec2989031227e143c4d1435f86620cd41af8b5915522d8414e846b8c6a16ec908435f8d164fe44d98335067203ac35086b9137a0d7c235873d0c6a16ec3d286268e7b18d455885bb0e370d0c821446b898e2db4264846b16d10d7e09d835f16da071c5b483ad0a22511a1afc35f0a2b136c89f851486bf18d41af8b8308f60eb49e4435f8ea225e20adc15b1f963f143378fcc867f0cfc8b2835e8d73025419a89ed01d6025435089b9142e261c0d58a190662277415c81dd06861ae2350c095067225ac075833912da1a2c198833901e2257435093f914d22a3c2dd932326111a8619c80f10d4225d2379c2791a651a8619c86a112d20ce40e3c47f038d1a8624886f30d421efc3cc880b260225941d6936a8d431a84379c4c912c91a86288852c88fb0a7444044339472335c4448a6e874f191421940f1874e03c47d7847c8c4f1dac350452f827649c427ac7412476344223ec3a7066203ac23e80f1099e16ec60044cf8c66390223ec33108fa03c41d3833901d613d426784cb0cb22b043188c0a899f0ce41988eab099e298227ac47d06620e9c078833520de2f8a23ec33506622754198833912c211f4267c1ab0f72198223ec4c706620ce4267847f094e0e8c8e2805113ae045c68680f313b22784833930d13c50e9e15f80eb012a0cd40788331135e26e44dd89b102763ab4383876f0d410e6e2659300857f0ce44ae425989b204620e4d17f2285056e0ad810308f903c607882bf012a0ce412c81c909ea293a12cc2bf01e226da0e4c0eb057e26ec0e48659066a3a741cd89b081e303ac04a82bf039203c40838335238a131c12c8b51169e0e6c5a4425986620ce404a8107057e11fc12c83a708fb05640ce8ad8874f11fc2568b3f118a0e8c34283a70a5e27021d3c47f072612b41db8b550696189c737434b96aa00ac2a98e6e84b30cd41988339012a03ac08381c9057e11fc25691c5098e2cfc1a58259078a0064026815b074e11f45bc839b16f511f623e89bc874f196419c833514960c4c1d34259866a0afc0838b3f238a131c12c834a8a5f26f43198c7686972d945b3847d16dd096619c82bf12ba041c23f84ad04b20cc404a8339004e056c34786570d0a0e641a581c888fb170475e434b820e0e9c17383431de50afe15f81c901d60ce419a834b09224f84086909f1472077458f434b857e0cd41a589ef020e4714263882086970cd415f8c170b764ae456542bf8392041c04a834b167e0afc086847d063e04ec62a92b915b911f615f810706962cfc2dd9368857f0afc08384c7238a072404a833908fa132c3a7851114f911f60e480eb067228ec54c8a868737144485d434b820e196407582bf098e47144fd42bf8672) (ReplayFast.packedGroup 6 0x271e329847f09b22c0240dc67b10350bee03982fb0989024e0498180856709741594973890e25ca4d1c6a7023d25ce32985091a7a13124b6cc6118ea423c546450b82a2142c284862d18dd142e0a8850a92d73d0c7268eef1f85259632984d908fe2f1c59f4963804e122458049619aee130a49cc339029605ea497cdb904d1238647091fc8247172c091492d914238ea40dc487103524962668a0e81ff03fc18049218096013c0c0491d891624722f5c6a7220503e607c8b0e86e30dc466041e58bd6079248fc12f060d247632b8fd2923725c40d58a229233043452142c98592288248ac3b50e4924462e087a4920b3cdc1b248f388fe1312476c487199923a6014823291c312048fb44ab88fe12aa46fc4d91b6512ae26c84aa91bb18f433d84810c5d06c60d891fe91ab468c01548c58c7a159c3d048b3809209a223bc6410a2211da446cf0909ae0f1469b434b8cf20d2a297c12f0a5d0d5e1ab80ce910f122440d4881862242e2436c5d31ced1b9e1a4901d0a2204ec373486989ae34da432c33910c702740be485d869243ac91d91670a1e461c09a8a3487d704ec1f548598d4e019a416ca011dc627f22f1c82d055d17862f085e3019d21565d08bb117420d245ef4785858606840ce8785060d214631a8f4c909f2f54713444188824df2424d31d25f5210e58983c49083070c9464017802e38fa297c0170a5d145600b85148697005c1a5483d802e3b120b4c01702d120e600b8ec09067005c667482f802e36da416c0171a1d209e00b88329037005c8a7400b802e002a405c01723e91fce00b928a8243005c0904463802e118a3f4c01725411ee600b93448f43005c59e4797802e3e123c0c01721ad1d6600b90808ea3005c6f4474f802e39a239ec01717b11cee00b8c448763005c1d84725802e2c820dcc01703711c7600b8b548b33005c2cc445f802e117a36fc017280919de00b93b48ccf005c42e465b802e37e2318c0172539181600b8dbc8bd3005c67443fd802e0ff22c1c0170e39033e00b80ce8057005c0154567802e43922abc3af13ed151e35a9153262213a6083926889c7346451881b48377172c80040c7875e031c301860524c206ea246c54b1ff50e9e19b90ee874b0cd41c443878b760c7a173c0170666053c97d841128150ac6024839283ff005c0ff83bf1fe90aa622e83868543005c24690d3005507f619991d883db005c1e290fb02a607f20efc62f018b005c36f40bb8b921a4a02fc3b7094d005e02f80bb09be4b2428780171cb20c244278843107210e432488651ce2218a05dc05f0cce143c413884e80c70e341d9405f80be20e2030c1fb0749017e431886d0c622102011cf631c6e085c7ac402189d245b200bc839018a02ec031805f002e008403082b1004619b412b81ec80470a84427883903be161c4328023067a4492011c1df1072213c150829d0b0e031405d80610562218c031805f004617a42e488690ba62e5c82882171d11018642782a105ce0cf41d380238542218c011884f1072077c06280bb00c6018402f8017004220f415481ed052a076433690190cde19942c390d927610b9e15088630046213c41c81df018a02ec031806100be005c01084e3107a0aa40f6829503b219b480c90250cca161c43293b1259e0b9c3e5872489c70a8442783a78c76398c04a88270a1e4444333436386663df2150c313004505e60bd8d3f02f10a4e3e58743264210aa0fbc2b7074d05d619c809d0b9609a2063c5c11d7d008e4278023018e21b442a817509c6343469b93e310a20e8c470886482eb031c42a884f09b24422063c841109e0f6401181df054207dc2a3886d02ea031c28786410cb620048758292818f18dc03080c7098a210c23c84870c8a0adc8738859100644f43d2873b0aae218a150c4dd05410a4e03180610b06352419e82928543018c030886d2592143ca00833d068a0a4e17e8842818f018c030861f23a5030e2528b0e8047018c03080230c3e22cc95b88d48047031c06181df004624742dd82931f7e20a435d85670be90a4e03185cf0bb2174c48f90271241031e84580c38cee161c06280c70bda02ec15880c311da221c2ec88dd2109030e0ef86770b0e03140618363018e17b405d82b107b20d14031805f20f6428484d8e8b20a60a7414982a10d8119de33b80c501860d8c011873d11bd077e06280bb002e008444682b103de077c031805f16291cf603180611f59077e3a7873d03be241239ec06125924fbc28793bd0e7a246a3a7c90509ba241403092c927de143c39e89190d464fe444689151cea244239ec73d1f56245239ec0631d0e3eda35cc05128891abe0f390c88d4316bc142920c8c4f3b3c168860d1f35181e9768b068b733ce4776816702c23b6223ec09504d1067e23e8128801b4e74006819e8b3701fc0418ee48ab7174c2cd452f8cae13049f786250c5a14566f08f82891b123c246802a89eb2a9414d8ad688fb113ca2d44339a6603340e344258b72332a1b7c2371e460af21afc639021a3662055c0e91a3a115c25a80aa867f02f4065847485ab011c1e442bf8b1242e215ec03101b201a20e3c0e908e9069e04e85cb245505be0b78c510b8a2d0a0b7c5c30b822ca20adc1dd0e3d03c62de881281d7102c004409586720cc4078815b034e05bc04a8a69057203ac54081c70b76)))) (q (q (ReplayFast.packedGroup 6 0xb6c8c182fe97d74ca44224a9f853a0a6c54f4be992ee0a6c4bf4be789120e842628be588b2149a5e8c3391bc52c8638e802b0a2a39945f14ae58cae1c74590802a957319ec0dd47c18a1e1f02520c65717a11f6e32387da81ff03fc31748cf82323e048689077119e1b8a48ccab9148224645724be3858e3da25f0c40b22e92ace31c8ab297bf162c81649118c6a24425eecf3709812f662e189f08c1343f43048850858319f416049059382077448247818c5a0b1416391a309521e0408b4aa3957e11b2482c9c103c22a8a17ec6510c76241417e4bd793060ebc4c24bb1976225dc0ee899297ab43ec8ca8d81033a4ddc1804bd1858e3e72160c2c3069e0cbc1604bc9a6f610625e1c6890d220e225e0c4d90dc21e0235cc1150d7212b2370c115077a12b21ddc3bb01323fd234ec5d30dc21a7239ed0070e792efe02f8725077e045425745598b7615625d8c1e128cd27c60f0863513e12ebe2e193b297570b0c51f4b618cf22d825d2c655167e136408a88390b02081c3c04ba384520a825d0c54f255e393a05dc67901752c7e04b8b1e94d344a44e04915869e1caa3c0c9150f010f1e1e38a69156d2df693486f316f91026204802a973f05d41128d328a3b0ccc50e862905510a8628e82a093e31ad49ba89f0972f47241c14b95822a2ada5c7c14f171d2e465bb883c971f3f64587922a96fb05d40df8c8495db0cdc2a9855100161d44576805103012bb62a985510b8e002c2d68442943b102c50e450b8b8e16bc7c88aec855319e4205857b1c92053c28582a8968f2d1c9074b7b8b262de61888dd296ef00a47a74b7188fe391c26c91a3076a2db611887508bcf4b0c2f3817a91c3102c4704b67890218f419785c71a1a465487d8aeb02a6445c07181fe96cb44dc7db455d874615720f6c5dd090247a41c981ec91df4a04477933c96c7200c40687430eae1dc451d45958b2a201256ac86915aa39ba124c1d904912d862a587a096bb176466c49f78c6627dc3018f4c96b717242134ae983c2021c77d49c9940a283c1d489fc8aaf27242ab4aad8952468c8eb84a6890718ec556405f8906017a56ec68315b91a8633c86a081572ba4055415b8b76056a283c15f0a0d2d669dd85c326d52d560c080f518a52d46266908c95df243476b41958d4e06541a78aee969f18f41104b4b817e32541c24b49a6d64eec5a3d09510052cf66c38da7042e330a591c337253d2c860978b18884f39dc21388ef8b9e23ba082c6290c46041258fc11503012c761a792029617195ca1691ce92731c9401584a5127120ce112883291cb043463388e4960f26e44d783eb12b90396072826895ff4a1c0924afb833a033a57bc6570c5e130417780728b2b165405f823a95d71a9c94f41df8cf2077a27acaeb09e92b069108ac095df094442c4aeb853a2baa576c405019d0ace0e18d4c8097012c1594aeb852e2c72573d37f20052b8e2df85bb153d2b7e38a942e95bb45fc2214adb8b7e512a501d0b5140642aa56bccb90732155256ac53d21c12b4e11c802a959f16ec2df8b16959b152c1f14ac98c6a4962563c0c511b9275e95789d693eb16fc2dd8b4292eb27d44ba455793f2155c4fe4ac58b7e16ec4d24a7d94fa14ea554d3f3075a2aa2560c69108860cfc073880a957f40a42214ab18a320a82556c4891da52aae61a8c3d187d1abe2c486ae95532c2c1a18345174908ce2e382330b5d289e2de85bb18a127d651381ab13e92a9633c8c8893e318d482046ef9a7a1bbc196491b923627c254dc6210c5a46b254cc6471d65293e3778a4f19f21312207c40f1b112a5e7408886952716fc2de85bb16492a4613485c928392a3e2c98730951b1c540e34a8b83ce42f2544c653104e1612542c185030e1cdc8d08764950314ec0748a7d88aa11c253dcb01004e402253bcfeb004e1062528ca5115f529d63298bc694e719e42a5888692e307ec4b8488798f6221c0154a71a70a332a537c6790a9640c2536ce33042a38d245cc8b9135529ae01383c684670a14119496b83f625aa534c051078d299e83f907d07ba39fa531ca4f067e463423a457f83ca15fa530c28b24b5296e018802f000506ce06c81b294ab4f7c74b4a5381d2357a3f5c5d30fd5294656d83fb15d5293e06692368feb1fd42fc4a4d98660c0a2acc6370ff21f3c1d685590c1243f2525c47f167e193c5e34a4797fe21a251fd285104e1e8251ec17504f2507251dcd11218e49c24efc633241e49e44ef86b493ef197493c89f6893b182424e45338b7a39dc299852d0bf243fc138818b23a127ce9c48e7293a328e44e88a390c8a27cc32e83539002203487587711f7e0d4c2f88ed6947316cc76b4a3583ba4312512c5b30f49288e1f68592940328040a79456900b20141344a17a6d63d2a4a6d39f1299285610c8ff094132a5c9b781d915fd280e9ae83dd1d2d1e16866895c89cf25bc80f89ee8773139c1dc435986b21e12063c4cb018d224619a88908947137c902441f89ae107a07cc4a301f128060138bdc8b3702042cd45dd89061772160c309058127de31a86b493db015c8f547978cfa1e5a1cec0270739128632784a08a2f064428b4833890e20ca4f4c48723ed1b0606e942284eb09d436049df8b7616cc5eb49a1934235fa4eec01d0136014491549d799be15fa4e5c051079127261d683ab1405) (ReplayFast.packedGroup 6 0x326420e8e2b1ec9151650681ab12d1145631a924e89fb340c6808692896f07545f741d9852e0764427437f813a3fd4233840b0cf615ec11486290c56185430e822521f60dfc3f98a90893b38140bf448f89d238ba233c14d091e43ea211c5c9067209a404b8ba287fb174c2d98f3e836306c403943d5950a1de21bfc3fd0a090d3633e86b322f9080e63f820317350c1631c85370cfe0a343a592691e1605d2169d269020e49c43a0923b19b50a661a1809d05321dac3a1875724e23ef446b4299a3ba0a344318175026a375a144c6370c4d09062d986490a221512117c64906924e6a102c2d320da1d242af879f0939080e3008af883af18e479f860b22bd074606c8cb2832f2734a098a2a82df2c0c77193f2821315d414492e080ab140487c40138daa108c224808301aa36bc0d681d1053243d2003cc9b137900162278569000e0154009800525ce0f42047cd0b07aa42b42b490548013023c161800925ca08ac848834f05820c5433c82d90b1607ac57785c70212361c81b903b1a5a2f7c7f380dd1b560dfc3898657060e05bc7d48487232a2d9c28784b3181a233a0b7d03b1fce06241b3928e8213002416192e5069e0c1432b9091011e08ac0f58aef0b8e0b04004858b02de184c20e82c325ca0d3c18a867906ce0b6448a8d2d021241948278fef1b561d8c3b092450da234d478380b30aee39ea084c63305b2065c8438c250212467478f86c3016615dc74f419781f60b6413981d7069a065c0c490171fee12dc259821503be468c608901483af06dc0f582d90ec61d8492686d11e0a0814612866d03ae190c7fb80b31e2203540468241260905be197800925ca08bc115834f05b21a1c6f28da7150209cc0b78763249a3c146128b3d15be36fa0b7c34f1bca0c541b382d9069a06246b3408f801208ac160808f0b1603e60f58bf71b0d023e161800925ca4fb4115834f058219e432b84fd060e04c404780f90b8e16943178e6f040612dc157816e81f342441a7832f04620b0c00492e50cae0c1c0478fa909fa4fb416086790c2634b407c85ad1cde145449084671e560602233d12f0b1619b44c840f98012184c047822f01f205462f685ae81f342441a782c300124b9432b83071f5208ac1608aed02de2dc4236408f869e0b0c00492e50cae0c1c27e822b05824c1c6328487018a16b42c581eb0a0a12cc8d18ec302aa2fdc7b0400984560d3c197846700121a343438da9150217840748384801319e4115854b0012119c0a8823115de171c32a82c30c5e4244197888715de023c7d48d770986131c04ccac52819023e55b809901f2110a004c2c102a2119c2a5865504620b0c11590910cf2002434486870d4e18bc04780f90b2e05c4221816f0acf04542b345979cde0462047d091058619e42a5865500121a1c31784670d1236a4160815104560d3c0478fa91aee0c1c2ba8e6f13ea07ac23c81550986131c48c85a71ec1023e84882c30cf2152c34384670d1236a4118832f028e17840c0808f0a29142e00f818080130cbc1a7909104562a0423381510a96195411882c3058219e40048fa902ae165c87483070032009c31788c50d1a05546d485751a0100261a7822b045e00246a9885880130cbc1a7822b1502119c28580090242019a285c2c102a2152c161822b0cf239bc0b74467845e08ac1a7832f08ce0ab41c283f702a2152c32a9091026a0b0c11582c10cf21a1c353862f08f2142c3db920f10061eb427d89ab1b4a2cca4d5c4fb1dae40c42df8b59160a41bc59547b78a9619e48188155143e13ec3d791531356270c87689908a17424416186790a961a9c1158467128e054416081470a1639bc3538aef02df05bc5c48a5113221edc2d3881094a305bc5c489910b4e20445a18b3116523b2c59c4811852e43d22d3ca5116224d945864467928e169c0a8854b0caa08bc161822b21220d3c19782c10cf202f406088110d0e1a9c317937b0dba30e48748b6d08ce2e544fd84eb0b262daa408c0c1017a251c848834f065e0b043498ad102ae204401385270372104a568c0e900cd204605e8597102218f49078b4919ed204631e815519ed05462a58655058642441a782c10cf24c1c46e815302a2102c4a388110a0618bc5778155023233da0a8c4872122054432a82c30a9608bc1a7832f0cf2141431786870b060e12540c6f10709294657a8b1116851f165778a508e5f2a0442c4295852e07ec5dd93c284870a54121471783ba1c5c39791530f8a4fac363c60b0855090e0ea82430d8e2eca54fca9f15a20a5c58d4a3b8ee21d2c3af8a3a984f01740418447243d309613682151e09284e5098180941328249b78b6f03aa2c6a611c4c10986121c89c4c21965a464c5c24c1f80a601344024bab8cfa2eaa60ec63d200e2d8260dce911d2a13c472b49a18b6a18d455787f907461f744d04a1d8a3a0ccc33d85c7143a392430b911098330d740394c158c723662609c095038e09a22b6c53f0ad930362638c0d1dc60b22608c98509962622606c519055d12e625b84b90385302e40188010f5a43ac4774c0583b6475422693911a75266614b829d133125c6066921c92bf25c44af4a6b803229aa601d37b08252ffe05f8d1697fb3dbc71c83dd1ed92fe69c48a13942644ba2f6c4570bd92fde96689aa97eb415c226905c97e717643714bf1a23a)) (q (ReplayFast.packedGroup 6 0x4747f44191a0aa05961cb910d086247f416a411d80fe113402e802f1eca02340c580d502ce32cc0d7826b0e1e202c8f9819906463e5a079c02f1eca00dc03f844d00ba14a4077819102ca3fa406a880f19e232cc386823d04d61be40a086eb09da0c54474910a80c700bc7b280ef089a145c276910d20aa00ee741877b195500be01d802f00c621a408c408f806a01ba01dd0570076416c8bf8e7307be45fc739802f1b723bfc0288f350d861b240ed87a7011e124408e80f301ea16947cb408f8076416c031852909a100ee0318253005f00ec82a802f1dfe3fa40b88fd1030a018c0af8529011e39cc01a80d9035e1c3c92280b5a66e01aa047c02f1dfe0124031808d20ae351c01d90551e1e416c0178eff1fd205c47e8818502ee01240af8063011a028c96d85291b22364c82480dd035e1c3c90d8e8320ba096c888403b805e3bfc7f481711fa206140bb804902be018c01d808ba2fe39ca01dd0570a5236446c980d9035e1c3c922803b203648642bb83df2092416c6488548807709545c3402f805e3f440b98fe9011e39cc01d905500c636446c9808b20b612941f2854908760f02045c0d302be14a4046905707be3cd43648711035e254c0c4905d20a61154417402f9fd2023c739802f01a600ec82a808500c6057c294808d026a203c0be870f0e1a1a2c92286d11e6a022c1ec841d171629f2047c03b22fe415201dc64300c600ec82d808f1f2e3c3c1d1815f0a5239cc7f487530e1e491499b8f34811f00ec82d806302be14a404684b320ba1f8c7398fe9031606bc3879245034a3cd201dc08d051e3e5c01d82f51fa2018c29483e11e6a1b24388880f1fd100ee1478f970746057c0318529011a36446c981731fd2415c1ed803b083a108482c87e31ce617bc79a905d0d861b24888850123aa1c44a2681af0b4602d4047403b807602342f082f58fc639ca147c2f50efe0a3c82b42f582be018c29487110ea63fa2147c38d07b60f4c1e78ce10ac6113c82c8d7520c1018e04684d507b2018c82a828f0b4e057c2d5841d086a3bfc01d85e11ce61f8c82b8f970d82022c36986cf23e6301464682f520b91b062d5828f086a3bfc321c0d51fd1178679a80d31a5516ae2d5828e8abf09ac067428fa0b2018c82a84d507b2417c1f890571ce600d467087830d9a01bc7f4406389aa0f641f283e91ce6415c0318f970abe41641478ce11dfe1dfc6dc913102e216922afce7320ae416c2af85aa80c7018c02880f3023500468ea81db079e004492144d59fd213542d3c0630231135626a808d1e1e39cc06c86c11fa2190c2d386c30ee6445c2368f2b20ba416482b841d1f29169e2d3905509aa3c3c73980350bc201aa321c5a720aa13547878e73006a057c32146c18b4e415426a8f0f1ce600d40af81710c873bfc321808b0da649142f08f348c87023420e842118ae2ffc40590588c4f2fd468545e18b4e4cda26ac06309aa27ec82d44d589aa023488b44d58cb2023426a90451ce5135682e905b0b4e415401a83e11fd214ac26a806e8b4f17842d3455f887a10c477f855f20b117860318a6a8b4f2c3c031c06308da169c72345ab811a16aa2d3c063011a169c2d5c45308e5169e2d383d900c6023482b84a520b6124482c85ab20ba115423945ab8722183c7f444d3a61e134a2d3c46d00c7018c82b4597847e2bfa031c0631a6e018c82d843d08623bfc82c917f0b2d16966468fd08b2f157c7394063883a124425290551e1e39cc0318fe88abf0f7c147c391088e4f3c79a4063a66e036401a806b20ae1b143ba806284a7135c08c41a581e6030c99a412b80ba415a092c1671a463672068d01120a902360688d911b2603a407180e720923bfc739802f011a15dc0358125203612e45938c3704a64cda046c1a520c2039c7398fe901c63bfc074904901a21b0c36286d1051e157c25c905b02563d942cb83d91ce6015c017807f266e2fd425280510d82414c046901b1a6a07e420e815f02c6451496c8fd0811b0f0420e92b5047a02322cbce730972416c0178535266e014482f8755083a34d4046901b047a4ad22afc59720b612e61ef9056851f03a482480e31dfe039c73981a520c21b14368828f0972363c2de92e889734bc469a823d0b56406a147d059028731b482b412b8d921c4436286d10d86015c6c78167025636bc93a81af035a406c11e828f0b56208c0a1905885eb1b747e841a581ce39cc0718eff005e03440d2933700d6415c22784b920ba03a4824827101ce39cc02b80e31dfe01fc7f480d10d860bd41a381851fa112e67f4818b01c63bfc0738e7308a203a482481a500ae3a1492293371e6a39ca17ac6c50da21b0c0d2905501d2412413880e71ce6015c0718eff005e01fc7f480d105ea1b041a39053030e3e5c07d84b90842416428083291df112e6045815f25b10bd62279056834b03a4824827101ce39cc02b80e31dfe00bc03f8fe901a236446c99057089e157c82d83df00de1b0c36286cb0d820d1c368873f20a6062c0c2818720ba3f447cb82f5203607e411f81a5162a0a8a17ac0fb1a4e195c17a84b90fe5157e7f4855f0b2f062c0c3905d09663e5a2afd057089e03a482482710b9e039c739805701c63bfc017807f01a24acc36889ed07ca039c73980e31dfe3fa40749049164e2c54029855f004e2a242c6455f878a) (q (ReplayFast.packedGroup 6 0x22c82d807520ae13b41c88fa91df2023c0e88c270a52486c1eb85630b2219a475c846c811f023413580cf08ae418413b832920a5022e06c8057002a416401b84490316020c046852b0222157c0e84075a0ae45fc0348fd100ea005482c803122fe39cc06c805707b2015401b84490316020c0e892b30a5237ec1ff841d08d901d607d8199005e023413580cf08ae418413882772092414c69992d9066e142a034ce7301b200bc7b2805700aa005482c80370892062c04184f106de08dc37e807502721c2c13581ad06ce018e1488d33209100c6045801520b200bc7b2803101b2050c0354055805e3d940af81671b723bfa01bc01520b200dc2239056806f015482d80370972018c739404187b6415a01bc03720c20284829818900aa416c82e801520b2020c0178f65011a018c739803101b201bc04786c50d9209bc36887112092005c020819d1dfe3f4412781610baa2e1c82a4063806e4184050905320ba02346c88d9301a604ac031826f2092005c096905e80c700dc83080a120a6062400a905901064acc36883470e1602bc020c189005e3d940b38daf034a06b411e904906ce348201bc0a120a6062400a9059010600bc7b28277008241540318eff006e0354034808b011f015c047406980aa416c03484b91ce501a61ec804101a1018e02a905b00c612e403440638142414c13b8189002a4164041802f1eca018c739805700620364047d19700dd018e020905520ba02346c88d9308aa2e1c6dc843d07d20ce412f911108dd0106095801520b2020c02a905b0142414c0c48277011e39cc0178f650082018c77f80d508424bac9594041802a4164041805520b60284829818904ee023c739804101a70354057ceff176a417a020c01520b2020c0c48277011e39cc1c7802f1eca125401e921f1b861ddc38583b3083a108477f8041146e057c0d292db2091023e02b83e101b2465c04740a1a0ba02340d184550c61015682e8055011a1154657405981aa03644f98efe80ab415c00a9059005e3d941ec84b319c201647cb401580aa3bfc7f4802f1eca059c0799055007a00540a0841d1ab639cc99b85e080d339cc031c3d92711015621a805480b344cc6ce40559fd2050400a404b9a761bd43c18d0a802b005477f80630082023402584350141012e02a905d20b6415c0178f6500963f4407780151dfe057c01d805920a9018e02a905d00963f4400a8eff20b602347398453086a415c1ef806902be4b8c0314069805e3d946dc8aef20aa12542698e8280ab015400a84351dfd01560178f6500aa415422c804b1fa2005477f905b00d2007402084131ce613b41f08ea71fd101a602a9055002a3bfc04680a102be3fa40178f6520b6012c7e880ef19561ba406981a104a5015600a80591dfd012e00a8eff07ee023421a805520ba01a40af8a371ce6012c06c8fe880d301a4281808d002a3bfc02a905d086a416c0578bdb146e36e47f48e730bde4152057c08d1016023400a8eff00aa417421a845320b60fdc7f480af082a047473980d9009504761128f26815f14ac0178f6507160e5c82a9057092a0f6c0574069811a005477f805520ba10d4229905b005e3d949c3841320aa415c1c58fe9092a0f6c3074055886a14040ce805505d6009c00e815d0456028a00ad05b005e3d9404280371fd203540b3806920ba04747e88501221a415424a80151f2e46d429486dc802b140400a894e823b3fa4034905d005e3d940b3905b04a6068406986e90321034e387827e80d30fdc034802f1eca416c06a818b02ce14ac0d781650e1e415490d8e8320ad01a673980d30097416482d8e73011a114c0258473005e3d94018841d086a10c477f905507c217840b38fe88097416c0178f651ce6012c2328431095e41541f0849513f1012e294905b005e3d947398031009601a436487a701e64a6c82a40f3811a100482f404b9ce602340928401165e4e0c02590571dfe04740798fd0824b14a482d802f1eca00c482a83e1092a4702088c02f1eca00c422990591b3e415a087cc6d00d5016602c802f238a10dc1cb804d0791016697b804d086e0e5c26c83c8802b502477c4013830e00bc7b280ed00b2059c06a8037010602346c78d9d024a1bb48f991310a521b448d9870f1c560444087841d0842124482a804707d20f0c5a6838b20ba004c00a414188a602340a08e7307de11c20a0c14120ae00bc7b2806501b205e436186c923aa1c440c2815f02ce3bfc4a28db90a02415499b8626830b114c04684730a5214d40d7818b20b905e606c802f1eca00c4229808d00d60f642384141a0ae00bc7b28fd101de05840c281791ce600c406c828b0e1e1c3492286f900d6050412d93368517415c0bc8e7301b200bc7b280311fa206140b08453011a06bc294846f07b20f9403590550d8649148ea81db04fe32346858f9703422fd20bccfd108a600bc04683ef129211bc82e80f31dfe01040bc80a0832300bc7b2816101de416c1478cab032239ca13fc08d08a609fc32d904884ff0614046880b04fe418482b81850102017422780b084ff09fc1459049034a414a147c02f1eca03642ea9055221a415c27683df1d4d094e0c2802f1eca03bc7cb82531ce603645d685d50df641540a0825b89da4432129c02f1f2e3d94077917f20aa32ac66a86e4834b03746ab411d8a52) (ReplayFast.packedGroup 6 0x320c0ea8f8c82832d44034413b8b7a1aec3c987cf26a20eac29e842682732e94185412d88fe2f02095c6390a8d049631c85bf1031047e08f85c303c20a6c1258639224e0b5c0b3946e823f170c714411d93322fa207bc5bb03ba41c42b040af98022d7c3008ac2815b0eac2e081dd1f7228d2052ccc30143380c1ee8df4811f0c4c526408d82aa01f6771936a805f18e4003c0ad005e001c4de402f811a26f477189c3136e00bc4da83af0b7a326c4df93f9023a1a9403e408d805e11b44de8ee31386137c4de8ee313861a8c4db802f136a0ebc64d89bf155e270431d85bd173225e408e89af0e3626c48b689ad011a0a5c4c985c9066a3d9c94f895d07d626e2046c02f136a2e64277408b8f820aba017cb99015a022c04689bd0b7625e423289bb005e26c403e80a11372144473a89bf0b0e2b342e78adb025502365c089bc811726f4056808b06361a8c72c89b30c7626dc5cc85bb075a023418489ad011e270433c85c7074e470c8608b06811f19248f8869d13260d2468c89ae811726dc4de808b0ab226ca045c9bd0b7602b44bc8b8108ca26ec01789b1053a02844dc85110fe900be27086a522da4fe44d689bf0c9207ec2ec8e750a7e1f343ed8511015e26e2003c02f137621a404583a30872001c4df402f805e26e423f84db0a223fb44df808f0952044c05289c70b0e2e92047c02f137214447f689bf0b7618d426d895d011e26c48b689ad0dce26bc197811d136a090487789c0811f14a404740a5811626ec9be83a3155e2704236847f09b6468c254811326fa00bc4dc85111fda26fc327863b00be04b41d38c1d0cee0292045c47f09b6193c31d86a31cce39644348f0909420e8c02f8007155e26fc4e086790a962d8407b830b074e045a017c02f0116047c4dd402f89b647f431d864f0cf648bc1d18007137e00bc55789c10a9603dc761847f23460cf417389af024a0d0c25086a51361022e26d91fd0c76193c33d922f0746001c4df802f155e27042a580f71d8604b4424812d0b7618d426d864f0c7626bc09c867b245e47f401792ff01162c4a09cc5bb0c6a04e2017c47f0cf648bc8d183a3000e26fc4b2802f0f0228fa09cc9b9135e136c045822f1359022e8b6808a825b16ec31a847f09b618ec02f84a723460e8c0038aaf137e27045378b610dbe26b44d7812d045e26e2096c5bb1dc6270c31d8a99137e193426d8125890248bc1d18aaf1382152c2e388e108162efc11486a0823f3b8c4e186a3023d02364d8808d08d504764bc89bd023a26c414e85c10bf224443f6411d883a0474352812512f226f41d58aaf138204b41158040825b0eac2e09021052e04ae1158992824b4fe44d9411d95de270a088ccd924ae4f9a087c10d051103ee84e909b07be3a2a079ccc9206903be57e8aa7152a078455e404197620102075c05f11a9034e26d87fe81a34e2450940cf88f6302a05ac5b30ba6126a03ec9b100fa26ba057c0b5019e26b41a280af1361033e2058009058626c424392f30cae02840a981ff05622b1a05ac33d135e0d0c1a489b1135a121c32b9195016a143c4e193db0b9e03ac7c989be816b0e9c1848bd4815f171c33c90c1015b4c0c4e140a1a386121c87d8135232a143c050875d10561dbc38c89af0a3a08ac3c28261132502868e18487232a143c4dd85250816100c2e387c30142119c296831b0776117c062842481431f0c4dd87850a61023e3c2874480fb2e6403e408d853a25e2045c9b100fb19fc3b886d712f1016602c85bb1379016656285bb121a01f44f080591c5e041c9b5866110061d5c03a40598b7601f44f08b7f0cf22b142d882c900b227bc89a84931f5d01662dd807d13c20d0c02c407d96fe08ac56240758672027424e406989ee2e0a031c13b24c50166721920f101a1dc46a140578c72080202ac5bb13ed012e0258ee30079012e54f81eb05560c4c8118041934a26f40ea898a807b0aac0f584f517ee0c4c811403b8ff629a201bc7a1270100c63488689178635c41c1402f804a14ba009c0131fd10056194920280230f7c03580110d85004e01b818b002a41640178f650062415401e8013007601041ec83ef1ce6415c06c806b248a309a020c03120aa005482c802f1eca012c77f84211c561b440209056809700ec01890570096291499b404b802600dc0c5801520b201649ad8c268083004c00a9059006e11240c5808300ba0164959403b806241540178f6520b6125401d84af008227e201dc01520b200c482a8037005e3d9424a838f07b2183c82b4013815a00bc7b2803120aa00f400a9059002639cc82b9337021d004e0098f97006e143c00a802f1eca00ec0778fd10332023c6c28ef88077004c7cb804b209200c482a8037005e3d9482b80550076416c0f4905e80ab00bc7b2815f02ce4d0c77f404b811a09bc13890530e424182009c01520b200c482a802f1eca00dc6ce80551ce6004c77f9389005e3d94076801520b211241ec804b20ad015689886c9015a00bc7b2803120aa00f403280b4806300dc0c5802f1eca015402b8f971b3a47cc898870f0d9200c413580ad035a0d9c8bf8e7300c60af2018c03700ae3e5c0178f6501da00c41ec801520b211240c58083238e1aac06c904900fa39ca02bc03107b2015400a9059006e11240c580831b2245fc739805701b201a47e8819920be))))) (q (q (q (ReplayFast.packedGroup 6 0x1861a4806081ef00ec8b683a31cb61b8c995936b0b762fcc088408b891627fa033c1dd0b820ebc102403ba2da001c01d808b00ce03dc6ec886481ef18ec42583370c9e1a942f3909922da467c798816503362c0426184ff1d720d440dc40678d4a193c04583a705124e7c8b683370c76019c38a80f727fe006c0ad937d0236142a0adc64f12c64fe431d83c708fe19dc0ad4165a8ae1104977415b83fe00ba07bc0250032009c2459399187629d4443817b1a7a4fba045c0f70116193c84c408b81161a949fc84a1066e45b46ec945681171a949fc808a81ef1a949fc83371096179c045c16508d9021607e8c7a8077022c003803b145245b44e7916d04d628440ee85bb01ee041c50383af02b6158401787d10fa61e543a593c3134e437c217808503fa08ac50d83fb145d03de15b80f7075e281a01dc03b000d0a2e0598a1280770e9c51481dd0b7600ea045c08b0ac609fe352864f2429022e003808b22da0f6413f8995001a269213fd16d052a15944e6416187e2177a045c84b266219941ec800704fe003432586a50bb2018419e834905122434017808b02c22884a128a1885131a948b6863b220a0e9c8838ab914f601ca13fc27f22da273213fc53f08561f2c3f685bb0bb217ca006c1fb056e192c29f81dd08561f243e9874d0f761ca417082e50ad615b410e819304ee176c14f800c84e3009400c91510f2d09ae327826a808b0114763426b88fe08bc2544261a5124a9212dc43b08d9094e64d8202849718d45594241853a27ba011c02314da086c10c8f56846f19b402a422f88fe2f1a116d43f15390806514896f12d627320f1c54513d504ee52e80ae8217222400340ad8c020152017c00700aa18044f04021836a00bc21c89e3015a00844e2805503f62784085833a815b06d4017843913c6278429f800713aa16ec2ec805508560a745f6402f93c200bc0038139036a02b40f085c313e244ac08383a3075a276c27284ae815b02b40da402f93b204e44f083ab0b82078c003802f0ff22ebc4cb85c90275078e4ec802f13ca16dca1441d3867202ea0dac9e10b76266c4f3418d875204e2056c18d015906c61848340831b18ec3518d190b96193c26f8e59012a02ec7e48513253e01540c181dd0efa2ddc944900900e606c48d38c5304ba12fc3b287370f163b6c0c686ac815b1a8c09c8ac5176202b40e983a3075a06d20e9c63b0ac21c7c3e989970e96138c4ad835f05ae396c4cf40ad827201545d88ac5133a0eac38f9021132e047416080ad132906d6434899e81e303c400340578b7e015a09cc05513fa047e30080068217077400340f183ba0152069c7cb03ba3952043cb1500ab262c02a808717ae26144c185c1000e18d441d8837225621440f181d30512150c086810b0d621b4c90881f92681021e04384c7131601544c185c1000e034c4c884cf0fc227da069c0d30082262c02a89830b8218d408f897f01e21e9491d87ed000e21b44c7822b1e3625f208fc98b00aa260c100898d0d4a296425040d3931601544c185c10ff6001a043c0d3010e041ca20898b00aa260c2e0898517ae1822069c05515de2642043c11f010e262c02a89830b82001c67f94411321021e4c580551306170400382371322021c08f8201131a20e406989810756403c55791f912ee263c3c887ef16b5034e4c58055130608044c68a590b0e1a9409c80d2823f262c02a89830b82001c4c28bd70511029e26c846c810f08dc4c8898b023201544c18201131a021c00380a7023e2964236411f93122564352822c814f170431a843913020eac805408782321ff44ac8983000e262c4bb8041014e021c77e84d9094a26041d58ae880ab001c4c5811f132243dc4bb822f00aa123c4be81b5020e092a0dac11f1322262c00390f712ee49a41174055823e26444c581b5020e30b44c2849500a908be1178240849733fc2da822b131d090608f8991046f20844c5422f845e131c9c681b59316047c4c881b5000d08be08f89911316001c9db81b58b76133a08fc1b512fe001c4c586350c76047c4c486a3045e34644be834305a6256451d835a845f001c4c58977008204ae2e187fa823f06d44bf8007131604ac4ac822f023e25da117c1b502562564116c97f131618d42dd9075068625f4115898f0a820ff2095c98b0b7606d44bf8007131618d43fc88130d6e08b44be822f02560c144bd833d06c64e541158987026a263c2e9869a845f25fc4bb804121b908b6003834326120c1402041b5845a2644003898b0c6a06d44bb80410b8619fc3a5822f219625ea117c007058208ba0dac22d13221a940da8959000e262c31a83351572261c11b898f0b6a150433f86b50e9609044bd82c122da25f493884db276d0906003898b0c6a0fac3ec897d08f619f40918984846f08b44c8833521dd08b6771898a836b06d44c583a71dc626420dac0071316263c2da822d008206d4117d30912f908b64c5898f0a822682100c5c109b611fc56483a3094d07fe020930883d319ec1a641d186722c7a082c61d020906be31e9134801f038c00741ad8cfa43020d2c4f323c207ba0d1c3cd0d5d06861ec8a028333122426041058c2a04120cac5bf1c1d06462d987ea830b0f6445c4179869e00240ca885927fe08b46a941678b7e50320b2c6a509be1cba0b0c8ed2112148c3f441438c72) (ReplayFast.packedGroup 6 0x46c1cb900881fb00dc04a80f701fa044433e867b022e006c4ee8594822f023c398411181fa04bc01b8657012a11fc31e811102a6129c82389dd022d054e0e58594822303f4097811710d211b404a804904d204c401b89dd08064d3432d40fd81ee21a423f84a7022a12cc07e81111afe11b208dc341234e01ca088c095011e019c01b86570c7a044404e8731179104460978037012a11fc31e8111264a2eac113839e82233be40be40fd822a04bc03380370cae11fc31e867b11ba206c28281cb073d03de04f8592817f4b941bb8306814f0d048c18076813f510426d847f23464df403380370076027c34086230cf6227c053809d188d029e23f863d27522bda04fd44126fa136c23f91a300ce00ec32b863d0732072c392403b8076045a033c0a71c8e019c053886908d9019e05382c7058a0b0c315803708fe019c67d802b022e0e844328407013d029e05f82c5058e00ac05383b5076e11b2053c0bf058a0b1c053802b076a0edc32b847f09ae12ec556851f012211c2053c0bf058e0b0c01b847f014e135c29091ed148e4dcc08b40a7814e02fc16282c7005603dc1da846c81ef11fc07540a7817e129405385dd0e3902fe16282c3006e025478483bd04b6307a033c09508fe172c04d8393009e2012030c3170d5100de01b8067017e0182033c47f017e00dc1638067058a03dc39d802b022e04b4208809f081a21a4072809501fa172404a8269012211ba07ec24f02f903de01b862b058a0b1c03380bf01ca0b0c2e4865708fe16bc112802b01ee12941da933f0982045c22e813108da14642cc40f7817e00dc16282c70c560e8401540e5881200ac17983b71afd02fe03385c900a2013c0248f09017e34342218405182502fe033803700a2013c2e4862b009202fc04a8269003a11fc07284d9221616bc32b84c102620482072cf0908d902fe2e48f09081e391c609406788fe019c1c991ed167e11b2033c037058e0b1423f8cfb0e76089403393fb0e9e0c8404fc2c705860b7c56c815c80cf00dc16282c7012a1724033802b19f618ac39d85af010a47b42e48fb1125d023e9c480e500ed02161da84aa80cf00dc030c2c503dd00de04784db00c200dc8f680950c7a1aa405d4061806e471455d86791cde15442a98a6f0cae11fc31e84d900c20064097928925ca163c8c4806715c9018626c803723da195c23f863d03be010e1c9846c806f19e47378a6f0b92195c31e8061006e023c26c84d709b6010c696837325ca0bfa021c5510aa600ac0278043022a163c042408f8cae018423f863d2346077a01bc09508fe18f40ef8115006d018633c8e6f025e4fbc53784db0c7a11fc030812f0b92195c225867906e22c62042c31325ca4e0c57340378b9219e4179883d1166045a013c027010a391a013c12f0cae009c26d9098804f0064013808f231221a4097847f0c7a195c030831302d229041a080370ae2027c57789752005027e04a86a90245023e09782c7004e0064012847f0c7a00ec5f18b210952136c189806102d2473c194854e811700ec5f1819d08aa149c0a9812f0cae0b1c9578306810b0f9448e4067860e0dd411b403b825e195c01d909880c304bc16380250cae023c9d6403b84b204bc013865719324262016cb73239d008e001831080230ec4196400f85160462006c0bf258d000e02a800700061a9432686710b0e00ec3008183001e003432693be801b003408c86a50c9a19c4007858713fa45b450789cd12de4c443a4879f261a11e447287030931003e00686a50c9a19c48b6863b227e046439c800f002206ec29d850f1a4e009400c80fd14e64e7c0cb4011a2da1a943268671001a44fc2c3863b02321ce40088d27251202142b88213004500467dd848b067e04ca007c58708da19342c3863b001e1ce4693851f01164a24238857101d2008a007d1ab0266122c7da400d820e47149b54003a2da193c001822f2881000e13f86a50bbe0fc48b6800300c200ec08c800d0c9e18ec39c8f77001e07ac01186f10266009462c400f909645b4001800d0076046435280950022007c003811922da18ec32787391eee18040074011870a04448d3400f9a7a04641004003a2da018401d8119001a09fc32783d906ce056c003802f001e08f40089137000603dc26084c3040211e4243850f005a38d4712895e805b0ae4978880700ce0fe4505401182321ce4352863b04ca45b400f811a801f07ac0208e331ebe3d1479980d9030e058404f800f1eb600b47ae8447002105867a283d914b618fc07b85b882b71a940b0827e82371fdc0114111804a4a24107802280c300ec006827f00c2046408d916d10961fdc19786a50bbe193c31d8111065e193c8b6863b02b5046e0038a2917b2269a030d16d065e00ec08c800d0c9e18ec030811b02b708ac4b18271160218b4243832d1f52258208dc03b04fe1a942ef800d10960464030916d0fee0cbc327863b02230dd40889289234e19f458084c3090e095c22a911119f104461f8802280c345b442587f70c9e07ac0308375004602cc07b800303d604447ab85b912bd044629c8afd03f63bc2030d16d065e193c030832d01ef34f473e84c280c318b41658b00801b09fc1ec803b22da041c07b84af0dc64cac9b5800d03b24eec0308bf316ba1f5c115859d255101868b6932b0222018428341119492)) (q (ReplayFast.packedGroup 6 0x1260039271005d009e02488690862006c02f80490b9621a426b8043012a11fc31e9111083e009c711804d13a1017e33e8c18804f0124784886909ae010c23f841f0a76388c340804d0092017c021801b08fe18f4075802706ba2c0c0d186530395013611480ea8093006c186804d0022010c00d806100ee12948b193190092023c513809f010a20b204fcd65012a08ac08391ab02ae48c462082b50f4a457c4128b571382510c5ba408586ba2c0c042408f93a23b8c11589fd06ba4fcc042d35d01f50126008804880ef01840088869009101867fe804308da013402184d71ffe4d7473083df1059013602191ed08d900460268067003600441888060802300440428113011d0186021806100ce025423f86b900ee027c41682bf0b122952047c01b14de08a416640858022019c00d808513a22c0c519808f13a5021604f804300c20214089801b0c7a2244053805f235612d423681330ba1029e23f809500c21ae4089809f0056129c02188651971004623f809f02260254030801b014e224423f811316021884377801108aa130a053c0951602188447e8b9d2461027e03088650086135c236408f8c920642045c09d154501de03b80df02f90216030801b08fe021426b867b0c3619e433e8a4f00e6219453b40858c362f1a033c01b08fe136c3278bc72881018600d847f1a7a018426d864f098101860268113022a010c00d847f0c7a019c042808b0ca6209c0479115068240c405382cd038228f44218060811f006c0268085022a044c045882700ce023c4e8809f017e19f45818dc8817f013408a8113104e194c00d847f0c7a40c405381cb0599029e08a8113104e194c69e814f028e1b7c4b184d7094a2f9a04fd23d06ba0c9c818408f9bb20c5a045c08b00c321a4042804d02e2044c021801b012a0cfc236808f22fa048c6ec8060811f03a423685cb1545022e0268171003634f4021863d094a311c04580950986084c074845504be4442045c08500ce006c02183cd0b12376418b89d11515021600d831080cf019c0268113022a03142e48679003634f431e84d710d217441158229059a00ac0728ab128d229c2033c04d02260454021822901ca11b2026c04323da01342ee846c809b49a423f84ad008607441e2404992ea3b8c2734043803625940214047837e09a2021c04900863b8c0234049808634345778a2c808f391c1d182528087136400d8a4a804f089c015401b88fe00dc033801b004e343426c8e47076a010c33d841900e6195c26080530cae04bc08882ef17e1010e00d863d004e391c32b847f1081009e31e847f0cae00dc033801b004e027c021858f0ade1cc2021cb770565009e00d847f004e3c240278042804f11fc31e80270cae331400d4029a58a07ba013c01b013e00dc32b847f0c46009c024804d177212b2013c01b08fe15bc1a0802717720bb493584ac804f006c01b8067013e009c01486230cfa195c66f8584804f11fc96286230c7a011c0268c3b246a009c26b8af7014d013633d86230cae030409b834100920bb417882fa8093164c2c040478c46195c23f8869095a129c01380c1208a0d045dc82670b01009e33d8657187648d467c8f7b11e615bc08d401b804e4b9423f801b09b24cfc023809f00ce195c40f8037003634340248e47220211fc37083b5167e044c015804709b2195c31e81cb0cfa04440398b930fc5012600d8b3f09b211fc25391a30075011e00d8067006e195c23f863d004e011c7378049010a1e6a024c037004e019c0238e6f0036195c23f863d0e46072c09640478036136401b865708fe1a0c25484a7234600ec0898f4109821f8c0884027803613646868067006e11fc31e930d11be04bc01386230cf612a4a298af700e6046c8c187e2804f006c26c847f261a04bc033863d234628fa00dc47f003612b400d91ed08da011c0268207004e404404a8067003647b404f803708fe18f42e583930bba00ac097808f00920bb4700809d00e6022c54b408f80ce00dc58e91ce809b011c0139011013e019c00d91ed0cae11fc31e846d072601341a08a410ccd01362e58657151e0dc448f8666809309a45478d2c804f006c8f6847f004e096c2564027803633ec04a804700ce027c32b847f0c7a01241349389009a023c34092850cce0f140ba8026811f2d1434940498036025407b804723da027c01b863d0db209e433e8ba0808f027c2c7801b00ce00dc32b847f0c7a01242ee80470f3639ba023c01b008d012600d8049008f025423f86830e6212b4023808e8093019c01b86570c7a39bc56b8cfb00370124972806700361a0c2e5847f0c7a02fa024c01b0b961a0c033847f0c7a012405fd285111a11b2024c03700ce006c3418657013e172c0248a4708d9012631e8bc90b124d7457783cd0406079c7a3850d0f89006e05f801b006e0254024880504d2088c07e865711e60d642c140bf81fa019c01b865708fe18f408b81531cde02fc0ad91770056155407a82090ae24e5c17681a10271056e07e865700ce0c1c0a98e6f1132025423f863d09820ddc34940bf80ce054c73780fd012a195c31e854d03321a4c0ad88990cae019c05f415b82a6019c737854d25c9054e04a808f013e2a3a08bc65708fe129426040fd812a019c01b865708fe18f409780fd094a014404781110732072c01541118cf6) (q (ReplayFast.packedGroup 6 0x742e58d7f012e3cbc14285ed0c9a020c03f8ce70c76019c2618c8707ca4afc609409786720004041807f005600547168f1d003a0452027c085002a0004015801d00fe020c066859b01960574012823b02064a4c673863b1fc23c7402785a91da5013e041807f025900ae00e8015010a00ac06680cb08b60d8402781170cf2101409b402b8c9e00540428cef0c7600ac890804f25261d9c08b867914bd013e00e8001010201fc027402b803a00540428cef00020ce4040807f0d6619e404b8e2d0056013e7748eeb0d323b7a015c3390bca08a40008145030200ac0278b9e812f007400a80850c7630e49c28c03026e007400a8001010201fc770808100fe019c54d8ad91f1e3b7c5548854803b000419c801d033a05f200ec085002a00045f2864f0c76020c03f8ce70b36057494984ff004a18bc293807f0106033422e854f0236219a00ac0850002007400a80bd17ca025a05ec339002a06f405e80cb028e05fc115841b1fb20e5c1dc808a812f0004042801d002a10c41158f8b034d0056041807f0b3608ac1138223028e005492f845f1e3a3cbc8878114803b000400e8339030100760428001010601fc04b859b065208ac0a38f1d003a01fc0418d070a4e04b679781158d323cb200ec67d0002166c194814b0446089c115832b003a1d4408a889312e22f4200ec07f01060074241882710ce0f3408dcd95041a3c0a04bc085012e032c22c822b0265025e1158416810b000419c8085029e05f2042c067010a000419c8b99012e052408d85cb06723fd41bf82850242117c1348b77078d046e08d808112a224041c389c08237020c7044097810201fc2cd840b128e38b47758edf0d321a542e9808112022cdc48b408580020ce40be808300ce025c0968085000201fc0a491211e3a046c77b412d810224ac05780690b7a479431b8cbc8237025c08d8343015d046e19c809706d2019c000863b010601fc0428f171e1a094494f86630235021636e808502a5046e243867b010601fc78681cb04f208ec112874f0b9203a45e84085906608a4074808481cb03948ed40a991ea39144614001813a02040418001023602a4487892b127a02bc2de91e524921d742ff8e0681530204041807f0151046e000809d0102020c08d893d0456056c4a5411b8456020c0ab89291cf224c2000c0011e564bca04bc081120e23d42de8017863e230a000c0810106046c3448f2b0002053c0a4814d002e025c487894b015e167c8ab91e4812f05240a68017029e027409740178122025c06285af0452005c15040019e5605c404e815f0102020c03f812d1df20004054c0a90f1a446448388f712520aec8f240a9810248ec054890b23ca23ea054c7ab0102020c8a04001815200040408083121e24ac05785bd249218dc6b08d1f236a33f2096c22b0102020c096894b127a056e2cf87e50f6637740338068825b0274096815782ae037c4a041578102020c8a087b10f26476a0a9c14f025d04de77c863b0c9e321c2628c0301961d9a099cf8b083104be0968081010601fc88c878d2476037c48091e5122d04b60408083120e24c42cf8e790fce24a43af814f23ca23da08dc3390c76074c06088930d2503f607e83391ece030405f41178d663f940ae40c1810601fc33e867b1a62045c0608ce6822f34c4279867b0cfa027400a823b00e6033420b40fd81fa499c69840fd811e137c07e88c3048a22947e481170236232a07ec0fd017d048e03f819481fb0ccc07e411b9d9a5104434817702e644342cd41178c6e044603f81950b7e43ca07ec07f109a20fc4238e450eb61adc0ca40c19fca07a205fc8931f91027e7328d30811f023c04f80a789be000a04fc9551126027c4ab808f23f61f9c3f2875f018222f405380bf120624ec33e81ae818347ec3f387350b6a228c03f8248813f236406088bd00fe224c07e832f120639143ad86b7013d03f606088bd01fa19e46ef808e81fb01fc31e88d91276255405f87331be503060478b4f127602fc3ae80a70456240a05fc0bf10fe020403f87071c16236205fc08101fa236405f80c112ad02fe46c80bf067a020c4aa91fb0fce1d7c7228903069e23c43248f1481fb228c45e89550e2e236205fc8d9017e240c07e88a312aa0774115912912ad03f6047885901f709e46a940bf810202fa053ce4511b1023e047885f014e23644a180810106450428887af0f6a454c3af8e45120603ec4ab800911e208ac45e93c3114503ee0418e6a814f000c42d80a709b6215a07bc4e10005029e0038083010237743da875f0006131c7bf913b0d4a18ec0868e45108e20d475c80f6811f029c0478893035903de270818d10a5023e00186a50c76023c07b80fb09b623e207dc8c1010201fc7528893164621ca07bc5bf0b7a22a455c88f6811f1a9431d80f711262c8c003808100fe39143ad875d0f261c1c70591db063e16fc04740f7800603dc722875b0f26476c26d8e4524760204493831f0a2a2ae42df88b681ef000c26d88ca81eb48e43ad40e58f2a4be206fc08300fe44648c8859e814f236431c80df117a039433f8735014d03962df88bc81bf18e404180df1c12255a06fc081018308ac48180bf863e16ec4aa40a780fe027e6f98954811f21e455c8870810b0ce42118921054101de32c804a80c3463c18b405f86aa0d5a026c5bf1611) (ReplayFast.packedGroup 6 0x27b2041c001179d0206000893480ff0004959407580024662033c01b09d5013e84b821920ed00ae5e692a4804b0f94236402188aa2bea00ec09d1d51005e51680070c02264200ac10700e900060008f01000e005c3ab8e45003a1d0c00a802111520094862803711b500963ab8e45002e00ac0ee888a80431d5c396807f1be600aa00bc021002e00041b38076804308ac00a401d8eae005400e80250042021411588f88043007401287ad0e861c04040808300fe377404781cf012e013c0108e0b05ae13a443d404f839e019c00a822b08161d5c3a187cb059e013c015860b0aba35fa04bc757002a2324722822b11ed023e0008aef002a005c1b3822b00ce2e7c027406783522342012c72d002e01fc0128067115e4cec44a4067804a1cb400b807f00ce37cc99d888480cf22b4452808301021eb46ee88b10eae1c0400a807f1c8a382c4548a1d10e10096396801700fe065445b401d883a2bbc0004015803a009404b8931002a200c3c7808f00ce24da047c01d004a025c49885c1010601fc3c7842d0f5a026c3c7808f003a009404b89310b82020c03f931512460eac214409b812e02040418479090213ec4a0408f803a009404b89310002005c1b389d1168e252c45d80c7011d025e04b801c804b0074012809781063b42012c001002e0d9c32c8081010601fc90788030e021cb43ab87ad032a479445d89010b9600944a586a9228205ac4a0887d029e02746699252804b00742dd8001002e0d9c4e8920f1006433c49b87cb01021d5c8f28901058601fc39681951176009456a408f803624da00bc001002e483a042ce451195019e041807f0b8247ba027c7570e02020403f8e4500cd00ae4688e4511fd008604080830041005e00b8803005602140008ee30eae23ac4a8804f0102498a042c5b3282a0002033ce0b10e500ae0008ee3116e16fc0008ee310061cb403f8247052e2272010c8cb1bba233200bc017100606a401040258cf2030404f402190061d5c4688e4511fe002400ec01d12a1005e4618017115616fc03f801510061cb46ff401d8002020c6f8920e802f020c00a88030fbe167c48b822b002a200c3ab80a8802b483c000c08f109a0054000883e802b001c31c81108003000442f8015012a21bc351863b0175005643786a3002a020404180170fca1ecc00e80210b66392a010c01501063b4449f401790de1a8c00a8083002e167c00ec081010625046ee84f9126e143c70a401781061eac2cf851512a1000600088350102020c00b816b0dfe1eac8a08709002a008449f4017811e213200ac86f0c7600040478015002e0074115840b090e27a4979919517c248b4080850f004a00644848a730c6e219c48985d90c8e16ec541401d802e023c48391db0b7a1e4c01540178102005c00e816b0dfe48ec8f28709002a0084027c22b11fd008631a835a803b000441a4017802a1724437863b0002023c040807f002e21dc48786a31c3a23d44618e450eba1c1c705890902da489200bc015045621bc00b84a3015d005e04091e50eae1dac1a1886f094649ec44d4015802a0004041801d002e21f407a804e802f0204041801702d61c1437f87dd2476167c8f28900802f023c04088f5122e16cc00b401d802a008400e404f8002023c040887323ca21da010c0830b3e1f9c3af8021011e02a2010c0830b3e1f9c3af808123ca0084057401d90de128c4a5401590de000404f8331003a013c00a8067017e252a033c0830b3e1f943ca91db10a5005603385b301be005443c406790fa24c40b58dcf23b50056041816b0e0a1c243ee8014809f0074047891701be241a00ec08f0106007448b85b30b3e1f74015c3cb118500762438331003a180c2fd886f0002027c2e58fc90055007600e850f10de000404f83310b963f240008083010a1e1c2cf401d90de000404f83310b963f24282804f00ce0074042c87d129606ac0b587090f8e14c2033c001013e0cc443785cb1f9217ec301802b87fa000443e894b02d61c24015404f8002027c198886f0b963f24041804f0d2e156c43e894b035645ac0b5404f8a0a0074435402b8cfe16ec4a8401d880e21bc000809f0662172c7e480830b66167c78a87d5067a1ee400e8b991025007604d85cb07724b541df934d157d0006437808f01fa00ac0338001003a22d44738007068a0adc3b6889a803b0004033801d0056013c45888e3119a021415b876d112d013e04b80810106229c02788be812f0d14040808322824a0c80e4085868a238a015c09728820004015813f046202f48ae8f9100ce020c03f80850b360ca478e8ef706d20aac7864085820e02040418171255602cc7eb8e5d1f9e086c04240bd800200ac09f82310b5a4adc2b3809780022b145cc883f0082047487a408580fe220c4428ec9113900760158001027e2874033801d114a22b431c80e4803b020c03f801d0b7e0654399879522320f2c4644067800200ac09f88ab00ce242c50e89070b8a230c31c881d23b5019e48780011156230c0408083009f04943d9914080570004027802b107d013e00088ab11ea0204027402b8056211a027c8c31e520754447402b8686020418e875b003b1adc09140158b4217f433f4001809e021400a80010056166c77c801d0c9e130c26284e10916315c0ae404f809e020c015807f0002021400a859b1df2)))) (q (q (ReplayFast.packedGroup 6 0x162c30b93af261a4b0c656402b8272001431d802b0b26361c050803d1b7e086c31e83c1087a10742cb8cea805718ec2c98cc2804300ac010807f1985008601580350ac600f430a8611007201ac1ec83e507da16047018df51b7e0e3410d80db1a9e1b0c36591d50e7e0f442268e170042359a035d3171ba600f434786870c764b0202ec03d1b6a4bd46cd40398056001431d8a231b0d00ae01a8563000a00e41ec802b1942361c6be83e7007e35e406c803d1ade036c035402b80720f6401a8563007a00ac6548cc3196232dc1f3805d196a0e340448215010a3292044c02b0072330c1f38cb5006a32dc01e8ca907b2158c0448ca528764bd2044ccb707ce32d41c6805d19620f642b180858aea331c22783d1243600f46548085011e3272015c03907b200f434786870c7600cc0158db51bb6086c06d806d0d961cfc1c28d5d102e012a015c03901120f9c0158de4811300cc01a803907b2158c01e83f5011236c410d80db00da1b0c8ea919d25ea365c2ba94191bed022601983d90ac600f41c680890196085c6c585751b82113c1e887830d9a0292065c03307b2158c01e80cb0d8647548ce83d100e2113c6c585751b81032e1ec803d014b01bc6a84089871a00cc1ec85630436036c03686c323aa0f4a041c3d90ac600f47088cbf1b7637f41f380330436036c6f7806d071a1b0c8ea919d07a2113c70985751b4201c60db938a8073001431d813900e200e42c98e10807304e4002803d0c7a020c6548cb1196e09bc02e83db196a0f04218843d083a32ec64784470072035c11f81f3010b062464e4083827200f4347863b0c7a1a341f083df1bd636d41e0843d04d2338c11f818480e332846be83df1b05014e24984fc806b4c7c66180051b0e379401a803f00a6359a010c03d1b7e37941b4826f0c321a3c2eb8103047a33ac1408e5101c600841964053831200f46df826f0436036c70180a10106113c2238e1b1aea383201fc0cb196a00fc65040358c7600d41f38588806b00146c38de51c0600ae6618033007a36fc10d826f0d1e1a1c31e868d1ace062401584471c1a4b7c1cb843119d6272c03884fc8057330c01e8dbf01b60212002c053014a0f6406a868f0d0e1a3408481151bea00d401584fd000a349404482f1226d022601e8dbf01b6380c30a86110b02369c10c82751c36115c651402b807a36fc06d863d177200ac08c8da7047a057ca2786c50da2022412a8cea800b00f46df80db17961b0c0ed800505b2049a002ce03023600147108da6800b00f46df80db17961b0c6028e1703b603b410c80051ad6386c6538de482371854308857d118e160208ac63b01aa162c94480a507da00f43478687062604548d38384822b185c9864109814a330c1f68cbf0c7a124c1308c92814b04e498b80a481df18f41cb84310791035606a8dcb00a7014c01e868f0c7a1a340f58b7703de0f2421e804681ab00f431d8dad195a00d46e985930b160f642b18dcd01aa004ca2780d98d8647546c640d5807a36b406d81091baa113c6d140cb806a00cc6bc407f8c76288a01ec0d5019604c406c807f0079032e06c80d5019600f4308861906060dd494c40d981de035413d863b01b204c400b8aef08be164a06cc03d01de15d406a82d90ac618ec30b930d01b2046c0908c97198e32dc0c38114824318ec1f9859281b307d4146863b01b2005c02a926d241d036606c811b807a03bc2ba80d505b2032c2b1863b1aaa35746b48d0906ea35640c981158b260f640cf40d9807a03bc2ba80cb0c76036408a8d131a3634a41ba844f1a2a062413b859307b21ea208ac0d9006603bc06a82d90c76061c09491310d923dd403540ef81aa07d416c80cb06ce0a3431d863d1ba60dd41788de51ace34940c48017000e0154094920f23e620243878727043a087c0ee81b31f8e423c50740d5822a035431d8b7b01961a3c343863b01de046c18883ed173a0e0a08dc0ef01960a9c77182a50c7618f4231831105920fb46e840ef8c762de206ac63b002d032e065827d1a65032e31d80cb061a371c06a8971007a03bc115816e81df185489b8d071f6d0356968863b061a07ac6b98a0901de4a541a28dc68197184430c863b1a6609f413d8c6880ff185430881210b0900f631d858b0c76046c101803d0196444c091403d807a046c07c823d1ba6359c1ba8de503121a3c3ac8445024a08ac20792e5003e09346d38ceb26e2361c02d8273007203540ac807f1a8a1b440b1808881f318ec07c403d8c764e9c968811b007a184430c812525ca08ac9378c68824b18ec1e681e71c35046e771811b0c7a483c4018c5f00b2433a08dc11b128e048e0918e1a82371854346811b04f20542091d2e51b4e15a4701411b879a386c2ec83cd1c363b8c2e98c7c822f2fdc67941158c7607ac18880411ae503ce0799038810339b4040411186720a62081c0d7047e0a8a080c96d138103f6847810d17a641ac63940f5800e050454340e5a41e200c3a1804d14ba2b3a06fc1a90b7e2cb206ec4cd27ed031e02c940c81830cdc5aa9212817f181c09d8006817b24948f690128163196444040a9942a3982040cfbf1a9211441a282b70ee21d2c35f836b06da43148a380dd0316020204fc1e10255026e60b8acb0c022da204bd15f0c1a290a026c5bb009900060008532811f000405840858002) (ReplayFast.packedGroup 6 0x8942a590f10452082a027c0351dc64fcc02785cf1c85013e32980b90a9600d4192404d8c6612f435a403595de02e401a804f009a119409c867900da0b1c316865500ce027419c8b9f01a20602033d20f006a0b0c033804f017219e4026806d017e3b8c04d8b85012229fa05fc4cd018d013677180b9006a0b0c02780670b8e0ad490788030e8619e432c804b01623b5c02680e505a23084086853880cf013c01a82c7058a18b426b80ea809f00d416382c50586483c40090eb10061eb43a192790172152c3198aef0b8e013c05f823315a6102c02286b511de033c02680df077e3f52027caef006a036c00d8139058e0b0c31680b91dc61964555804f17c203d423b8044809f19642c980b90cf2020435480b90b8e19e402a865900ce060c85c8eaf05d201bc02740db9dc6343416480c6806b02e42a58679206200d2060c47b01ba011205cca391dc628aa048cb6317f5005690788030eae1d0c00a8aee8117143c03ac815008901c60ba85cb066219f41138bbf00ea01c4074808a80eb0edc06d407382962e3a02dc5050089011e5628ed6804300843418337008e09a40598021066e011c32f8681047a0d9c3c583410f12016c136924b07aa0e1491986ad0db601d2023c021066e093c34186790cfa2014279817c8043008405c867b0d0219f419b838501660302010c3410cf619e4010807305d6024419b8683008e32140c04091866e09740d2817c804319ec33e833701820dd42f383d501221e2c35685e90cf219f431291d314c10076053801d0041037619b822b1401036e1df893880db172c03640d9a15242942788fda815704e46ad80ab14ce2ff49db8297277500b631c8468802b00549384005800a00b206bc00501fd0356002836481a300145c840bb800a02ea065c005161502f60028aa4816b00141b840b1800a17aa055c0050155029600286a0814300145184099800a3ae2047c0051d6902260028612810b00147294083800a3dda040c005220901fe002904a80e300142a4406f800a34b2036c005226901ae00281c280c70014349405d800a18ba02cc0050cae2e3431740279dc6003e02c800f00562eda008c005258a1bda007c00f00b201da007c0590cb2017409c80110056295c5a9800f17522d8c3d1802717a50046008805d80b204e4492805d16a6016409c892500ba2dbc09c892506a6198202ec661101a200487589cd010227ba02cc13900b201747718925013101760038ee30272017405e89cd020e07da02ec05d000e24b477189cc80bb3b8c02c805d008a404c23b81671675017677180071346404c02e8e3b1399017657781071dc6016402e81ed129a273202ecee31346404c02e88010cc1017632c81b510ba273202ccaef00c63b8c02e80070272404c5108477008a3b8c3208059090245ec05a850f232a28aa02ccee326d601b433088030e861e6402c839b00d60112036cee317a62a1c1bd84f680d7190406e848722f602d428791950201018e02e8ee30cb2404c2c980b1002213aa02ec05d15de007600282210d4e0cd42e5803d003a441404e886515d6277427981ef1009017600286a7066a01ac57785cb007a2bac022805d241e200c3ab8063005d017602e89de80d73b8c52b920f10062bbc3ab86a7007a3b74532405d800a088202ccb8526222f12029c6510ce500ce019829d268d007e1a7813f10b20ccc84893ff003e052c0bc851a808b0b8c003403f875a04e201ec0051a3100d602c8ed680670774149402b9dc627bc1a286450c6619747218803101a1dc41b585f10f49003e11589d0800b001401983f10056001434786870c7a1a34007805280674c5c002935d00561a3c343868d00a500ae31d803d0b2600f401a8033000a1854308863b07e6162c2c2802b1ba100f601e8e1107de001201ec033000a1a3c343863d0d1a38449c4857d1c363c3c27e818117e500d601a8e11262e00141f88e11006b1af400280e70a6a34e2019c005008a00d40198005007a1a3c346803f07e602cc13480f8807f00fc2498033000a00f4347863b0d1a360c5fb80b304d100fe002868f0c7a003c346803d0d1e00fc13480330c76045a01ac033000a00f4347863b0c7a1a342b7938901a209a40aa8035022d00ce019850f1d0d00fe059800480670014308861700660fbc25d403980d23bd400340358c7a0462019c0330c22185c25d863b0c7a13aa019c0050d0e356c29d402b85e20c42010caef002d0016002803d004200ac1ec803307ca0fb401f8df5198636fc6c38e0300fe1b0c8ea8d8d1a16158c226844f1c2e329c70d40338c22185c01c802b000a18ec0198e111b06020c2c54033806a00ac010800500d600cc1f3803f010a0f6403786c323aa467403683d9007a01746da8d8b1b620e3410b807080bb0f6410d92f500ba36346cb4085800a00ac010803500d600cc1f3803f07b207148f3806f0d8647546e68d8d1b9501be01e806f1aa2352c03fc21b126501b61ec8d7d1b1a35e2019c3d9007a36fc6c3821b01b600cc03686c30d8a076c8ce86d125ea369c1438d87007a36fc347868d038a01fc0718d6704d233ac93e81f902c6351203fcd2f105e34946468d4480d700d401583d9000a00f434786870d1a01ac6df8d8707ea380c10d80db0066124c1ca84fd1c1a0144077406b8ac64c7a01cc455097500d6010863b1986)) (q (ReplayFast.packedGroup 6 0x640058021000e006c02a80110012043400184c706ce00e44b3883126d60ebc06987bf0fda000200cc00b0042001c00d890d0012043400184c706ce00645108861140a0f2c95186bb0f7e000200cc00b0022008400c80f70aad00660058007002201540ee9309005e00640108003098e15843e8879f0182125a00cc00b00420064003801b00aa0024001866f03d601040118057134a26741d78025207d008e005801900aa0c2400386011399008600d80230042002c02a80110012001c3528041261200bc04c80348043006c00380550022008401ac60126d5008e00885bb158a00849b5401b8036002c2d88003003219bc03186a50076008a00dc00b0006131c04b80068033002c00c86a5006900660058eb10036006200ece590015006e005832f0d4a0e24146800b000e18e490885b1035900660058e5900161a9419f8019172e298c19a8a8d062d0066005846d0032006c0d881bb003a071c18b80112616452a00ec00b08da006400d81b1037610c412d80cd08ae073200dd17f0033002c19f846d003a1a9400c80e708ea033401b8389172e006c9964037866a2b0200dc00b01ce11d4229846d176a2b740dd8a8c8033002c19f846d0d4a006454683350b962e5c0d88f308033002c00d86a5074a002c326801d000e0044001811901560064246804126d644a4953401b8016006c19f86a5006e19445cb8691154603a4030403780161a94422401b867e007479580e3222e358c00d8044803b01c400e8075006e11b2038c00b00ea00dc19b86a514a60e2201bc00b0d4a01c404c833700420e0c1c4827d067a001c38a82ad0de2181401b8135020e15cc0174071814e002a010c00b0d4a0084040406f8d060d049c4917f01ce2a8a011c00b00c64cb400886a5016a01bc0d6805500e2008c99540718016018c0088119200201c203ac0f7001501c60f580411ec1018e00580f700161a1433e932d0e62002c3529361169601ea00dc01b01b1017e363934a80b710cc597401b983601ac00d405982323d42028ce93214e01ac858403b866e018a01bc3370125006e8598fdd09e242ba00cc0191ed9005e05680068023002ca20864f09b608bc003805b0016136c001801b00220aac54f804103d640b2008c00b26fa006c00881eb050601043be4011802e01dc32b847f0036004401b800b26fa00ec028811300be01c402d84db00060aac54f8041204619ac02c8063107201d203bc47f003600dc005937d0076136c083868b113e016441c858d1a1a2a4c0208c14802f00dc005937d0076195c839801710720f9c2c640758b1a34342e640178036002c26d937d0cae016c01b803b000611fc0078071002e2d046048c2f096e2bca02dc00b26fa00dc01d800700b6182c01b810705a21d1c3e7865708fe016c29e800f0a82002c9be83a3006e006c038939f120a158202dc05b000d01c6089805109b6195c00d847f0696031411c839d076a029434484a080bf4adc062813e80b700dc0838b3500a900dea20800a803f007c19c8227172a07ba018c5571391006671c806b1edd002645080090031008e1c2833527760a5c8438349005d0066053808c8013041c011801d0d4e0cdc0bd80371d52038c15784dd09be4bdc018800900be02c421f80a30032016a02fcea927122a3a018c3370d4e0c4416e91cb0061008e083800b09be0cdc3538023070a3aa419b817b033a1a9c18c80e30cb5008e75480e30d4e0c6402f80230bc5016e025805a80630e2403180e104c600c2036c657001d016e021805a80d70f7409c406787be04e202ec3e10271013e1ed8138809b132409c404b89da0572022c5090089011e20580448087121c022401f9a1a01c2004c009003d00ee028803a806f066c54040358c9e2faa015c2c701ad00a6287804a804f4e2423e4017805e01544d2824313dd005603580288017002c00b400f8cfa0b0c02e400b801e011c00a8b7d006a483c40090eb24f2002c7718633009a477c62689a9181d005601a920f100243ac023800b001e02e4771801d15de001c00a8c07015e17647d592810115002e01380350cb200ac01b858b226e010c1558715222607ac0078333017201545778231014234342f2837d06f2002c5099382808700d401591370cb2162c01b805503d60c448414037845602e2015c0b9045600aa013c0b9045602e4013802b801201da007c007008e02e47718037009e003c0158faf04562ea2007c0b9008e3b8c01b800f008619e40278007006a07dc2678a57178a16f407e806d1779013e7718047006e003c021807c806f2bbc05c8047006e00d432c858b009e131c063404f9dc64dac08c8047017219e432c8f811ee20b2403683128097144403a403595de3b8c01a800f08ca012c05c804f0ca63b8c01a800f091a173c686805500ce021426590db1c85021677190931659019e02580b9009e194c01a848d0b9e198440090eb1dc61ef48c0850f21b6205494080448097013c32c804b00ce00d405c85c701120cbc027854b0552102c2bd897325e6194c0424067817200d4771800f0b8e022468682c91dc600d405c8653009e0154330880121d6019c5e9800700ae2cea033c0452502173c1c0404f817208ac05c80351dc6013c04885cf0cf22bbc036920f100243ac03390db08c24a042878045081625ca048c54b16c9019e01a86530172) (q (ReplayFast.packedGroup 6 0x18e456289a500822042001c10724d22812000c01700aa0014003805d0c720a7400c8143000618e4790800b0002313a005c339001604440078c08800718e45928f211682003458b869f23b900060008002801f000405e400d80020282005c001011d0016005801100ba005c02a829d0052003402680110052001c086800500b90036008800700ba005c0148055021a0a7400681ab000b0014510400d8022001c014810d001e003402c4009802e00e400b800912de001c00a80550bb200040168b7f00462432004c01100aa0a740af81190012001c08680170ac600140468f49031e17647aa401580ba176400b80070c722b6c4d240018002003a009c037001f001c02b800f0026001c00a801b16fe0444115802e8037005400880130b96003c04e800724d2041c1308fb301262194039802e802b00445cc8007158a005433f804128e1005605689a48027243400380550026222401c4013802201544868b99000e0a743fc86010d76006c502400f8022003c003800b021a046402a8601007202c4002808d1ea5002e02a800b000d003e0088024800301a4000400d83e20002005c60112dd00160538009000a001c005890d219e0d7c08787ed01e200c403e92651451002e031803d005e01243a18ba6800b04640f580411eb1000600e801100aa001c00086010025000600680510682003c0058043002a025c000846d003e081c17b80050c52152c2b8803313ad00160008005004d007e0008061016e161200ac04300160034028800f0682009c00a8035003e020423640158002018495e83008017009c0058071001e00040288341001a005422b8061004e079423a846d067e152c07180bd0b8e00ac638817d0186012c02384428017173c028800f00021a2c19c800b01f607ac2ba8b1504962b8c97440158002018401382c30e5615e4002400d804e01c40078001004e11b4006833f002a00ec01a8021040e025c019862907c6025c006833f00760794115804e80670004036807f0a961cf402f813e8043009c0078015006a003419f803b00020084036854b0afd008600080270962187a00fc0fb009d0056236800d067e026401d40138232007a007c00f0026005474b40138026005601380710b19004e013807127120044000800b0d1600840088119002a3dc4013807100224dac5f98033046a00fc029400f80aa01e401380710002003419f8097002604140078044802701e4032802700e200440008061096203540098b150432334402d404580ca4b9458a400f800201840228095001e00ea022c001061e4b8430f40158dc60052019c5d9001a17b4802401f811a285a00ac0b51e9500060138071003a0004022803308da025c19f806f009e172c04e817510ca2f4400f84850029017e2e58e1e80bb001c02bc0550c0200e2000c02700e2007423680550066007402b87f70682009c02e8081006a000202ec0fb0b1a2cba02dd07f00d641f202bc02700ae0fcc2c64057816600cc02b8c710115015e78780268067004401940519ab6009a027c1eb0082029481140338066010e038802680670074021936b276e16ec00380330121010e0138119098e3d2c042808d00a600fc24f879d0f9e017c0034027808644dc021802700ba4b92013c02700a207ac02740518b1a026a027c027008601dc340809b003a15d42b8805b05f20bdc065804101e5009e02b804300ee1a2404d92e5006e013c04482db004d013e0288043009e028c09e404f809e004403b868919a20f0421e847c80af0a04021405180a2019c02b8b9d17b90146064804301360074028821080cf010c03b86810136007402b81310106014601b833e8087026c02883f100860154028805d00ce28a401c80070bb200b2033c0550216010e0338055162a004c03b868b00860074008890d00ea02746f640758b7602340544043802201445cc805d00ce007402b81eb162a2b8c3d287ed104a01d42ec8f930bea143c0558511008612ea03acab515e2027c550405180ea01ec027c04f00a101ee00e80770d12072404d4075a022019c0088cd1010d019e00e809700ce00445cc828d0bb21fc402a8067051a16ec01c85bb002607ec00e8057224a0cf41a1807517a61cac05740758bb201d47c9850f0a22010c03d407590521aec2fb406780aa047c514805d806e01d202dc0571846445c261404f809e3a3c02e90a2809f013c0338e8c8003000402d40538002078a005c053001502d6000891a8163000412040ab800208b2053c0010de50296000811c814700044b8409b8ffe002a04bc0010865025617e800a812700045cf4091800229e2046c00109cd022e9e5800a8113000464f408580024dfa03ec439001501ee7c7800a80ef19d4005407590ea002a038c4e1001501a6335800a80c71a8c00540618ca2002a02bc64f00150116326800a807700041b04039800227ba01bc587001500d6334800a8053002453f4025801225a2011c679010100865fc8c70803716f42fc40198b7a3b52004c001002e00245c2801927ea006c1158c610b66174c9b581d680372e14596936b02850066000800b17322e1404d829d24f61dac3b4876f0ee243ac3e1801b18c219e429b902b0b622cb404a8fc900d206ac00c8530803728942fd9250803300a46218b9911a5002600b8ae08007025405d40018002004400b8a0e8003) (ReplayFast.packedGroup 1 0x10026002402a811f14510006000801700aa0014003805d0c7200640018055000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35195 : (runProg 6 (evenMask 217) (s35195,get4 s35195 0) p35195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h56 h63 h64 h76 h80 h84 h85 h90 h99 h104 h107 h110 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35195 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R (R Z7450 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z940,(R (R Z4847 u12 12) u76 76),Z940,Z940⟩,⟨Z1897,(R Z5566 u114 114),Z1897,Z1897⟩,⟨(R u57 Z2937 57),(R Z6644 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4122 u84 84),(R Z7693 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5019,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 Z2115 121),(R Z5858 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3195 126),Z6831,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4407,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R Z5196 u90 90),Z1390,Z1390⟩,⟨Z2336,(R Z6162 u52 52),Z2336,Z2336⟩,⟨Z3452,(R Z6964 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z4756 u12 12) u76 76) u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1654,(R Z5374 u90 90),Z1654,Z1654⟩,⟨(R Z2663 u99 99),Z6380,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3649,(R Z7168 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R Z7499 u52 52),(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4883 u12 12) u76 76) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,Z5627,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4182 u84 84),(R Z7740 u28 28),(R Z295 u69 69)⟩,⟨(R u56 Z1202 56),(R Z5068 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2166,Z5974,Z2166,Z2166⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6856 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z493,Z4498,Z493,Z493⟩,⟨(R u85 Z1475 85),Z5254,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u107 Z2434 107),Z6212,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,(R Z7009 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4776 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1706 u99 99),Z5419,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2744 u21 21) u61 61),Z6434,(R (R Z2744 u21 21) u61 61),(R (R Z2744 u21 21) u61 61)⟩,⟨Z3715,Z7244,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3986 u12 12) u76 76) u90 90),(R Z7548 u99 99),(R u65 Z62 65)⟩,⟨Z1095,(R Z4919 u84 84),Z1095,Z1095⟩,⟨Z1969,Z5703,Z1969,Z1969⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6745,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4259 u90 90),Z7772,(R u71 Z322 71)⟩,⟨(R u57 Z1253 57),(R Z5105 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6020,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨Z621,Z4635,Z621,Z621⟩,⟨Z1555,(R Z5299 u114 114),Z1555,Z1555⟩,⟨(R u57 Z2512 57),Z6277,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,(R Z7061 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u114 114),Z5465,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u62 Z2789 62),Z6530,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3760,(R Z7293 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4025 u12 12) u76 76) u114 114),(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,Z4969,Z1116,Z1116⟩,⟨(R u104 Z2058 104),(R Z5775 u114 114),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6783 u28 28) u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4326,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5151 u84 84) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2276 107),Z6068,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3388,Z6924,Z3388,Z3388⟩⟩,⟨⟨Z653,(R (R Z4737 u12 12) u76 76),Z653,Z653⟩,⟨(R Z1603 u127 127),(R (R Z5334 u90 90) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2586 u52 52),(R Z6325 u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3608,(R Z7093 u52 52),Z3608,Z3608⟩⟩,⟨⟨Z882,(R (R (R Z4820 u12 12) u76 76) u114 114),Z882,Z882⟩,⟨Z1833,Z5510,Z1833,Z1833⟩,⟨Z2863,Z6588,Z2863,Z2863⟩,⟨Z3805,(R Z7379 u99 99),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,(R (R Z7461 u80 80) u99 99),(R u1 Z12 1)⟩,⟨Z961,(R (R Z4857 u12 12) u76 76),Z961,Z961⟩,⟨Z1903,(R Z5573 u114 114),Z1903,Z1903⟩,⟨(R u57 Z2945 57),Z6660,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z268,(R Z4131 u84 84),(R Z7705 u99 99),Z268⟩,⟨(R u71 Z1174 71),Z5038,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5910,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),Z6838,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z446,Z4431,Z446,Z446⟩,⟨Z1427,(R (R Z5202 u90 90) u114 114),Z1427,Z1427⟩,⟨(R Z2345 u110 110),(R Z6174 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3458,Z6984,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u80 80),(R Z5380 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6400,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3663,(R (R Z7192 u28 28) u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R Z7515 u99 99),(R u65 Z33 65)⟩,⟨(R u85 Z1056 85),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z1947 u40 40),Z5634,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u121 Z2961 121),Z6723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4199,(R Z7745 u28 28),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),(R (R Z5074 u84 84) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u110 110),Z5986,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6862,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4523,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u85 Z1487 85),Z5266,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2454,Z6230,Z2454,Z2454⟩,⟨Z3515,(R (R Z7020 u52 52) u99 99),Z3515,Z3515⟩⟩,⟨⟨Z773,(R (R Z4780 u12 12) u76 76),Z773,Z773⟩,⟨Z1723,(R Z5425 u114 114),Z1723,Z1723⟩,⟨(R u85 Z2758 85),(R Z6444 u52 52),(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨Z3732,(R Z7253 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3997 u12 12) u76 76),(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z4938 u90 90),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u7 Z1992 7),(R Z5732 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6753,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4271 u90 90),(R Z7796 u52 52),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5111 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z6028,Z2253,Z2253⟩,⟨Z3355,Z6897,Z3355,Z3355⟩⟩,⟨⟨Z629,Z4658,Z629,Z629⟩,⟨(R u63 Z1566 63),(R Z5314 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2522 57),Z6292,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3569,(R Z7071 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4803 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u114 114),Z5471,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u126 Z2807 126),(R Z6536 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3775,(R (R Z7300 u80 80) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4034 u12 12) u76 76),Z7608,(R Z162 u12 12)⟩,⟨Z1128,Z4977,Z1128,Z1128⟩,⟨(R u104 Z2071 104),(R Z5824 u114 114),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3114,(R Z6796 u28 28),Z3114,Z3114⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4346 u114 114),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1369,(R Z5168 u84 84),Z1369,Z1369⟩,⟨Z2285,Z6092,Z2285,Z2285⟩,⟨Z3415,Z6929,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4741 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,(R Z5342 u90 90),Z1614,Z1614⟩,⟨Z2632,(R Z6346 u80 80),Z2632,Z2632⟩,⟨Z3614,(R Z7121 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4826 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1857 104),(R Z5515 u114 114),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2874 u120 120),Z6600,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨Z3823,(R (R Z7413 u28 28) u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,(R (R (R Z7472 u52 52) u80 80) u99 99),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z4863 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z5606,Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z6694 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z287,(R Z4142 u84 84),(R Z7715 u99 99),Z287⟩,⟨Z1187,Z5047,Z1187,Z1187⟩,⟨Z2136,Z5956,Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R Z6842 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4446 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5216 u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2404 63),Z6192,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,(R Z6990 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5397 u90 90) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6410 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3674,Z7202,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3973 u12 12) u76 76),(R Z7523 u28 28),(R u1 Z37 1)⟩,⟨(R u85 Z1067 85),(R (R Z4896 u12 12) u76 76),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u104 Z1951 104),(R Z5641 u114 114),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2965,(R Z6733 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z308 7),Z4223,(R (R Z7750 u28 28) u99 99),(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5081 u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2219 107),Z5994,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3321,(R Z6883 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u107 Z538 107),Z4539,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1535 126),Z5275,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6244,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3531,Z7031,Z3531,Z3531⟩⟩,⟨⟨Z782,(R (R (R Z4786 u12 12) u76 76) u90 90),Z782,Z782⟩,⟨Z1732,Z5431,Z1732,Z1732⟩,⟨Z2772,Z6502,Z2772,Z2772⟩,⟨Z3738,(R Z7265 u99 99),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4006 u12 12) u76 76),Z7587,(R u65 Z70 65)⟩,⟨(R u85 Z1106 85),(R (R Z4946 u90 90) u114 114),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u7 Z1997 7),(R Z5741 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z6760,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,(R (R Z4291 u90 90) u114 114),(R (R Z7828 u52 52) u99 99),Z334⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5121 u84 84) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6036,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3373,(R Z6907 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z641,(R Z4679 u114 114),Z641,Z641⟩,⟨Z1581,(R Z5320 u90 90),Z1581,Z1581⟩,⟨(R u121 Z2550 121),(R Z6306 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z7078 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z869,(R (R Z4809 u12 12) u76 76),Z869,Z869⟩,⟨Z1788,Z5486,Z1788,Z1788⟩,⟨(R u56 Z2826 56),(R Z6554 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3782,(R Z7322 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4055,(R (R Z7616 u52 52) u99 99),(R Z166 u12 12)⟩,⟨(R u7 Z1139 7),Z4986,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5833,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3118,(R Z6804 u52 52),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z398 1),Z4363,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5178 u84 84) u114 114),Z1375,Z1375⟩,⟨Z2310,(R Z6112 u80 80),Z2310,Z2310⟩,⟨Z3427,(R (R Z6936 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z683,(R (R Z4746 u12 12) u76 76),Z683,Z683⟩,⟨Z1633,(R Z5347 u90 90),Z1633,Z1633⟩,⟨Z2643,Z6360,Z2643,Z2643⟩,⟨Z3619,(R (R Z7135 u28 28) u52 52),Z3619,Z3619⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4833 u12 12) u76 76),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u104 Z1863 104),(R Z5526 u114 114),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u56 Z2882 56),Z6616,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3829,(R (R Z7434 u28 28) u80 80),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,Z7490,(R u65 Z21 65)⟩,⟨Z976,(R (R (R Z4877 u12 12) u76 76) u114 114),Z976,Z976⟩,⟨(R Z1922 u69 69),Z5612,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2953 121),Z6708,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z291,(R Z4162 u84 84),(R Z7732 u52 52),Z291⟩,⟨Z1196,(R Z5063 u84 84),Z1196,Z1196⟩,⟨(R Z2159 u46 46),Z5964,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3231 63),(R Z6847 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4462,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5237,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6202,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,(R Z6997 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4771 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R Z5406 u90 90) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2731,Z6420,Z2731,Z2731⟩,⟨Z3708,Z7219,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7530 u28 28),(R u1 Z41 1)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z4908 u84 84),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1960,Z5683,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4237,(R (R Z7764 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5086 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2234 107),(R Z6004 u99 99),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩,⟨⟨Z606,Z4582,Z606,Z606⟩,⟨(R u126 Z1546 126),Z5290,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2497 104),Z6264,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3546,Z7054,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1749,Z5439,Z1749,Z1749⟩,⟨(R u62 Z2781 62),Z6512,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,(R Z7274 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4018 u12 12) u76 76),(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1110 85),Z4961,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u71 Z2018 71),Z5766,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z6771,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R Z4307 u90 90),(R Z7851 u52 52),(R u7 Z339 7)⟩,⟨Z1341,(R Z5130 u84 84),Z1341,Z1341⟩,⟨(R u107 Z2270 107),Z6048,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨(R Z649 u69 69),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1591,(R Z5327 u90 90),Z1591,Z1591⟩,⟨(R Z2581 u52 52),(R Z6314 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3593,Z7084,Z3593,Z3593⟩⟩,⟨⟨Z877,(R (R Z4815 u12 12) u76 76),Z877,Z877⟩,⟨Z1818,(R Z5497 u114 114),Z1818,Z1818⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6572,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3787,Z7349,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4079,(R Z7632 u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5006 u114 114),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6814,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5185 u84 84),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6136,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R Z6942 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1641,(R Z5365 u90 90),Z1641,Z1641⟩,⟨Z2652,Z6370,Z2652,Z2652⟩,⟨Z3642,Z7149,Z3642,Z3642⟩⟩,⟨⟨Z922,(R (R Z4839 u12 12) u76 76),Z922,Z922⟩,⟨Z1876,Z5544,Z1876,Z1876⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),Z6628,(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩,⟨Z3833,(R (R Z7444 u28 28) u80 80),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R (R (R Z7451 u28 28) u52 52) u80 80),(R u1 Z5 1)⟩,⟨Z942,(R (R Z4849 u12 12) u76 76),Z942,Z942⟩,⟨Z1899,Z5567,Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R (R Z6646 u52 52) u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5031,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 Z2117 121),Z5864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6832 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4415,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z5198 u90 90),Z1391,Z1391⟩,⟨Z2339,(R Z6164 u52 52),Z2339,Z2339⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩,⟨⟨Z705,(R (R (R Z4757 u12 12) u76 76) u84 84),Z705,Z705⟩,⟨(R Z1655 u80 80),(R Z5375 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2664 u99 99),Z6386,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3651,(R Z7178 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R Z7512 u28 28),(R u65 Z27 65)⟩,⟨(R u85 Z1051 85),(R (R Z4884 u12 12) u76 76),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1934,Z5630,Z1934,Z1934⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4183 u84 84),(R (R Z7741 u28 28) u99 99),(R Z296 u69 69)⟩,⟨Z1203,(R Z5069 u84 84),Z1203,Z1203⟩,⟨Z2171,Z5976,Z2171,Z2171⟩,⟨(R u126 Z3302 126),Z6857,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4499,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1476,Z5256,Z1476,Z1476⟩,⟨(R u107 Z2438 107),Z6224,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,Z7012,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4777 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨Z2748,Z6436,Z2748,Z2748⟩,⟨Z3725,(R Z7248 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3990 u12 12) u76 76),Z7561,(R u65 Z63 65)⟩,⟨(R (R Z1098 u21 21) u30 30),(R Z4921 u90 90),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R Z1975 u110 110),(R Z5711 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3020 57),(R Z6746 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4263 u90 90),Z7773,(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z5108 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6022 u52 52),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨(R u63 Z1557 63),(R Z5301 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2515 57),Z6284,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3564,Z7064,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5466,Z1760,Z1760⟩,⟨(R u62 Z2790 62),Z6532,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3762,(R Z7294 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4026 u12 12) u76 76) u114 114),Z7601,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z4972,Z1118,Z1118⟩,⟨(R u104 Z2061 104),(R Z5777 u114 114),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3104,(R Z6785 u80 80),Z3104,Z3104⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4339,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1364 u28 28),(R Z5153 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2279,(R Z6074 u99 99),Z2279,Z2279⟩,⟨Z3390,(R Z6925 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z654,(R (R Z4738 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1604 u127 127),(R Z5338 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2613,(R Z6328 u80 80),Z2613,Z2613⟩,⟨Z3609,Z7096,Z3609,Z3609⟩⟩,⟨⟨Z884,(R (R Z4821 u12 12) u76 76),Z884,Z884⟩,⟨(R (R Z1844 u40 40) u52 52),Z5511,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2864,Z6592,Z2864,Z2864⟩,⟨Z3806,Z7384,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,(R Z7464 u80 80),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z4860 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z5575 u114 114),Z1905,Z1905⟩,⟨(R u57 Z2946 57),Z6664,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z269,(R Z4135 u84 84),Z7708,Z269⟩,⟨(R u71 Z1175 71),Z5040,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5926 u99 99),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3203 126),(R Z6839 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z450,Z4439,Z450,Z450⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5204 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2346 u110 110),(R Z6176 u80 80),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3469,(R Z6985 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R (R Z5391 u90 90) u114 114),Z1659,Z1659⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6406,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3670,(R Z7194 u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,Z7518,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1058 85),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5636,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u121 Z2962 121),(R Z6724 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4203,(R (R Z7746 u28 28) u52 52),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5075 u84 84) u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2186,Z5988,Z2186,Z2186⟩,⟨Z3317,(R Z6865 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z519 u43 43),Z4527,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u85 Z1490 85),Z5269,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2461,Z6232,Z2461,Z2461⟩,⟨Z3527,Z7023,Z3527,Z3527⟩⟩,⟨⟨Z774,(R (R Z4782 u12 12) u76 76),Z774,Z774⟩,⟨Z1724,Z5426,Z1724,Z1724⟩,⟨(R u85 Z2761 85),Z6448,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨Z3733,(R Z7254 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3998 u12 12) u76 76),(R Z7581 u99 99),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z4940 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1993 7),Z5736,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6754 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4275 u90 90),(R (R Z7801 u52 52) u99 99),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5117 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6029,Z2254,Z2254⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨Z631,Z4659,Z631,Z631⟩,⟨(R u63 Z1568 63),(R Z5316 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2544 121),(R Z6294 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R (R Z7072 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R (R Z4806 u12 12) u76 76),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R Z1764 u114 114),(R Z5482 u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u126 Z2818 126),(R Z6538 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3776,(R Z7303 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4035 u12 12) u76 76),Z7609,(R Z163 u12 12)⟩,⟨Z1129,Z4983,Z1129,Z1129⟩,⟨(R u104 Z2074 104),(R Z5826 u114 114),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3115,Z6798,Z3115,Z3115⟩⟩,⟨⟨Z387,(R Z4347 u114 114),Z387,Z387⟩,⟨Z1370,(R Z5170 u84 84),Z1370,Z1370⟩,⟨(R Z2294 u76 76),(R Z6094 u52 52),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3422,Z6931,Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4743 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5344 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6348 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,(R Z7128 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4828 u12 12) u76 76),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1860,Z5516,Z1860,Z1860⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6602 u99 99),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z3826,(R (R Z7416 u80 80) u99 99),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R Z7483 u80 80),(R u1 Z17 1)⟩,⟨Z969,(R (R Z4864 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1919 u69 69),Z5609,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2950 121),Z6698,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z288,(R Z4147 u84 84),(R (R Z7716 u52 52) u99 99),Z288⟩,⟨(R u56 Z1191 56),Z5049,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2140,Z5958,Z2140,Z2140⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6844 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z473,(R Z4447 u114 114),Z473,Z473⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5218,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u63 Z2415 63),(R Z6194 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3473,(R Z6992 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1674 1),(R Z5399 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6412 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3675,Z7207,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3974 u12 12) u76 76),(R (R Z7524 u28 28) u99 99),(R u1 Z38 1)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z4899 u12 12) u76 76),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u104 Z1953 104),Z5648,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6734,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4226,(R (R Z7751 u28 28) u99 99),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2222 107),Z5996,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3322,Z6884,Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),Z4546,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1536 126),Z5285,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6252,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3533,Z7039,Z3533,Z3533⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z5433,Z1734,Z1734⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6504,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3739,Z7268,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4007 u12 12) u76 76),(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨(R u85 Z1107 85),(R Z4950 u90 90),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5748,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6762 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4297 u90 90),Z7837,(R u7 Z335 7)⟩,⟨(R Z1312 u28 28),(R Z5122 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6038,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨Z644,(R Z4686 u114 114),Z644,Z644⟩,⟨Z1582,(R (R Z5321 u90 90) u114 114),Z1582,Z1582⟩,⟨(R u121 Z2551 121),(R Z6308 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3579,(R (R Z7080 u52 52) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z873,(R (R Z4811 u12 12) u76 76),Z873,Z873⟩,⟨(R Z1789 u43 43),(R Z5488 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z6562 u28 28) u52 52),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3783,Z7328,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4067,(R Z7621 u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z4987,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5838 u114 114),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3119,(R Z6808 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z415 65),Z4369,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5179 u84 84) u114 114),Z1376,Z1376⟩,⟨Z2313,Z6114,Z2313,Z2313⟩,⟨Z3428,(R Z6937 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z684,(R (R Z4747 u12 12) u76 76),Z684,Z684⟩,⟨Z1634,(R Z5348 u90 90),Z1634,Z1634⟩,⟨Z2644,(R Z6362 u28 28),Z2644,Z2644⟩,⟨Z3620,(R Z7138 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4834 u12 12) u76 76),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1864,Z5535,Z1864,Z1864⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),Z6620,(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,⟨Z3830,(R (R Z7437 u80 80) u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z982,(R (R Z4878 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1923 u69 69),Z5613,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2954 121),(R Z6710 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z292,(R Z4163 u84 84),(R (R Z7734 u28 28) u99 99),Z292⟩,⟨(R u56 Z1197 56),(R Z5065 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2160,Z5968,Z2160,Z2160⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6849 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4486,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5241 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R Z6206 u99 99),Z2429,Z2429⟩,⟨Z3500,(R Z7002 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4772 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5410 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2740 u61 61),(R Z6422 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3710,(R Z7220 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7537 u52 52),(R u1 Z42 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z4914 u84 84),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u104 Z1962 104),Z5685,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6740,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4239,(R Z7765 u28 28),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R Z5088 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6006,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3335,Z6888,Z3335,Z3335⟩⟩,⟨⟨Z609,Z4583,Z609,Z609⟩,⟨(R Z1547 u90 90),(R Z5292 u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6266 u99 99),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3547,Z7055,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6518,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3757,(R Z7275 u99 99),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4019 u12 12) u76 76),(R Z7593 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1112 85),Z4964,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u71 Z2019 71),(R Z5768 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6772 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4315,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1352,(R Z5146 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2271 107),Z6052,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3384,Z6919,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4734 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1600,(R Z5329 u90 90),Z1600,Z1600⟩,⟨(R Z2582 u52 52),(R Z6316 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3594,(R Z7088 u99 99),Z3594,Z3594⟩⟩,⟨⟨Z878,(R (R Z4816 u12 12) u76 76),Z878,Z878⟩,⟨Z1820,Z5499,Z1820,Z1820⟩,⟨(R u56 Z2831 56),(R Z6574 u99 99),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3789,(R Z7354 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4091,(R Z7688 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5010,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6816 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4391,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,(R Z5188 u84 84),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6142 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,Z6951,Z3445,Z3445⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z4753 u12 12) u76 76) u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1643,(R Z5366 u90 90),Z1643,Z1643⟩,⟨Z2657,Z6372,Z2657,Z2657⟩,⟨Z3644,(R Z7154 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z926,(R (R Z4842 u12 12) u76 76),Z926,Z926⟩,⟨Z1879,(R Z5545 u114 114),Z1879,Z1879⟩,⟨(R u57 Z2933 57),(R Z6632 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3835,(R (R Z7445 u28 28) u80 80),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R (R Z7452 u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z943,(R (R (R Z4853 u12 12) u76 76) u114 114),Z943,Z943⟩,⟨Z1900,Z5570,Z1900,Z1900⟩,⟨(R u57 Z2940 57),(R (R Z6648 u52 52) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,(R (R Z4127 u84 84) u90 90),(R Z7696 u28 28),Z247⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5034,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2119 121),Z5890,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3199 126),Z6835,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,Z4422,Z436,Z436⟩,⟨Z1392,(R Z5200 u90 90),Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z6166,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3455,Z6967,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u80 80),(R (R Z5376 u90 90) u114 114),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2665 u99 99),Z6392,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3656,(R Z7181 u99 99),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7513,(R u65 Z31 65)⟩,⟨(R u85 Z1053 85),(R (R Z4885 u12 12) u76 76),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1943,(R Z5632 u114 114),Z1943,Z1943⟩,⟨(R u121 Z2959 121),(R Z6716 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4191 u90 90),(R Z7742 u28 28),(R Z297 u69 69)⟩,⟨Z1210,(R Z5071 u84 84),Z1210,Z1210⟩,⟨Z2177,Z5978,Z2177,Z2177⟩,⟨(R u126 Z3303 126),Z6859,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4506,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u85 Z1481 85),(R Z5262 u114 114),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u107 Z2440 107),(R Z6226 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3509,(R Z7016 u99 99),Z3509,Z3509⟩⟩,⟨⟨Z761,(R (R (R Z4778 u12 12) u76 76) u114 114),Z761,Z761⟩,⟨Z1713,Z5421,Z1713,Z1713⟩,⟨(R u85 Z2752 85),Z6440,(R u85 Z2752 85),(R u85 Z2752 85)⟩,⟨Z3727,(R Z7249 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3994 u12 12) u76 76),Z7565,(R u65 Z64 65)⟩,⟨(R Z1099 u21 21),(R Z4931 u114 114),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z1977,Z5715,Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z6749 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4266 u90 90),(R Z7778 u99 99),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R (R Z5109 u84 84) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6024 u52 52),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3352,(R Z6894 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z626,(R Z4650 u114 114),Z626,Z626⟩,⟨(R u63 Z1560 63),Z5308,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2516 57),(R Z6286 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,(R Z7068 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z4799 u12 12) u76 76),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1761 u114 114),(R Z5467 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u62 Z2792 62),(R Z6533 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3763,(R (R Z7297 u28 28) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4030 u12 12) u76 76),(R Z7603 u52 52),Z141⟩,⟨Z1119,(R Z4973 u114 114),Z1119,Z1119⟩,⟨(R u104 Z2067 104),Z5784,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3106,(R (R Z6786 u80 80) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z366 71),Z4342,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5155 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,(R Z6076 u99 99),Z2280,Z2280⟩,⟨Z3412,Z6926,Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R Z4739 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1605 u127 127),(R Z5340 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2626,(R Z6340 u80 80),Z2626,Z2626⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z885,(R (R Z4822 u12 12) u76 76),Z885,Z885⟩,⟨(R u104 Z1855 104),Z5513,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6594 u52 52),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨Z3808,(R (R Z7404 u80 80) u99 99),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R (R Z7466 u52 52) u80 80),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R Z4861 u12 12) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1909,Z5590,Z1909,Z1909⟩,⟨(R u57 Z2947 57),(R Z6666 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R Z4138 u84 84),Z7709,Z270⟩,⟨Z1182,(R Z5043 u114 114),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5942,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z6840 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z459,Z4442,Z459,Z459⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5206 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2347,Z6180,Z2347,Z2347⟩,⟨Z3470,Z6986,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5393 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6408,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3671,(R (R Z7195 u80 80) u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7520 u52 52),Z35⟩,⟨(R u85 Z1060 85),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R Z1949 u46 46),(R Z5638 u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2963 121),Z6727,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4211,(R Z7747 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5078 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2187 u110 110),(R Z5990 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3318,Z6870,Z3318,Z3318⟩⟩,⟨⟨Z531,(R Z4531 u114 114),Z531,Z531⟩,⟨Z1496,(R Z5271 u114 114),Z1496,Z1496⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6236 u80 80),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3528,Z7024,Z3528,Z3528⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1726,Z5427,Z1726,Z1726⟩,⟨(R u85 Z2764 85),(R Z6494 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨Z3735,(R (R Z7255 u28 28) u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3999 u12 12) u76 76),Z7584,(R u65 Z68 65)⟩,⟨(R u85 Z1103 85),(R Z4941 u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u7 Z1995 7),(R Z5738 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6756,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4283 u90 90),Z7812,(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z5119 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2256,Z6030,Z2256,Z2256⟩,⟨Z3359,(R Z6899 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z632,Z4666,Z632,Z632⟩,⟨Z1574,(R Z5317 u90 90),Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R Z6296 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z7073 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1771,Z5483,Z1771,Z1771⟩,⟨(R (R Z2821 u114 114) u120 120),(R (R Z6542 u28 28) u99 99),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,⟨Z3778,(R (R Z7305 u52 52) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4042 u12 12) u76 76),(R Z7614 u99 99),Z164⟩,⟨(R u7 Z1135 7),Z4984,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5828,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3116,(R Z6799 u99 99),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z389 1),Z4350,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5172 u84 84) u114 114),Z1372,Z1372⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨Z3424,(R Z6932 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4744 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5345 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6352,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,(R Z7129 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z4830 u12 12) u76 76),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u104 Z1861 104),Z5517,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6604 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3827,(R Z7419 u80 80),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R (R Z7484 u52 52) u80 80),(R u1 Z18 1)⟩,⟨Z971,(R (R Z4866 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1920 u69 69),Z5610,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2951 121),Z6700,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z289,(R Z4151 u84 84),Z7727,Z289⟩,⟨Z1193,(R Z5058 u84 84),Z1193,Z1193⟩,⟨Z2151,Z5960,Z2151,Z2151⟩,⟨(R u63 Z3229 63),(R Z6845 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z484,Z4450,Z484,Z484⟩,⟨Z1447,Z5220,Z1447,Z1447⟩,⟨(R u63 Z2417 63),Z6198,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3488,(R (R Z6994 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4769 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),(R Z5401 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2719,Z6416,Z2719,Z2719⟩,⟨Z3677,Z7211,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3975 u12 12) u76 76),(R Z7528 u28 28),(R u1 Z39 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z4904 u84 84),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u104 Z1954 104),(R Z5666 u114 114),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6735,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R (R (R Z7752 u28 28) u52 52) u99 99),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z5083 u84 84) u90 90),Z1235,Z1235⟩,⟨(R u107 Z2225 107),Z5998,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3323,Z6885,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4562,Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5286 u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2485 104),(R Z6256 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3534,Z7045,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R (R Z4788 u12 12) u76 76) u90 90),Z811,Z811⟩,⟨Z1740,Z5435,Z1740,Z1740⟩,⟨(R u62 Z2777 62),(R Z6506 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3741,Z7269,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4010 u12 12) u76 76),(R Z7589 u28 28),Z88⟩,⟨(R u85 Z1108 85),Z4959,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5762 u114 114),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z3059 121),(R Z6764 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4299 u90 90),(R Z7842 u52 52),(R u7 Z336 7)⟩,⟨(R Z1313 u30 30),(R Z5123 u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6040,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3376,Z6913,Z3376,Z3376⟩⟩,⟨⟨(R Z646 u69 69),(R Z4687 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1584,(R Z5323 u90 90),Z1584,Z1584⟩,⟨(R Z2556 u114 114),(R (R Z6310 u28 28) u80 80),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3589,(R Z7081 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z875,(R (R Z4813 u12 12) u76 76),Z875,Z875⟩,⟨(R Z1790 u43 43),Z5490,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u56 Z2828 56),(R Z6566 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3784,(R Z7346 u99 99),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4069,Z7627,(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),Z4989,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5839 u114 114),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3120,Z6810,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z418 65),Z4371,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R (R Z5181 u84 84) u114 114),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),Z6120,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R (R Z6939 u80 80) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z686,(R (R Z4749 u12 12) u76 76),Z686,Z686⟩,⟨Z1637,(R Z5350 u90 90),Z1637,Z1637⟩,⟨Z2646,(R Z6364 u28 28),Z2646,Z2646⟩,⟨Z3633,(R Z7145 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z917,(R (R Z4836 u12 12) u76 76),Z917,Z917⟩,⟨(R Z1868 u99 99),(R Z5536 u114 114),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6622 u52 52),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,⟨Z3831,(R Z7440 u80 80),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7494 u99 99),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4879 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1924,Z5615,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6712 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z293,(R (R Z4167 u84 84) u114 114),(R Z7737 u28 28),Z293⟩,⟨(R u56 Z1200 56),(R Z5066 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2161 u46 46),(R Z5970 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6852,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4490 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),Z5245,(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨Z2431,(R Z6208 u99 99),Z2431,Z2431⟩,⟨Z3501,Z7003,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4773 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5413 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u21 21) u61 61),(R Z6424 u99 99),(R (R Z2741 u21 21) u61 61),(R (R Z2741 u21 21) u61 61)⟩,⟨Z3712,Z7223,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3982 u12 12) u76 76),Z7542,(R u1 Z44 1)⟩,⟨Z1076,(R (R Z4915 u84 84) u114 114),Z1076,Z1076⟩,⟨(R u104 Z1963 104),(R Z5687 u114 114),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6741 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R (R Z7768 u28 28) u52 52),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R (R Z5096 u84 84) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6008,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3337,Z6890,Z3337,Z3337⟩⟩,⟨⟨Z615,Z4623,Z615,Z615⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨Z2507,(R Z6268 u99 99),Z2507,Z2507⟩,⟨Z3548,(R Z7058 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R Z5458 u114 114),Z1753,Z1753⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6524,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3758,Z7287,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4022 u12 12) u76 76),(R Z7594 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z4966,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6773,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4318,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5149 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2273 107),Z6060,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u69 69),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1601 u127 127),(R Z5330 u90 90),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2584 u52 52),(R (R Z6322 u80 80) u99 99),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3595,Z7089,Z3595,Z3595⟩⟩,⟨⟨Z879,(R (R Z4818 u12 12) u76 76),Z879,Z879⟩,⟨Z1822,Z5504,Z1822,Z1822⟩,⟨(R u63 Z2836 63),(R Z6576 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3801,(R (R Z7355 u28 28) u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4107,(R Z7689 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5013,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z5853 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6817,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4394,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5193 u90 90),Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z6145,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3446,Z6955,Z3446,Z3446⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1650,(R (R Z5367 u90 90) u114 114),Z1650,Z1650⟩,⟨(R Z2660 u99 99),(R Z6374 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3645,(R Z7155 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z928,(R (R (R Z4843 u12 12) u76 76) u114 114),Z928,Z928⟩,⟨Z1885,Z5549,Z1885,Z1885⟩,⟨(R u57 Z2935 57),(R Z6638 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3837,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R (R Z7454 u80 80) u99 99),(R u1 Z7 1)⟩,⟨Z958,(R (R Z4854 u12 12) u76 76),Z958,Z958⟩,⟨Z1902,(R Z5572 u114 114),Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z6652 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z267,(R Z4130 u84 84),(R Z7703 u52 52),Z267⟩,⟨(R u71 Z1172 71),(R Z5036 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5894 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z6837 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,Z4427,Z440,Z440⟩,⟨Z1393,(R Z5201 u90 90),Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z6172,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3456,(R Z6969 u52 52),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u80 80),(R Z5378 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2700,(R Z6394 u52 52),Z2700,Z2700⟩,⟨Z3661,Z7184,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7514,(R u65 Z32 65)⟩,⟨(R u85 Z1054 85),(R (R Z4887 u12 12) u76 76),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5633,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u121 Z2960 121),(R Z6721 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4195,(R Z7744 u28 28),(R Z298 u69 69)⟩,⟨Z1222,(R (R Z5073 u84 84) u90 90),Z1222,Z1222⟩,⟨(R Z2183 u110 110),Z5980,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3306 126),(R Z6861 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4515,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1485,Z5264,Z1485,Z1485⟩,⟨(R Z2451 u127 127),(R Z6228 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3512,(R Z7018 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z762,(R (R Z4779 u12 12) u76 76),Z762,Z762⟩,⟨Z1718,Z5423,Z1718,Z1718⟩,⟨(R u85 Z2755 85),(R Z6442 u52 52),(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨Z3729,(R (R Z7250 u28 28) u99 99),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3995 u12 12) u76 76),(R Z7566 u52 52),(R u65 Z65 65)⟩,⟨(R (R Z1100 u21 21) u30 30),(R Z4937 u90 90),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R u7 Z1990 7),Z5730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6750,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4267 u90 90),(R Z7792 u52 52),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5110 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6026,Z2242,Z2242⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z628,Z4654,Z628,Z628⟩,⟨Z1564,(R Z5313 u90 90),Z1564,Z1564⟩,⟨(R u57 Z2518 57),(R Z6288 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7069 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4800 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u114 114),Z5469,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u126 Z2806 126),(R Z6534 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3764,(R Z7298 u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4031 u12 12) u76 76),(R Z7605 u99 99),Z160⟩,⟨Z1121,Z4975,Z1121,Z1121⟩,⟨(R u104 Z2069 104),(R Z5817 u114 114),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3107,(R Z6789 u80 80),Z3107,Z3107⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4343,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1368,(R Z5167 u84 84),Z1368,Z1368⟩,⟨Z2282,Z6080,Z2282,Z2282⟩,⟨Z3413,Z6928,Z3413,Z3413⟩⟩,⟨⟨Z663,(R (R Z4740 u12 12) u76 76),Z663,Z663⟩,⟨Z1606,(R Z5341 u90 90),Z1606,Z1606⟩,⟨Z2631,(R (R Z6342 u52 52) u80 80),Z2631,Z2631⟩,⟨Z3613,(R Z7100 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z887,(R (R Z4824 u12 12) u76 76),Z887,Z887⟩,⟨(R u104 Z1856 104),Z5514,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6596 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨Z3809,(R (R Z7409 u52 52) u80 80),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R (R Z7470 u80 80) u99 99),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4862 u12 12) u76 76) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5602 u114 114),Z1911,Z1911⟩,⟨(R (R u57 Z2948 57) u61 61),Z6672,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z284,(R Z4139 u84 84),(R Z7714 u99 99),Z284⟩,⟨Z1184,(R Z5045 u114 114),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z5954,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4443,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5212,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3471,Z6988,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5395 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z6409 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3672,(R (R Z7200 u52 52) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3895 u12 12) u76 76),(R Z7522 u28 28),(R u1 Z36 1)⟩,⟨(R u85 Z1064 85),(R (R Z4894 u12 12) u76 76),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5639 u114 114),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u121 Z2964 121),Z6732,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R (R Z7748 u28 28) u99 99),(R u7 Z306 7)⟩,⟨(R Z1232 u120 120),(R (R Z5080 u84 84) u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2188 u110 110),(R Z5992 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3319,(R Z6879 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z535 107),Z4534,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1530 126),Z5273,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6240,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3530,Z7026,Z3530,Z3530⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1729,Z5429,Z1729,Z1729⟩,⟨Z2766,Z6500,Z2766,Z2766⟩,⟨Z3737,(R Z7258 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4002 u12 12) u76 76),(R Z7586 u52 52),(R u65 Z69 65)⟩,⟨(R u85 Z1105 85),(R Z4944 u90 90),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u7 Z1996 7),(R Z5739 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6757 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4286 u90 90),(R (R Z7821 u52 52) u99 99),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5120 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2259,Z6032,Z2259,Z2259⟩,⟨Z3372,Z6900,Z3372,Z3372⟩⟩,⟨⟨Z635,(R Z4674 u114 114),Z635,Z635⟩,⟨Z1580,(R Z5319 u90 90),Z1580,Z1580⟩,⟨(R u121 Z2548 121),(R Z6300 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R (R Z7075 u80 80) u99 99),Z3574,Z3574⟩⟩,⟨⟨Z864,(R (R Z4808 u12 12) u76 76),Z864,Z864⟩,⟨(R Z1787 u43 43),Z5484,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2825,(R (R Z6544 u28 28) u99 99),Z2825,Z2825⟩,⟨Z3780,Z7314,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4043 u12 12) u76 76),(R Z7615 u99 99),(R Z165 u12 12)⟩,⟨(R u7 Z1137 7),(R Z4985 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2078 104),Z5830,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3117,Z6802,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z5174 u84 84),Z1373,Z1373⟩,⟨Z2306,Z6108,Z2306,Z2306⟩,⟨Z3425,(R Z6933 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5346 u90 90) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z6358,Z2640,Z2640⟩,⟨Z3618,(R (R Z7130 u28 28) u99 99),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4832 u12 12) u76 76) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u104 Z1862 104),Z5519,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2877 u127 127),Z6614,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3828,(R (R Z7421 u52 52) u80 80),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R (R Z7486 u52 52) u80 80),(R u65 Z19 65)⟩,⟨Z973,(R (R Z4876 u12 12) u76 76),Z973,Z973⟩,⟨(R Z1921 u69 69),(R Z5611 u114 114),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2952 121),(R Z6702 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R Z4159 u84 84),(R Z7728 u52 52),Z290⟩,⟨(R u56 Z1195 56),(R Z5060 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2157 u46 46),Z5962,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3230 63),(R (R Z6846 u28 28) u52 52),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4455,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1459,(R Z5229 u114 114),Z1459,Z1459⟩,⟨(R Z2423 u43 43),Z6200,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3489,(R Z6995 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4770 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5404 u90 90) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2722,Z6418,Z2722,Z2722⟩,⟨Z3707,(R Z7217 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R Z7529 u28 28) u52 52),(R u1 Z40 1)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z4905 u84 84) u90 90),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1957,Z5668,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6737,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4231 u114 114),(R Z7755 u28 28),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R (R Z5084 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2228 107),(R Z6002 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R Z6886 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z603,Z4575,Z603,Z603⟩,⟨(R u126 Z1542 126),Z5288,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u104 Z2488 104),Z6260,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3545,(R Z7046 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z5437 u114 114),Z1743,Z1743⟩,⟨(R u62 Z2780 62),(R Z6508 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3752,(R Z7270 u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4011 u12 12) u76 76),(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1109 85),(R Z4960 u114 114),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5764,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4306 u90 90),(R Z7849 u52 52),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5125 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2269 107),(R Z6044 u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3378,(R Z6915 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z647 u69 69),Z4715,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1585,(R Z5325 u90 90),Z1585,Z1585⟩,⟨Z2566,(R (R Z6312 u28 28) u80 80),Z2566,Z2566⟩,⟨Z3591,Z7082,Z3591,Z3591⟩⟩,⟨⟨Z876,(R (R Z4814 u12 12) u76 76),Z876,Z876⟩,⟨(R Z1791 u43 43),(R Z5495 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u56 Z2829 56),(R Z6568 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3786,Z7347,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4071,(R Z7628 u52 52),(R Z190 u84 84)⟩,⟨(R u7 Z1149 7),Z4994,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5841 u114 114),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3121,(R Z6811 u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R Z5183 u84 84),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z6134,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z6940 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z695,(R (R (R Z4751 u12 12) u76 76) u84 84),Z695,Z695⟩,⟨Z1639,(R Z5355 u90 90),Z1639,Z1639⟩,⟨Z2648,Z6368,Z2648,Z2648⟩,⟨Z3635,Z7148,Z3635,Z3635⟩⟩,⟨⟨Z919,(R (R Z4838 u12 12) u76 76),Z919,Z919⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z6626,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,⟨Z3832,(R (R Z7442 u52 52) u80 80),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,Z7497,(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4881 u12 12) u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1930,(R Z5626 u114 114),Z1930,Z1930⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4171 u84 84),(R (R Z7739 u28 28) u52 52),(R Z294 u69 69)⟩,⟨(R u56 Z1201 56),(R (R Z5067 u84 84) u114 114),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R Z2162 u46 46),(R Z5972 u80 80),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6854 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4494,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5250,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R u107 Z2432 107),Z6209,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,(R Z7007 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4774 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5418,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u21 21) u61 61),Z6428,(R (R Z2743 u21 21) u61 61),(R (R Z2743 u21 21) u61 61)⟩,⟨Z3713,Z7240,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3983 u12 12) u76 76),(R Z7544 u52 52),(R u1 Z45 1)⟩,⟨Z1088,(R Z4917 u84 84),Z1088,Z1088⟩,⟨(R u104 Z1966 104),(R Z5696 u114 114),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4255 u90 90),(R Z7769 u99 99),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5102 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2238 107),Z6014,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z620,(R Z4627 u114 114),Z620,Z620⟩,⟨Z1554,Z5296,Z1554,Z1554⟩,⟨(R u57 Z2509 57),Z6272,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z7059,Z3550,Z3550⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6526 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3759,(R Z7290 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4023 u12 12) u76 76),(R (R Z7595 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,Z4968,Z1115,Z1115⟩,⟨(R u104 Z2057 104),(R Z5774 u114 114),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6775,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1359,(R Z5150 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2274 107),(R Z6064 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨Z652,(R (R Z4736 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1602 u127 127),(R Z5333 u90 90),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2585,(R (R Z6324 u80 80) u99 99),Z2585,Z2585⟩,⟨Z3596,Z7091,Z3596,Z3596⟩⟩,⟨⟨Z880,(R (R Z4819 u12 12) u76 76),Z880,Z880⟩,⟨Z1827,Z5509,Z1827,Z1827⟩,⟨(R u63 Z2839 63),Z6580,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3803,(R Z7370 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,(R (R Z7690 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5015 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5855 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z6829 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4399 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5195 u90 90),Z1389,Z1389⟩,⟨Z2334,Z6158,Z2334,Z2334⟩,⟨Z3451,(R Z6961 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1653 u80 80),(R Z5371 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2662 u99 99),(R Z6376 u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3647,(R (R Z7156 u52 52) u99 99),Z3647,Z3647⟩⟩,⟨⟨Z938,(R (R Z4845 u12 12) u76 76),Z938,Z938⟩,⟨Z1893,Z5561,Z1893,Z1893⟩,⟨(R u57 Z2936 57),(R Z6640 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3854,(R (R Z7449 u28 28) u80 80),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35195 ok35195)
