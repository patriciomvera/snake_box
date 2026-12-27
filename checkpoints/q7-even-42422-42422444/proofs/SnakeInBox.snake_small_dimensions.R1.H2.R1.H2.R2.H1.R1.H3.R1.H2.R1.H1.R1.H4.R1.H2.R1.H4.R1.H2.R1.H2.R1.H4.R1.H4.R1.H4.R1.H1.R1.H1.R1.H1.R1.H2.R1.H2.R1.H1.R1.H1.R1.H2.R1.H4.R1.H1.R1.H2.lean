import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 7010555475006696325162) (lf 57349)) (node (lf 11476967587) (lf 1035913683047710748) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1103478674856214536) (lf 14161600707) (lf 14161600707)) (node (lf 140752589668572) (lf 7305604284502109274124) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900799099506311300) (lf 3506553) (lf 936853182003937342) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1008911876090232872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035271) (lf 1103509463463952426) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857723248810) (lf 7305604288900155785236) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 12482723892) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 6272586621870053474326) (lf 7986798647) (lf 7986798647))) (node (node (lf 87421711769747) (lf 1008916274136809483) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276715) (lf 116560715481146) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 855785093397463048) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 8560199061995336056858) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1138823) (lf 3162443) (lf 1044936280431722544) (lf 1138823)) (node (lf 11544076450) (lf 8043645193033766928412) (lf 11544076450) (lf 11544076450)) (node (lf 117111747289221) (lf 134699570364428) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 828753600296828940) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 8560289157077627813956) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1035947767908483112) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175256455500821782538) (lf 16443179096) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449927759) (lf 6272640663966070390804) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 102263909990452) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 14227767348) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 7231799291609604079624) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 6494019608349008805910) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944730714125) (lf 14228217940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8265096213702441074752) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 7674728314962298044424) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522845) (lf 828759099465662500) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 936853188446388286) (lf 1409392645)) (node (lf 127005875298467) (lf 123155772080156) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512067) (lf 1103512760522489876) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 909828289194442764) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046280383705464964) (lf 918820090991050763) (lf 1044957166320730200) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 8486367059599694495788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1103509465611436106) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657385142991847472) (lf 7231916391796985692180) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 117108525670533) (lf 954863182198259723) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 9150422830154240180278) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 6125057697579801018376) (lf 14295916739) (lf 14295916739)) (node (lf 7449862207) (lf 8191246163922941165590) (lf 7449862207) (lf 7449862207))) (node (node (lf 253979) (lf 15435874315) (lf 253979) (lf 253979)) (node (lf 105015911309487) (lf 9150593976835685220424) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 8781587002582412951560) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 882795692824231972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3359079) (lf 114361558040656) (lf 1105927)) (node (lf 57727649128457) (lf 105557411659816) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 1103496268921569316) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 5682272796012252938260) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 119852807553035) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 126455380754476) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 6272523563778688778248) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7674728321559367811092) (lf 2023603) (lf 2023603))) (node (node (lf 188425) (lf 981886982677020730) (lf 188425) (lf 188425)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 7674593206973476683784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3482023) (lf 765696604954247194) (lf 3482023) (lf 3482023))) (node (node (lf 999903581552459926) (lf 1035913683047612444) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197695665) (lf 9150593983432754987092) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195679) (lf 666609716570521612) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 936849888703545382) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 909828291207708714) (lf 548869)) (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1103490769484300296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 8191048000041778364428) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3375485) (lf 7674737355146901635140) (lf 1138699)) (node (lf 24741897609229) (lf 13422362664) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1103489672657010736) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 6125057704176870785044) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 954857688331354156) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 954868679756480564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 7453151213295266594824) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 6125057705276382412822) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 13422911560) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221098) (lf 9150566947541339553850) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5973385289) (lf 936849886690279432) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 6494001601647080685604) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3375437) (lf 7674728336952530599984) (lf 1204363)) (node (lf 11544076420) (lf 109961632350236) (lf 11544076420) (lf 11544076420)) (node (lf 954873085387358340) (lf 1103472078591655956) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 128108608643239) (lf 828755799320117260) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 86321394720901) (lf 774704906874748956) (lf 8560226107782356140102) (lf 86321394720901)) (node (lf 130303739125901) (lf 15435874344) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410282221763) (lf 1103509464806129726) (lf 120410282221763) (lf 120410282221763)) (node (lf 7449976937) (lf 7231871355800711905300) (lf 7449976937) (lf 7449976937))) (node (node (lf 14161207443) (lf 116553870114827) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 1117012562409111604) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322191048) (lf 675614716802023432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 25502318700) (lf 7453277321781414592534) (lf 25502318700) (lf 25502318700))) (node (node (lf 103914386186389) (lf 1008926169741606923) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592303) (lf 9150566950839874437184) (lf 4362592303) (lf 4362592303)) (node (lf 121510733439131) (lf 7453376393276635529224) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293473) (lf 7453277329477995986980) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 891820490707484740) (lf 4630814725)) (node (lf 1035927981061849222) (lf 136349911810076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893165251) (lf 134702523662358) (lf 13893165251) (lf 13893165251)) (node (lf 8781695141208057757862) (lf 1044936278015803404) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 253963) (lf 981870486713761803) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 7822338316140471222316) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082829) (lf 1103509466014089296) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 855785094202769428) (lf 974931) (lf 974931))) (node (node (lf 116558232961156) (lf 1008906378532012043) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669463) (lf 105565330604086) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728659) (lf 7010501413119470108680) (lf 1728659) (lf 1728659)) (node (lf 210014103650366) (lf 8781559988681230073878) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2080595991) (lf 16644137080) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 8265096220299510841420) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305037) (lf 5534689831825006821388) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 1071946878650351652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3375473) (lf 130854232637528) (lf 581639)) (node (lf 90067113590792198824411146) (lf 837769590141796392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 1103475378334548006) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638249672) (lf 6493929535256949604372) (lf 15638249672) (lf 15638249672))) (node (node (lf 1695879) (lf 1105960) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 900819985864507444) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 7231754255613330292744) (lf 7449747535) (lf 7449747535)) (node (lf 1108019663920054450) (lf 7674755343157132083220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 729109) (lf 1035930178205564986) (lf 729109) (lf 729109)) (node (lf 16644513974) (lf 8265006138411358617658) (lf 16644513974) (lf 16644513974)) (node (lf 14967005383) (lf 6494019600652427411464) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 792718202718519322) (lf 3178761) (lf 3178761))) (node (node (lf 532509) (lf 7822194192156302082076) (lf 532509) (lf 532509)) (node (lf 1153027620231151792) (lf 9150593986731289870426) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967070879) (lf 6051207673089068548108) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 1071957877524906022) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 1044936280029069354) (lf 286739)) (node (lf 8338730055520019054755) (lf 7527109337371195686940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 1103509461182251016) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 6493992581253686394892) (lf 1859779) (lf 1859779))) (node (node (lf 614411) (lf 3473789) (lf 7674755369545411149892) (lf 614411)) (node (lf 59926672416805) (lf 1008918473160097832) (lf 59926672416805) (lf 59926672416805)) (node (lf 936859236700815496) (lf 1103496269726875696) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941709) (lf 7010501419716539875348) (lf 1941709) (lf 1941709))) (node (node (lf 14026940553) (lf 1008900883859898412) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 1116998268757737524) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 8559955857719852957704) (lf 5436448841) (lf 5436448841)) (node (lf 13872496543863466164312) (lf 7453223278585886048278) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6862900449933387776138) (lf 1008918473160097803) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 126456320278586) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 7231979435594699227144) (lf 8120967257) (lf 8120967257)) (node (lf 3162395) (lf 747687704002871332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3211601) (lf 8781541988576371720240) (lf 1597587)) (node (lf 56628540153895) (lf 9150503880653881835548) (lf 56628540153895) (lf 56628540153895)) (node (lf 43435608825923) (lf 1103486372243030036) (lf 43435608825923) (lf 43435608825923)) (node (lf 135805324288199) (lf 765688908372852748) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112710479126669) (lf 85771235524636) (lf 8560226109981379395658) (lf 112710479126669)) (node (lf 130304007577741) (lf 11543150636) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504387) (lf 1103509465208782916) (lf 14698504387) (lf 14698504387)) (node (lf 7449944113) (lf 747678907909849108) (lf 7449944113) (lf 7449944113))) (node (node (lf 1220629) (lf 119856096297012) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 15435874356) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322158224) (lf 6125012661583527231496) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 101165136805910) (lf 2105533) (lf 2105533))) (node (node (lf 121506572181645) (lf 1117012563684425818) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 136352327729216) (lf 4228309039) (lf 4228309039)) (node (lf 122610245001371) (lf 7674755336560062316552) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 855785095276511268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 1044942878038360132) (lf 13221568645)) (node (lf 22542605918217) (lf 864785690750451752) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 765696606900404250) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7674728317161321299980) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 1116978478555529244) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301381) (lf 134706147213400) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 101165002588180) (lf 679987) (lf 679987))) (node (node (lf 10256632915856606773254) (lf 12214951990) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 738665111585325064) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303889002688) (lf 6493992588950267789338) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375596055) (lf 85765396955164) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 9150566957436944203852) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 7305703377987562766374) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3482023) (lf 7674728344649111994430) (lf 1630343)) (node (lf 10994520702000933650442) (lf 1008906378532012072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 57730333810761) (lf 1103490771497566246) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960171) (lf 675621313871790100) (lf 16040960171) (lf 16040960171))) (node (node (lf 7600842271574581133446) (lf 136348502523944) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477615) (lf 1008906378532012084) (lf 4362477615) (lf 4362477615)) (node (lf 6375989319) (lf 630578720528236552) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 8781559987581718446100) (lf 2040053) (lf 2040053))) (node (node (lf 32437673631771) (lf 981890277923356683) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576050203) (lf 7527172404258653405242) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577716375) (lf 7453250292487068925960) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 7453340374375221149722) (lf 3293449) (lf 3293449))) (node (node (lf 794689) (lf 837755296490618908) (lf 794689) (lf 794689)) (node (lf 4765294659) (lf 136354475212896) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 7453160222693544607756) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 882796792335859750) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 882806693846089776) (lf 1138821)) (node (lf 29139809902597) (lf 102265050841116) (lf 29139809902597) (lf 29139809902597)) (node (lf 117111747289283) (lf 1103478675124649996) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 738667310608580620) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1663115) (lf 3383707) (lf 8191291225207982391364) (lf 1663115)) (node (lf 11068532859376786243596) (lf 14227767336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1044949476249731208) (lf 134702926594110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 909415) (lf 7674584206371291693076) (lf 909415) (lf 909415))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 954875276826345524) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 6272568599774962565128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956300009) (lf 6494001593950499291158) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618172539877081226) (lf 1035940073810214988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 7822338327135587500096) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 855758701897170952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293467) (lf 7010528450110397169700) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3375445) (lf 999895880608448560) (lf 872488965)) (node (lf 88859811120685952419553286) (lf 8486457122796149047324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736542807803314182) (lf 1103496267847827476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526567) (lf 7453277316283856453644) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 837755296490422283) (lf 8781650089261079969866) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 7822257251347178405932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162635) (lf 1103509465343000646) (lf 59928820162635) (lf 59928820162635)) (node (lf 7047094321) (lf 828755799856988180) (lf 7047094321) (lf 7047094321))) (node (node (lf 5704491029) (lf 126452897726516) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091763) (lf 7822257256844736544822) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704933395) (lf 7453178234893030866952) (lf 5704933395) (lf 5704933395)) (node (lf 1941725) (lf 7305793441184017317910) (lf 1941725) (lf 1941725))) (node (node (lf 990895282651873420) (lf 15033524320) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115691405487) (lf 116561655005256) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253801626) (lf 8781559980984648679432) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309863) (lf 1044936279626416164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1044943977549987910) (lf 11074183301)) (node (lf 57727112241161) (lf 11543085096) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 1103478676735262756) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 909804096448970764) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1302673) (lf 100059182333963) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132676) (lf 5534653800828964536328) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007251) (lf 855765298966937620) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 900822184887795723) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 119858981978166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308436063486509076) (lf 828753600028393480) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 918820090991149084) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389105) (lf 136353133035596) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376087631) (lf 7231790286609372577804) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 855785095410728998) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 7674755366246876266558) (lf 79791760605864921497911300)) (node (lf 11611234467) (lf 954865381221548072) (lf 11611234467) (lf 11611234467)) (node (lf 99135754527527676485877828) (lf 1103509463195516966) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040878251) (lf 6272586620770541846548) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473613) (lf 94567328546860) (lf 3288473613) (lf 3288473613)) (node (lf 4362477609) (lf 864793387331960884) (lf 4362477609) (lf 4362477609)) (node (lf 14027448519) (lf 6051198663690790535176) (lf 14027448519) (lf 14027448519)) (node (lf 8121147495) (lf 8781587009179482718228) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 1035933476740448320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 7822338323837052616762) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135254830104726) (lf 7305703361494888349704) (lf 135254830104726) (lf 135254830104726)) (node (lf 3244301) (lf 7453376403172240179226) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 954848888547082268) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 6272586616372495335436) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522875) (lf 999890383050309670) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7231916403891613597738) (lf 90117)) (node (lf 12013838499) (lf 1116978477548339228) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 134702523547656) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942032) (lf 7453178237092054122508) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 109960357789828) (lf 3539321) (lf 8191291221909447508030) (lf 109960357789828)) (node (lf 1417261) (lf 12885426216) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 101166881873968) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857723052202) (lf 7453178241490100633620) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 401425) (lf 918828887084204043) (lf 401425) (lf 401425)) (node (lf 864788446912544912) (lf 1035930175722176564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 7010429355525432049672) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 828747003898052630) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008792731) (lf 13422362631) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 8486457139288823463994) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 882806691161735176) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 8781559990880253329434) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 3195211) (lf 1071957878195994672) (lf 1204359)) (node (lf 94569074278532) (lf 8265006121918684200988) (lf 94569074278532) (lf 94569074278532)) (node (lf 954875284611965122) (lf 1103509461450686476) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 108203214755541699262988326) (lf 7453232280287582666764) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 909835982286176326) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1117012562409111592) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500754599946) (lf 134705745166440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 105557411659787) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1035944469373550644) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 7305586267904576503816) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445854497302812360888) (lf 7453250300183650320406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946329101) (lf 1117009264881107028) (lf 1946329101) (lf 1946329101)) (node (lf 35738356244535) (lf 116561118134336) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287405265141786) (lf 882780299661443080) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 7010555471708161441828) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 104465953390654) (lf 2483134469)) (node (lf 127005875364007) (lf 8486511165991677591580) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520195) (lf 1103472078725873686) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805189808295) (lf 936849886958714892) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7527046286980976582794) (lf 954848888546885639) (lf 1071984262045827160) (lf 7527046286980976582794)) (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 12249124497688531386436) (lf 1103512764146368586) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1657384043480219696) (lf 7453277320681902964756) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 85771907383428) (lf 954863185889493046) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505339063) (lf 7379562420672666271798) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 6272631650169745866760) (lf 14295916691) (lf 14295916691)) (node (lf 210014640652382) (lf 909809594007109654) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 253975) (lf 15436177510) (lf 253975) (lf 253975)) (node (lf 105015911309471) (lf 126457259802696) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 1044909887320686600) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 936838888352776228) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3408231) (lf 1044949475108126800) (lf 73735)) (node (lf 10920940892388331929636) (lf 109955995041832) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729259986953) (lf 134701180977188) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 6051207677487115059220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 123151745089543) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 6493884492663606050824) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 882786896731209748) (lf 1859795) (lf 1859795))) (node (node (lf 729111) (lf 1008908580441292858) (lf 729111) (lf 729111)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098995421161226388) (lf 747672310840082440) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 8191120065332397817882) (lf 3514795) (lf 3514795))) (node (node (lf 253981) (lf 1116978477548240924) (lf 253981) (lf 253981)) (node (lf 869299194305118384) (lf 126458065109076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321423) (lf 8191020978444014092300) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 101166210547750) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 936849888971980842) (lf 155659)) (node (lf 15235080355) (lf 100066027552796) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1103492968507588616) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 8559982881516640485388) (lf 1892579) (lf 1892579))) (node (node (lf 106507) (lf 3391869) (lf 891820484265033796) (lf 106507)) (node (lf 59926403964965) (lf 1035937872303685672) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 1103490772168654896) (lf 128106595131529) (lf 128106595131529)) (node (lf 893005) (lf 6272631656766815633428) (lf 893005) (lf 893005))) (node (node (lf 11879456909) (lf 981879282806915083) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 1008911876090232884) (lf 105564995960976) (lf 105564995960976)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 6272631657866327261206) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 1117002668079775816) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844221082) (lf 123157785346106) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901717) (lf 101164197281800) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 828753601907441700) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7674737344151785357360) (lf 1335435)) (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1103473178103300116) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726957799) (lf 7010528436916257636364) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 95117487743109) (lf 774704907143184412) (lf 999907975236354118) (lf 95117487743109)) (node (lf 97318390243469) (lf 16643981352) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 1103490773510832196) (lf 13758980291) (lf 13758980291)) (node (lf 7449976913) (lf 7305658332095684329492) (lf 7449976913) (lf 7449976913))) (node (node (lf 12013756563) (lf 116557561364532) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 15033172020) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8265082710607389065360) (lf 8191029983444245594120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 792716003695263766) (lf 2105589) (lf 2105589))) (node (node (lf 121506572230805) (lf 14630469643) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362592287) (lf 123158187999296) (lf 4362592287) (lf 4362592287)) (node (lf 121510733373595) (lf 7674737322161552801800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326241) (lf 7674638258362913259556) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 909834889216999492) (lf 9463472261)) (node (lf 1035927981531652230) (lf 94561490010152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503777987) (lf 909809595953266710) (lf 15503777987) (lf 15503777987)) (node (lf 9076843046387410583718) (lf 7453340366678639755276) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385035) (lf 1008892087766876188) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8265060173910305767468) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 1103512764549021776) (lf 121509793849541) (lf 121509793849541)) (node (lf 974899) (lf 891813891221798932) (lf 974899) (lf 974899))) (node (node (lf 954848892909928580) (lf 1008906381418037302) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841255) (lf 8486367065097252634678) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 7231862342004387381256) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 936831191771381782) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 116561923440716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101304989) (lf 5682263784414951669772) (lf 15101304989) (lf 15101304989)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3408241) (lf 1071984267011932264) (lf 1122439)) (node (lf 10994466657705893576714) (lf 864791188308672552) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57730333745221) (lf 1103478676869480486) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355080093896) (lf 828744804740546580) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 327691) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 918834384642424884) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 7305541231908302716936) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 909808494495481876) (lf 991349) (lf 991349))) (node (node (lf 5972860937) (lf 1116994971229945914) (lf 5972860937) (lf 5972860937)) (node (lf 136352328261814) (lf 105565599039546) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967005335) (lf 828755799051681800) (lf 14967005335) (lf 14967005335)) (node (lf 3211529) (lf 909828290133966874) (lf 3211529) (lf 3211529))) (node (node (lf 794653) (lf 94568469331996) (lf 794653) (lf 794653)) (node (lf 1153027620231119024) (lf 126458467762266) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008928926708908190) (lf 6124994649384040972300) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 7453340380972290916390) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 7453340383171314171946) (lf 548899)) (node (lf 1351717) (lf 7822257242551085383708) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1103512759717183496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 828752500785184780) (lf 1859747) (lf 1859747))) (node (node (lf 1155211) (lf 3506557) (lf 909834882774548548) (lf 1155211)) (node (lf 59926403915789) (lf 13690830888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 134701986283568) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941677) (lf 7231862348601457147924) (lf 1941677) (lf 1941677))) (node (node (lf 14027202705) (lf 11543830572) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 918844280247222324) (lf 3959857203) (lf 3959857203)) (node (lf 6510223437) (lf 5682272789415183171592) (lf 6510223437) (lf 6510223437)) (node (lf 1693419988264583272) (lf 738672808166719510) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043492070650799079562) (lf 13691314252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559227) (lf 136351925076026) (lf 12953559227) (lf 12953559227)) (node (lf 8120901705) (lf 7305766411889671651336) (lf 8120901705) (lf 8120901705)) (node (lf 3195163) (lf 8560036937906308562980) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3244369) (lf 909823887658270768) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8043735265026314502172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630151028807) (lf 1103489670777962516) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288167) (lf 8191120057635816423436) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552868493) (lf 819740903416971292) (lf 999910174259609674) (lf 112711552868493)) (node (lf 103915460010125) (lf 1116987273641361452) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043708269824413548682) (lf 1103512763743715396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449747505) (lf 8191102047635353419796) (lf 7449747505) (lf 7449747505))) (node (node (lf 1946329107) (lf 1105972) (lf 1946329107) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 16643981364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 828747002958528520) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007277) (lf 1044936278686892054) (lf 2007277) (lf 2007277))) (node (node (lf 846763051944411276) (lf 15033171975) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 112163608428616) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 909801897425715208) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 882806693040783396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 909835988728627270) (lf 10000375941)) (node (lf 57727112241189) (lf 918828887084204072) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 909811794976522266) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032807) (lf 882782498684698636) (lf 8121032807) (lf 8121032807))) (node (node (lf 81605370723245044590002182) (lf 94567060045864) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 116559775957036) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323589) (lf 1103509466953613406) (lf 130306155323589) (lf 130306155323589)) (node (lf 13651122103079349665842) (lf 999900282278887444) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10671546515) (lf 1116992772206690358) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322647) (lf 8265096208204882935862) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308436063486623812) (lf 8560027915313891016712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3187075) (lf 7453223280784909303834) (lf 3187075) (lf 3187075))) (node (node (lf 6375858207) (lf 819740897712603164) (lf 6375858207) (lf 6375858207)) (node (lf 4362592305) (lf 123158993305676) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 7453277330577507614758) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3359091) (lf 882809986475393086) (lf 1122313)) (node (lf 102816082665643) (lf 12214255656) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 1103492970520854566) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906660523) (lf 8191029990041315360788) (lf 15906660523) (lf 15906660523))) (node (node (lf 1187857) (lf 136348770959400) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 12214255668) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731143) (lf 8559919828922833928200) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 936830092259754004) (lf 2007253) (lf 2007253))) (node (node (lf 32437539397651) (lf 1008911876090232843) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629418) (lf 7822320309438543102010) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577519767) (lf 765686709349597192) (lf 16577519767) (lf 16577519767)) (node (lf 3326217) (lf 7674701303260138422298) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207314882576) (lf 864776894657495068) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 5033730115) (lf 136354877866086) (lf 5033730115) (lf 5033730115)) (node (lf 6510338129) (lf 675616915825278988) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 891803991590617126) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 891813893100847152) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 9150422815860589019164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 134702523580428) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 8560027917512914272268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3408255) (lf 8560226106682844512324) (lf 1155085)) (node (lf 97318390292645) (lf 1035944469373550632) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 134703329247300) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 738671708655091732) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 100064618266676) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 13690830900) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 6493929528659879837704) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303956299961) (lf 828753600967917590) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 8265060184905422045248) (lf 12953559197) (lf 12953559197)) (node (lf 1558297154224275530) (lf 8560145008904202862600) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326235) (lf 7231889378995314442276) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1044931877553242160) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106405347334) (lf 134700107235348) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 127008828350631) (lf 792710506137124876) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552966797) (lf 837755301926486044) (lf 999913472794493008) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1103512763877933126) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657385143260479568) (lf 7453250299084138692628) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 5704687637) (lf 136348502523956) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957927) (lf 8264979114614571089974) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586627) (lf 7674539163777948139528) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 7453367393773962166294) (lf 1941693) (lf 1941693))) (node (node (lf 8117414155484147122316) (lf 1117015861950873696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405471) (lf 9150539933640156676168) (lf 106115691405471) (lf 106115691405471)) (node (lf 990912328639266970) (lf 936823495189987336) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326247) (lf 7453340379872779288612) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 1071965575314260038) (lf 13221666949)) (node (lf 26940786647049) (lf 1035922479140667432) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874311) (lf 134702523777060) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121032777) (lf 8191264172823892541452) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433745) (lf 105562176487464) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 9150566939844758159404) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898132620) (lf 5682227753418909384712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007219) (lf 8560145015501272629268) (lf 2007219) (lf 2007219))) (node (node (lf 188437) (lf 918836583665713163) (lf 188437) (lf 188437)) (node (lf 9076653869361651925142) (lf 9150566945342316298294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 117112149942421) (lf 7010510420318724866056) (lf 117112149942421) (lf 117112149942421)) (node (lf 3318163) (lf 828755800259641370) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 954848888546983964) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744825) (lf 119860995244116) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 7305577262904345001996) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413)))) (node (node (node (lf 110510650499205) (lf 3424633) (lf 909831584239665214) (lf 110510650499205)) (node (lf 12550774955) (lf 1008908577555300392) (lf 12550774955) (lf 12550774955)) (node (lf 114912455614661) (lf 1103512761730449446) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040681643) (lf 828747003763834900) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957261) (lf 819749693805658123) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 918836583665713204) (lf 4362477585) (lf 4362477585)) (node (lf 14966989007) (lf 6124985639985762959368) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 999880487445659668) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 1116998270033264704) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834533905444192282) (lf 8265060181606887161914) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 135254024700054) (lf 7453277314084833198088) (lf 135254024700054) (lf 135254024700054)) (node (lf 3260685) (lf 891797394520850458) (lf 3260685) (lf 3260685))) (node (node (lf 2886000675) (lf 981870486713958428) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490641) (lf 828747003226963980) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211583) (lf 1044926379995103270) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7453277332776530870314) (lf 155653)) (node (lf 15235063971) (lf 6863008536317934354460) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1103486371437723656) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668560) (lf 7674539165976971395084) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 109960827576454) (lf 3187075) (lf 999903577189843006) (lf 109960827576454)) (node (lf 26941055131685) (lf 1116998268757737512) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 134702523875376) (lf 128106595147913) (lf 128106595147913)) (node (lf 129757540335786) (lf 7674539170375017906196) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 663569) (lf 918828891312324652) (lf 663569) (lf 663569)) (node (lf 105564995961004) (lf 900825483422728244) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972615) (lf 7231790284410349322248) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 7453178242589612261398) (lf 2040055) (lf 2040055))) (node (node (lf 120407194837147) (lf 13422878792) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 8265123232001670463546) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 891813890416492552) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 8560226083593100328986) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 3244363) (lf 7453340386469849055280) (lf 1335431)) (node (lf 11074289796) (lf 105563585773596) (lf 11074289796) (lf 11074289796)) (node (lf 7822338331541218279556) (lf 1103512759985618956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777123) (lf 747674509863337996) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81000834017446539126980612) (lf 94567060045835) (lf 936857580050448454) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 15033172008) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410416455883) (lf 1103496270666399806) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 828753600833699860) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 112155286732811) (lf 10403111059) (lf 10403111059)) (node (lf 837769598262853778) (lf 1117009263874179124) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085556881) (lf 7453160220494521352200) (lf 123709085556881) (lf 123709085556881)) (node (lf 1153058410315284664) (lf 765694405930991638) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1279038238836817932) (lf 1117009265149542484) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592315) (lf 9150539929242110165056) (lf 4362592315) (lf 4362592315)) (node (lf 122610379350219) (lf 8191237149027105013768) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211553) (lf 7231916400593078714404) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 1044939579503476798) (lf 4630618117)) (node (lf 819750800901554310) (lf 9150593952646429409308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893181639) (lf 1103473178237517846) (lf 13893181639) (lf 13893181639)) (node (lf 9076870068535266394310) (lf 101164465717260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 954848891969896476) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 7822320301741961707564) (lf 3288719403) (lf 3288719403)) (node (lf 12249124497688531386380) (lf 134704133767248) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 958547) (lf 7674638249566820237332) (lf 958547) (lf 958547))) (node (node (lf 954848892909928580) (lf 981884780365135883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 7822284278442500816950) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794259) (lf 6493992579054663139336) (lf 1794259) (lf 1794259)) (node (lf 210014640652350) (lf 8191264178321450680342) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 516127) (lf 16644104312) (lf 516127) (lf 516127)) (node (lf 7084410014100092207262) (lf 136352864600136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832853149) (lf 1071931485487562760) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 999889283538681892) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3424615) (lf 122058139484248) (lf 188423)) (node (lf 10920940892388331913224) (lf 116553870114856) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 48933703852101) (lf 1103509463061299236) (lf 48933703852101) (lf 48933703852101)) (node (lf 136355080093896) (lf 6124994653782087483412) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302663) (lf 123154362794024) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 837769590141796404) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 828739306377019400) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 7674737328758622568468) (lf 1859763) (lf 1859763))) (node (node (lf 5972877321) (lf 12482723851) (lf 5972877321) (lf 5972877321)) (node (lf 12886417590) (lf 7379562422871689527354) (lf 12886417590) (lf 12886417590)) (node (lf 9003002017000365523092) (lf 8560036922513145774088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567))) (node (node (lf 532511) (lf 774704901304713244) (lf 532511) (lf 532511)) (node (lf 9445602264933595545776) (lf 136353669906516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 8559955859918876213260) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 999900283486847014) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3522881) (lf 101166478983210) (lf 286731)) (node (lf 12013887651) (lf 9150404801462079504412) (lf 12013887651) (lf 12013887651)) (node (lf 42336097181763) (lf 1103496267042521096) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504007363) (lf 8781343810401557757964) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3416479) (lf 8191246189211708604484) (lf 221195)) (node (lf 59926403964941) (lf 1117002666804314152) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 909823889604427824) (lf 128107132035209) (lf 128107132035209)) (node (lf 892973) (lf 6493992585651732906004) (lf 892973) (lf 892973))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 12885426228) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465225) (lf 666607517547266056) (lf 5436465225) (lf 5436465225)) (node (lf 2023607) (lf 6493992586751244533782) (lf 2023607) (lf 2023607))) (node (node (lf 120409073901723) (lf 954875276826345483) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 8486511182484352008250) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769417) (lf 1044936277747367944) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3490125) (lf 891809489148756016) (lf 1597579)) (node (lf 56627600613411) (lf 7822338307344378200092) (lf 56627600613411) (lf 56627600613411)) (node (lf 954875284611965060) (lf 1103478675661520916) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 131407277777095) (lf 7453250294686092181516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112709673787525) (lf 85770967089180) (lf 1044943972181147718) (lf 112709673787525)) (node (lf 130304007577765) (lf 954857684640104492) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698520779) (lf 1103496271069052996) (lf 14698520779) (lf 14698520779)) (node (lf 7449976881) (lf 7453232284685629177876) (lf 7449976881) (lf 7449976881))) (node (node (lf 14161240211) (lf 119855827861556) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 1035951066443415604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 941365585509941392) (lf 8559964864919107715080) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105581) (lf 909828289865531414) (lf 2105581) (lf 2105581))) (node (node (lf 121506572230797) (lf 14630871130) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341815) (lf 9150593972437638709312) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066955) (lf 891787498916200456) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 792723700276658212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 936856486981271620) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 819749693805658152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 1103496267982045206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 855760900920426508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647179) (lf 10469212171) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 112161729380396) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871749) (lf 134705073340504) (lf 130305886871749) (lf 130305886871749)) (node (lf 811091) (lf 909828289731313684) (lf 811091) (lf 811091))) (node (node (lf 116558702747780) (lf 12214919222) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015642841239) (lf 9150449851752004452406) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 7305649318299359805448) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 999881586957287446) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 9150539935839179931724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832804045) (lf 6051198665889813790732) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 7453250308979743342630) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3441009) (lf 7305793463174249873470) (lf 1237127)) (node (lf 10994520702001000833034) (lf 918834384642424872) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933166948361) (lf 134702523793446) (lf 48933166948361) (lf 48933166948361)) (node (lf 16644907208) (lf 7305586274501646270484) (lf 16644907208) (lf 16644907208))) (node (node (lf 1695903) (lf 1138728) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 954863182198259764) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 7453115184498247565320) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 8191264177221939052564) (lf 958549) (lf 958549))) (node (node (lf 729097) (lf 918839882200645643) (lf 729097) (lf 729097)) (node (lf 16644571321) (lf 8486367067296275890234) (lf 16644571321) (lf 16644571321)) (node (lf 14161600663) (lf 7010528434717234380808) (lf 14161600663) (lf 14161600663)) (node (lf 3227913) (lf 936849887898239002) (lf 3227913) (lf 3227913))) (node (node (lf 6510092317) (lf 9150359765465805717532) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620096901296) (lf 136354072559706) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843297) (lf 6272568601973985820684) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 8560145025396877279270) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 909820589123387434) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 8043618171436002656284) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342723) (lf 1103463281961631756) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 7010501415318493364236) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3539325) (lf 8560199085085080240196) (lf 1269899)) (node (lf 11068532859376786292772) (lf 981901273039798312) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1044945627757707400) (lf 1103509463866605616) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906480301) (lf 7305649324896429572116) (lf 15906480301) (lf 15906480301))) (node (node (lf 936845489248239752) (lf 11543085067) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187619) (lf 13422362676) (lf 3557187619) (lf 3557187619)) (node (lf 6510223433) (lf 6051207670890045292552) (lf 6510223433) (lf 6510223433)) (node (lf 1693419988264583256) (lf 8560027923010472411158) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8043618172539944263818) (lf 13690830859) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107373) (lf 7822320312737077985344) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 7453340364479616499720) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 6494019616045590200356) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 8560199074089963962416) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8265096193911231774748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027628456416746422278) (lf 1103490770289606676) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608413863) (lf 828759097855049740) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293049477) (lf 837755296490422279) (lf 1044946171204403274) (lf 95118293049477)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1103496271203270726) (lf 1679437) (lf 1679437)) (node (lf 7315726417) (lf 8560036929110215540756) (lf 7315726417) (lf 7315726417))) (node (node (lf 29139004465171) (lf 425995) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512784544503578646) (lf 7084387493895012302902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 7231817306008113594376) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7453340372176197894166) (lf 2007261) (lf 2007261))) (node (node (lf 990878240020267148) (lf 15033491552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96111964126363120197550110) (lf 9150503904843137646664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 8191264170624869285896) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227943) (lf 909828290805055524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 936857586492899398) (lf 11074117765)) (node (lf 26940786663433) (lf 954857684640038952) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259987013) (lf 1103509462390210586) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 7453376395475658784780) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187979) (lf 94567328481320) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1103512766159634536) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 1044936278552674324) (lf 2023669) (lf 2023669))) (node (node (lf 12282159251) (lf 864793387331960843) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 116560447045686) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308436063486623764) (lf 6272640657369000624136) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3195139) (lf 738675007189975066) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 837755296490520604) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 9150593979034708475980) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338139) (lf 828743704692031500) (lf 6510338139) (lf 6510338139)) (node (lf 3244337) (lf 792724799788285990) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2751602697) (lf 3252619) (lf 7453376422963449479230) (lf 2751602697)) (node (lf 11745468587) (lf 1035927976698888232) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 1103496269055787046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906463915) (lf 6051225691885624573972) (lf 15906463915) (lf 15906463915))) (node (node (lf 1140957193) (lf 94567060111404) (lf 1140957193) (lf 1140957193)) (node (lf 3288703017) (lf 1035927976698888244) (lf 3288703017) (lf 3288703017)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 8191291198819703324692) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 12885426187) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629402) (lf 8265042167208377647162) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135254830104774) (lf 828759097586614280) (lf 135254830104774) (lf 135254830104774)) (node (lf 3178765) (lf 7674728324857902694426) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 900805692213329948) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1103458883646619656) (lf 5033746499) (lf 5033746499)) (node (lf 6510288977) (lf 6051225687487578062860) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 909818390100131878) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 909828291610361904) (lf 1335429)) (node (lf 10773096719422698307588) (lf 7527136358968959959068) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 112713432342661) (lf 1103490769752735756) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 6272640659568023879692) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217707533) (lf 3441023) (lf 999906875724726340) (lf 42334217707533)) (node (lf 97318390292621) (lf 1117009263874179112) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 134703463465030) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909391) (lf 8191093040436098662420) (lf 909391) (lf 909391))) (node (node (lf 10134659219) (lf 100059182432267) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1117004865827602484) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 828744803935240200) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 7453232285785140805654) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378261) (lf 981901276059746388) (lf 1946378261) (lf 1946378261)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 7305793433487435923464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 7453250307880231714852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 891817192172601406) (lf 2483101701)) (node (lf 100617059360931) (lf 119857237147676) (lf 100617059360931) (lf 100617059360931)) (node (lf 12027736546106338197510) (lf 1103503964429336596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 8560081960708442816524) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 6346382602072256233604) (lf 864776894657298443) (lf 1044949469739286608) (lf 6346382602072256233604)) (node (lf 8707709976289488486540) (lf 8265006130714777223212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 1103496271471706186) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657385143260479536) (lf 765693306419363860) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 46732801187861) (lf 837769590141796363) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 693629115311538184) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 7674737329858134196246) (lf 1810621) (lf 1810621))) (node (node (lf 990895282651824268) (lf 1117015862219309152) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115691372719) (lf 119860189937736) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 8191291192222633558024) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424553) (lf 8560145024297365651492) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 936859785516154954) (lf 13221798021)) (node (lf 57727649128485) (lf 1116987273641295912) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120453641) (lf 1103489671851704356) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032745) (lf 8781559983183671934988) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695889) (lf 105557411561483) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 123156845821996) (lf 12819243183) (lf 12819243183)) (node (lf 8707854107422429315212) (lf 6051162634893771505672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 7305793440084505690132) (lf 2023651) (lf 2023651))) (node (node (lf 1543675913) (lf 954865381221548043) (lf 1543675913) (lf 1543675913)) (node (lf 9076626847213796245654) (lf 123157516910646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 7305658325498614562824) (lf 121510330671253) (lf 121510330671253)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 1008892084880736284) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744817) (lf 123159530176596) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 7453151215494289850380) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 8191264200311683235902) (lf 79174032212100)) (node (lf 12550791339) (lf 12482723880) (lf 12550791339) (lf 12550791339)) (node (lf 128106595147973) (lf 1103478677137915946) (lf 128106595147973) (lf 128106595147973)) (node (lf 15235375275) (lf 7010456383720266088468) (lf 15235375275) (lf 15235375275))) (node (node (lf 139273) (lf 819749699509993516) (lf 139273) (lf 139273)) (node (lf 91880723694654925561987088) (lf 954865381221548084) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730831) (lf 6272559592575707807752) (lf 16040730831) (lf 16040730831)) (node (lf 974951) (lf 1044916484390453268) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897477251082) (lf 918844280247222283) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916399648923) (lf 112162668904506) (lf 103916399648923) (lf 103916399648923)) (node (lf 135254830006422) (lf 792708307113869320) (lf 135254830006422) (lf 135254830006422)) (node (lf 3293453) (lf 7674755346455666966554) (lf 3293453) (lf 3293453))) (node (node (lf 3422904355) (lf 1008892084880834588) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 7010456379322219577356) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244351) (lf 1071947978161979430) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7674638261661448142890) (lf 286725)) (node (lf 11476983971) (lf 7822239228152575868956) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1103489669972656136) (lf 15235375299) (lf 15235375299)) (node (lf 140752589652176) (lf 693631314334793740) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 109960827576452) (lf 3219847) (lf 1044939574134636606) (lf 109960827576452)) (node (lf 26941055131661) (lf 1008916274136809512) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035269) (lf 1103486374122078256) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857051963562) (lf 693635712381304852) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436219409) (lf 954857684640038923) (lf 5436219409) (lf 5436219409)) (node (lf 97318457409680) (lf 918839882200645684) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714439) (lf 7305577260705321746440) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 693636811892932630) (lf 16712130743) (lf 16712130743))) (node (node (lf 102814874558611) (lf 13422362635) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 119859250413626) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 909828288926007304) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 8781587012478017601562) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 3342667) (lf 8560145030894435418160) (lf 1597575)) (node (lf 94569074278532) (lf 9150449837458353291292) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 1103464382010146836) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643271) (lf 8560036924712169029644) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000834017453136398098442) (lf 85771235426332) (lf 8191291226307494019142) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 1117015860944044072) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 134702925807678) (lf 13893214411) (lf 13893214411)) (node (lf 131407076245678) (lf 7010510426915794632724) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 116557292929076) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 14630469684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085524113) (lf 7674521149379438624776) (lf 123709085524113) (lf 123709085524113)) (node (lf 1121531563521933496) (lf 7305703369191469744150) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86322065875085) (lf 1008926169741606919) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592311) (lf 119859653066816) (lf 4362592311) (lf 4362592311)) (node (lf 122610379350171) (lf 8560172030501967134728) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277089) (lf 7305703376888051138596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 1071961177267748926) (lf 2483200005)) (node (lf 1035923583015338118) (lf 126454307012636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 1103478675795738646) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266394278) (lf 999900281742016524) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 90119) (lf 954848892238331932) (lf 90119) (lf 90119)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 1103503968455868496) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 792714904183635988) (lf 958515) (lf 958515))) (node (node (lf 116558702747794) (lf 981884783653765174) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 828752500516749320) (lf 1728707) (lf 1728707)) (node (lf 210014640521278) (lf 8560199059796312801302) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 778271) (lf 16643981323) (lf 778271) (lf 778271)) (node (lf 864796144299327662) (lf 9150620998433449492552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101305045) (lf 8560289124092278980616) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 1044925280483475492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3285391) (lf 127555697705048) (lf 319495)) (node (lf 1400875) (lf 426024) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 1103512761596231716) (lf 57729796874309) (lf 57729796874309)) (node (lf 16644907238) (lf 6272568606372032331796) (lf 16644907238) (lf 16644907238))) (node (node (lf 1433735) (lf 123151745089547) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 864791188308672564) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 7010393326728413020168) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 891794095985967124) (lf 1728691) (lf 1728691))) (node (node (lf 172041) (lf 12483387450) (lf 172041) (lf 172041)) (node (lf 136352328261814) (lf 7822284280641524072506) (lf 136352328261814) (lf 136352328261814)) (node (lf 1098999269653250196) (lf 8781397851398063046664) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3383707) (lf 7674638252865355120666) (lf 3383707) (lf 3383707))) (node (node (lf 237585) (lf 7379472334386467536924) (lf 237585) (lf 237585)) (node (lf 1153027620231151800) (lf 123159932829786) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070927) (lf 8781316788803793485836) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 1044936279760633894) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 999900283755282474) (lf 548875)) (node (lf 15235113123) (lf 7084387479601361141788) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128323) (lf 134699301928968) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 6125057699778824273932) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3441021) (lf 8560181070686570725444) (lf 352267)) (node (lf 26941055082509) (lf 954875276826345512) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747652) (lf 1103492971191943216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7315497005) (lf 828752501322055700) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456905) (lf 1008900880973791243) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1035933474257109044) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 8191020976244990836744) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 828752501456273430) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 981896874993221643) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 9150593969139103825978) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288969) (lf 1071957875511640072) (lf 6510288969) (lf 6510288969)) (node (lf 3277079) (lf 7453232293481722200100) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3178833) (lf 8191246178216592326704) (lf 1335443)) (node (lf 30239724216359) (lf 112160655638556) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 134702523645972) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 7674611223571009454092) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293082253) (lf 85765396856843) (lf 936859779073704010) (lf 95118293082253)) (node (lf 103915728511117) (lf 981879282806980652) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698537163) (lf 134703328460868) (lf 14698537163) (lf 14698537163)) (node (lf 7449944145) (lf 7674593213570546450452) (lf 7449944145) (lf 7449944145))) (node (node (lf 7748434236364146507923) (lf 119852807651339) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1117015860944044084) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 6051225685288554807304) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 936849887629803542) (lf 2105565) (lf 2105565))) (node (node (lf 103914386137229) (lf 1117012563415990362) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341791) (lf 126456722931776) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 8560181037701221892104) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 8560081973902582349860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 107764488273988) (lf 11074084997)) (node (lf 26940786663461) (lf 837764092583575592) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1103509462121775126) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 8560145011103226118156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 10470121500) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 8043735273822407524396) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 134705744511064) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 936849887495585812) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 12214255627) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 7453223270889304653832) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 1044917583902081046) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 774704900767809564) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 119860458373196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832803997) (lf 6124985642184786214924) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 828759099599880230) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1368199) (lf 3457393) (lf 7453367415764194721854) (lf 1368199)) (node (lf 10994520700901422022666) (lf 954863182198259752) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259970569) (lf 1103489671985922086) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960227) (lf 7453160227091591118868) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695919) (lf 126453166161960) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 981884780365135924) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 7674476113383164837896) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 8560199058696801173524) (lf 958517) (lf 958517))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150449853951027707962) (lf 1531963) (lf 1531963)) (node (lf 14966907031) (lf 7305676339897124077576) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 101165405241370) (lf 3260681) (lf 3260681))) (node (node (lf 532497) (lf 819740897712701468) (lf 532497) (lf 532497)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 6493929530858903093260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359035) (lf 7674728331454972461094) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 855785096081817648) (lf 1106053)) (node (lf 24741763391493) (lf 8264979100320919928860) (lf 24741763391493) (lf 24741763391493)) (node (lf 117111478853827) (lf 1103473177566429196) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 7453223273088327909388) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1400971) (lf 3359103) (lf 936856480538820676) (lf 1400971)) (node (lf 11068532859376786292748) (lf 1008922871206674472) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1044949476249747592) (lf 1103512762401538096) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 7453223277486374420500) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 11543863340) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1035937872303685684) (lf 3557187603) (lf 3557187603)) (node (lf 53331750363153) (lf 6124994647185017716744) (lf 53331750363153) (lf 53331750363153)) (node (lf 1693419988130267224) (lf 6272640665065582018582) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8043618171440365453450) (lf 13691347020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107357) (lf 109964048269376) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 7674701293364533772296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 828755800930730020) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3342673) (lf 936845485422542896) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 116558702215196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 909808496441638932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 7010555458514021908492) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479093893) (lf 837755301658050588) (lf 1071967769371279434) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 9150404810258172526636) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 134703462678598) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315726385) (lf 6494019607249497178132) (lf 7315726385) (lf 7315726385))) (node (node (lf 3557007381) (lf 1138740) (lf 3557007381) (lf 3557007381)) (node (lf 11437512780695877238806) (lf 7379535399074901999670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 855766398478565398) (lf 2007229) (lf 2007229))) (node (node (lf 990895282651873428) (lf 15033171979) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691405495) (lf 8265096218100487585864) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867162) (lf 8560199052099731406856) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 101166076330020) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 108863999901766) (lf 13221601413)) (node (lf 57727649128487) (lf 1008900880973791272) (lf 57727649128487) (lf 57727649128487)) (node (lf 40136939708425) (lf 1103473179177041956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274537) (lf 7674755338759085572108) (lf 7047274537) (lf 7047274537))) (node (node (lf 1187975) (lf 3489988619) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 8265123224305089069100) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323533) (lf 5460866824533992112136) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1071957876316946452) (lf 2007267) (lf 2007267))) (node (node (lf 12282224791) (lf 864793392365174842) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 9150539923744552026166) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308434414017740820) (lf 6494001586253917896712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907))) (node (node (lf 12819095707) (lf 864776894657396764) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 126457528238156) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510338127) (lf 7010429357724455305228) (lf 6510338127) (lf 6510338127)) (node (lf 3260721) (lf 8560081975002093977638) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4899282953) (lf 3375481) (lf 891817185730150462) (lf 4899282953)) (node (lf 102815948431523) (lf 864793387331960872) (lf 102815948431523) (lf 102815948431523)) (node (lf 57730333745161) (lf 134701315194918) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040878283) (lf 6125012668180596998164) (lf 16040878283) (lf 16040878283))) (node (node (lf 139277) (lf 94561490010123) (lf 139277) (lf 139277)) (node (lf 4362477613) (lf 1116992771199516724) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 5682263782215928414216) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 8560226080294565445652) (lf 991351) (lf 991351))) (node (node (lf 50031738740763) (lf 12886040640) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 109963645616186) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122059885166742) (lf 7010555456314998652936) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195149) (lf 8560172040397571784730) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 918820090991247388) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 1103463281693196296) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 6125012663782550487052) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506491) (lf 936839987864404006) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 101166881636400) (lf 1597573)) (node (lf 94569074278532) (lf 7822284264148849655836) (lf 94569074278532) (lf 94569074278532)) (node (lf 117111478853765) (lf 1103496267310956556) (lf 117111478853765) (lf 117111478853765)) (node (lf 108203214782563847118798918) (lf 6494001588452941152268) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 42334217805837) (lf 3473791) (lf 1044942872669519940) (lf 42334217805837)) (node (lf 130304007577771) (lf 14630469672) (lf 130304007577771) (lf 130304007577771)) (node (lf 12175202411205714526218) (lf 134704134553680) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 909359) (lf 8560027921910960783380) (lf 909359) (lf 909359))) (node (node (lf 10403094675) (lf 100064886702132) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 981901273039798324) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 7010438362724686807048) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 747680007421476886) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378253) (lf 14227767307) (lf 1946378253) (lf 1946378253)) (node (lf 864795044787617948) (lf 9150503900445091135552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1558297154224209946) (lf 7453367386077380771848) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3490077) (lf 7674611236765148987428) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3473749) (lf 909831590682116158) (lf 4630585349)) (node (lf 127005338427555) (lf 9150566931048665137180) (lf 127005338427555) (lf 127005338427555)) (node (lf 113812943986883) (lf 1103509461987557396) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941351) (lf 882806691430170636) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 864776899690758172) (lf 8560289163674697580624) (lf 7526974222789667537028)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 134703731114058) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657385143260282928) (lf 828759098391920660) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 117108525670547) (lf 837769595577647158) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 8486340043499488362550) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 8559982879317617229832) (lf 14698586323) (lf 14698586323)) (node (lf 1153055660864929980) (lf 891795195497594902) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1302559) (lf 15436144742) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 123158724870216) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 8560226073697495678984) (lf 15101305051) (lf 15101305051)) (node (lf 3457321) (lf 7674728330355460833316) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 111063023157322) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 102258474123304) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 1103490771363348516) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047028777) (lf 999876089399148556) (lf 7047028777) (lf 7047028777))) (node (node (lf 1302667) (lf 116553870016523) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 8707854109071898083468) (lf 6124949611188743929864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 7453367392674450538516) (lf 2023635) (lf 2023635))) (node (node (lf 5972877333) (lf 981886979388424203) (lf 5972877333) (lf 5972877333)) (node (lf 9076653869361651826838) (lf 9150593966940080570422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 7453232278088559411208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 7674611231267590848538) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 10469310492) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171377) (lf 8486511196778003169364) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 7674512144379207122956) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900799099506311300) (lf 3473785) (lf 8560199081786545356862) (lf 900799099506311300)) (node (lf 12550758563) (lf 954868679756480552) (lf 12550758563) (lf 12550758563)) (node (lf 110514274869385) (lf 1103492970789290026) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857723248842) (lf 7231817312605183361044) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288473609) (lf 864785690750451723) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 1008908577555300404) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 6493920521460625080328) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 1071938082557329428) (lf 974903) (lf 974903))) (node (node (lf 85232590957989897410068490) (lf 1008916274136809479) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103916399583387) (lf 8265096210403906191418) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568218308758) (lf 8560081958509419560968) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326221) (lf 909811793030365210) (lf 3326221) (lf 3326221))) (node (node (lf 11208532131) (lf 10469408796) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1103475376321282056) (lf 13624729795) (lf 13624729795)) (node (lf 123709958095056) (lf 7231817308207136849932) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277119) (lf 828759099868315690) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p35538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2921c0dd01de0c1a920c039014948fe06e830aa477138c03183f5247548f6031923b88ba10da3c2c0d30f0a478403c478b8f16034a91cc283060d48de06c80eb060d48c606c80df24611d660318758a46b1e040694229845208d2534c3a514d148ce1b883b4a463135405f51b1a36208e23ffc8670ffd46e606c80eb06151e568dc8794a343005406991a10ea948be42987c8a45b080415e522b823a464240ec803103948a61ec830a8f631ec4069522780aa0a8c100821ea44b1e0c069522386e2468e06991a302f148860858302a43f0f641b051af83fe46ba90ed1e10ef109a61b88268a30f01bc8c3521b85ba0f2a90cc08f04d1485e13187bf10fd47fe37591fea42b0e941ea521391361fc644687f0a423219c3e3520f80b208928d4c059235144ce03591328eff20dc401877ea41b1f24429877ca4170b6c18551d38126042c15591d2a4130b6c12252078e2648163948879111a222a901c7e10f7f21c43df520181b203948dd47158dd614dc2c58714a30f0b6c8c351ff8dee1c4a8fec02f003608928fdc89b108f223442351f985f20f5243dc87d10f51e263c480d29077223441d51f78dde0c4c1945133821e46ea3e0c7c122660bf28e7c1fb239e463a8b0c3d50fdf45843f751f586260c9a8f9c1d7079d47c618c83ad06e947be375831306ea1fbc44c88770e2547b627e80f0a3d714242f5475d82121d728c6c0d901be46328eec6ef23b9464603681db2321477618991dc844700bc00d8222a3d309ac8f3c0d323421f0a8f2c8850f81478e43a87b4a3c321d43b651df8bda07ca8dac06523694776193915706e9476e44c87eea3b303b41e74777910e1dda871c6d30e52438c43951d78ece1d1a8eac6eb0ece45ba8e9c05501794746047806703f6470c8e7c26b239b1ecc8dbc8870f8546c68db87b48f73019c8e147b18f0222143ba475d8126012c05e475b903a034c3ae878a8ea71ec43dc87530eb61da440d91b0902f1e14069475981a61e043c287530eb21da440b91b1a36201e28e5c3f12393034c21b8785238f21d440b51c58f72214c40d51c383f608d28e0c04f221946fe05082fd0eee46f644387d2a377013403e51b990ea1e328dbc8750f0946d6069878523671d643c681508fb31d6c3ec51b1801210da8afc1ff22bd085e10b8219156146be173806f067e09128d6c8670f2d466e8cd87b0a35701548d4c1ff0449469e44287b08f27221c3c94813910a204a8d2c0d323471e4c8d0c8870f05065604a8194a33f042403e519d823a05628cdc8850ed146662418574a32f067c45551958eb61ee28c9c04b00f946461a0815884531ee4069875b0f110886110801d0451066604a8198a31f07ec1194199824a06623e8c2fd01a61f444428780a31b014c05e518b81b2036c1e7518980de0b9c8c3c1ff048946160358082a307227c437c6bd0ec31d844375181a1a61c428bfc01f0066087a8bec05100fd225e3a28767912e1d9c444c8890e5145ee04a8198a1af10bc2bd43c98dee435a1e3c3c901d60f1a8bcc6f308361fb62e6855e8ecb1d943f65157a2ae1fba8bbc6f30e4945d6104820b0dd11d8e37886630e411c562aa88410e2a1d8c44051738162137a8b8c8770ece225c8b7c6f70e8d45b643c87dd911a1f723afc87b0ebe45ae40483d4a2d30bb41ea51678e0e1bc43a683630e4945963648746a2c7447c01a51618ece20128afc0550445457637f87468fcf22643f3515b8bee20ec4468858a2b3225c8abc8990fb5448619487df8e5244843ef51558dd643c28a9c6eb0e2920f643e883ca2a30164111514f9096217c3fb48399072211644c8844a29b1d7c3f58334a29721f43ef50eb8dae43aa8a4c39b0e7d451e171828090d31a442e184ad09b1216e3a186bb112e226443445338bee21ec43e885a8a5314a406e8532a28b1bfc1d38332a287080c100838ea28315bc2b4812ea27f01ac087807ca2030ffc880513d823a050a89dc6270dd144e65ec865317ad44de89b8dbb08b636b289bd1291b7e117c6d55135828600bc1125133910a1f42898c395071d44be06c80dd0bd544b63828726a2570e6439f512988e211646d7512780e21c24226478f90ce1e3a892c44d0c63189c31886e8a247038c0748034a24321f4447511f8406081437445778e1215dc03884ff089944763828720a237142407851198b92136a88bc6dd0dc615e288ac7030e4d444e035807c909f221442751118b92137a887cac3072a2dba886c06b091a0202885c6950e7d442627d8530a20f01ac0878080a20b01ac2458080a2070b7c3535101813213fc259457d8afa1b7c2bb50ff8bf617e439f50fd8af215dc38490faa1eb02641fc90f4a1f713e4038847b07ee113287cc4fb0bd543de03584f90906113203fc06b0222122403f50f5898e13dc25950f38e520f54445888d100d43c637d85910e2943be34a86d921db17441ce873ea1d70e6c874c5d10e7d439e2cd90e58e522114871c899111143861038280852b0a5486fc7290f9a21c444850dd8d2a172439f45a38bb2168c2778742a1b7048c09681b68a3f147c29380f0a1b31bac37b864b0c9e194434b90d78e2643563a290d390ee434644c8896a19f04b40c950cd8dd61bec38a50cb8a82150c01a50c986320e8c1b950c7840e0b8412644c38d16130a388c6eb0e214316288851517a9) (ReplayFast.packedGroup 6 0x404c03382c7011a07ec0e08103202a392c143819f04d61f0c3e4888710a61e0c3be80d3014200dc01c804500fe365280ac78d1e9306d46ca47c18f8209aa0dac16d20f501f603e81b5202a0b248d98f591a72380c7ae825501160a1c0fd8f4904d546ce8d991c30fd9477e88f8226a3870b240fd919f01fe477c8e191cea3bf067c8e7c16d1cb1467e164919f19d9470e1438f44a36702341648fcd1abe46cc711519d8506087a8c6c06d233906d603e81b5202b35ec0b690329ae3023408c819d02f106d603e81b50fdb1fb46b848758c2200d23f6c16d20291f3643887cc836b01f41f5876d036a1f4e69c87b582da3dfa0dac1fb00ce023c164806d03960dc413887c50f861f2443a888710a61ed43c187d30f32473c0da811d02b207743f680ff04aa034c8e183d30c2a03b407581cb05920bf43508283231a1a9c0cd90b90bb205f23f6c1dd01b2047402981cb0592024c6058db50206499c0698db109e217646d4817d0ada066c0a280bf24621fb28e7c2c903f604640ce8f10836b0b2404781fb06e209c43e188870f061f1443a87b50396019c0368d0901fe09541e980d32386138430a869b1de21a9c06d80eb036a05623b6cd5f02da3fd20dac11700360dc404782c9012609c478887c30336221c05e87d324a501f61f5806d00fa3d947e99005011a072c1b882d303f609c43e488530f321e3471c81b5033e3c4408c91cf1d8506d60468117023a05e40d08ec280fb0fac3b6807d23bd06ce0da873d036548ce01b804f1f3a093c14791bea3bf01b43ab811d239f48040ac47579d7605a480a40838d2a0ae203ec067059201b404781fb0f1a1d5c70180f9050e071413587c3110e1e0c3e980d31e6a093c12b8f531f02013c03e8083237b04442428f7d09ca3de28cfc0f9050e067c7a24757859207ec8c7806d0eae093c0ac80d9240201f483a804f1e22046474b518f822e04747889075833e06746ee47578592023c0fd837104e21f0c44387830f8a21d43da81cb00ce01b411a861520ea0a1c1428e170206013c069869900fa13843ab8e5ca0eb0b24047837104e23d263e188870fa63cd27a2c08f06e209c43e488530efa3c4400280a09e6b0b2408183d305f93c4604781cb06e24a040bc476d85923f347ac808f03960dc4081878d1c460a1c0cf826d0f92214c3be87990ed91e36025806d233d10368de87c287d70fac2068feb204a3dc48098f3500ce0b1c04681c903f6040c9318e4b050e067c13587c30f92221c42987830efa034c0508037008a01fe837806b010601fc23f907909ca41d2206c40d1eca3f4c8028f29086302340e583710236019c16981fb06621e32206d263081a10c47918e6f82c64052218c2c9011e07ec2188f051be2072c1b880f9050e09c43e488530efa1e640cf876d814200140bc443183f6023c03382c9039e0cc42188e0301f20a1c13587c50f8621d444387b50f06056c11d80d31d06185427086a1009a3e0c889875781b61a9a218c331039e07ec04782c906e209c43e188870ff60f4c919440d85923f347ac8f1d1c46023c0e5837102360a1c13687c910a61e640cf817887d70fac6ca81611e690fae1f58d5f02c23c721f5c40d0126019c16983eb06623c147948d251e4602340e5825501fe0dc40fd82710f8a1f0c3e48875110e214c3da87830f4a1f4c3cc823501a6185427084310b2a1d5c7a283d305fa1a7414182851e923c44353805501b603ac05e85eb0336477a3abc0ff0bb2034a218c08d02fe05f408b8119033639bc029814287d70fac69c81611e090fae1698067011a072c218837103f609c43e287c310ea221c3da87fb231e48cc1f583d106c9103620687570eda3f4c7e68d5f1eb2388c164808f23670dc407f8039050e09b43e488530efa067c050476d866249f47824757881a473c206808d03961d5c7e98fcd1abe3c7471182c906e2018c08d82870eda09b23abc1cb011a019c1698757200a3ca41b881fb02361e36138876da3661f123abc2d300ce072c046843106e207ec13887c510ea1e343da918f04aa349408d815088633c8c0b08d70881b3fac8128f712026365479a8e4b00ce0b1c04681fb04aa03fc0e4811b00720a1c13591d10f8a1f0c3e4861510ea221c42987570eda1e0c3be801500f2034c052840d08621434837907521f641e28e7cf591a723d947018f5d00ce0b4c12a808b050e473a940c79704e149fe2f592118a8a16ea3cbd2110f2d49f604682d306623ca46928f231be2095407f837103f600e414382710f861f2444388530fa61df417e81e9014120064298800a4f30b4c03381cb246649e48c7527b8e5e1cf41f252798f6a21d43fe43eba03a09546c343e387d61cc41f148279006209a3c8c8850f2149de04580f9051e010c0505275857e49ce085830aa4e300c4215526f812a076492d526d888e15ea3c3c0d30f0e219c42885daa3cf479c138513f809e44fa935c06b009e0202934c5050c9d499e08384e701a549963c380d2a4c7012c035919ea4c311fc2ba525f890a020292ec11309f203c292dc11324b313ec07847b18f620292043c051010d495e08581bca4ab204c3b4525385060bf2928c3f5094546c68d880d2a49f0b348c7524d82264922925c8151047221c4115249812e0b64078478180c6034c3c088850ed201e40038228a48f042c922c06f05b6)) (q (ReplayFast.packedGroup 6 0x3b7e777848b1dbd42d694081631b66058c01b8e59033e01147ce8257230a42d424590929f3b040c14381fb058e09ac3e291e31f3a46c688a83d123614a060fd82c724a64a04941cdf1245637740b48e58a5030b1c0fd925302c63962886c111221949f62459184a4cf17342b0525f99da3494020922b1a1149760889112a4a7040c0cf9251850e3232927c427248300cc112523d864e1f7440383d49d77059c75d922b02c23c8a15ac2b505661cfa91ad1db111148ce11392318066109a896c07d225a47d49158f4382da05847a15209801210d28fac16702da3baa8f0c7bb103a10e2896c07d23c244b4084922b23e944b603e91e1245644b48facd2502c636ca8f7c2eb0d4d44b602991129de315bc6924eed89c23ba427384e91dda3bc40ef912ca3c3498c68481691b654746012821ea38b0dbc1e5479782f21e5c13851c380f2466c88a51c1a3c201e28dfc50723770fdc22651b3809e444a8d8c32f06c9467e1f88436a327135c060517f8d260ae215dc1db23190ade15d873b056d45de17583caa26b1a4439f512d85d603c2837d06f00f941fe23e911ca0df3f7c8378ead24563c740b18ff4a0df05a47fa5035821a1354060502587ee10a2809c143200b00bc1134f9d850e0b14047912d000e1f027bcc6930579323e02181f9191b0284906826a87f70ff41fd86e886930bac1e6426d86661f9c3ed407d80fa0cbc1368067191e0d248128f65200a323471c82cf06e2072c04681fb04e21f143e391b723c646b411d86fd033e03dc0be8f45244a176414686a10ece1d0a7a4c04d222506860d0835e8693323c136807d1e92404c1a4900898ff223c42a85f686931fb471683d31eba067c7c18f9d01f2023463f82c7246639bc79183491ef21d5a7c1c2c7049e3dc27bcc11d028605242e7853d0372447c1ce91509ee303e4021828f22593d2613682c7191e019c03e832f011e07ec7a487c5245e478c119823b049e095412b8615206a3dc47018f531a723e0407b81c501a61e247be869d09c213947c186a71ef2036c242926aa06b09b403e832f03f60b1c6478f490f8a478c119825704aa093c917877d0f8e1ffc81a919f1b2940d681a80f9050e45dc7dd907f033e013c0509185008a122c8375035a2ee392a7a4c26b1e920a1c701478f905a223a0a8c7b70f1e05427a4c27104d60dc41438e4a991f09b403e832f24c63d248128f65200a323c6bd82cf06e207ec13887c50f8e478c8d687ff0466451c1288259203a0f447d4903500aa35c476181611e5204740a4814306da173c0d7871f0e7e0ad41104f49a4c61fb4136926300fa3d240fd82c7065e44d412a8d3907a60dc48a38271236e1fea89ac1fb058e0cbc88a87b3236e09c41b887d29fa71c341ac435f82323c421abc3570dc20d7a7e6d1c5086d09b603e832f1eb23fac7e68fd306e20b3c89a8e23050e09b43e387ff22ef0f4c8a351378236054289acf591fd6072c7e682cf06e23f4c03e832f0126498c6af81611e3a01b41e983b502ce1fec75691b700a60474138826d03ea07e4141803522fe3e3a3e0c2c50f813d161678f44a25b022c8df47b181161ec2114c067045144a603391b0a24b1bec8f7511d80e244923a9c0690ea515de2bb85789e230b3c7884269811e09a244cc09124a12256378912c9127194489b489180b244d2446c07124bd222e0879192910f01c492e488589ca48f243ec08b248121c616691d090cf11cc894407980c601e20bcc08d02f108ce0338232814b022c052426f811e09ba135c08f04d505ee046817a82ff02340bf443980d210e221bc069086d028604580a0893f024424f443580d210d221ec069087910ee034843a82fb02340be423780ce08da11dc067047508d603382348473019c11c415180ca054224ec0910939128604884a08147022c05140a78116029a261c51309850cae377832a86531bbc194432d8dde0cb22acc6ed0ab1155e37685568aab1bb42aa43278dde0c9a138c08f04e1128e04884a28e271bac38947178dd61c5a2a9c6ed0aa509b6047826c90cb1bc488e486180da46ea42fc87d10c91fae43e87ea8f7b21f43de485d911a222a415c88d10551f2e44687ca8f3b22343ce4821910a48d2407c88510412036407880c8ff3203c3fc47e5901e1f923d0c80f0f41215642f885c9097217c425484190be2102416c85f10591e7e42f879e903f21c440f46d391321b4a429c89910c1200e4018854906f200c41b47af90a61eba428c86710a11e9e43387a6802b221c00a4811910e20423d6c8870f591ca644a8728911f224c394488b91161ca2439c8910e511d5644787288da721cc36940158eaa00528a3c37103960b3c1da511580ce493a6b8c1c11ae1441e0379208a1c31bbc8fa50cf8e061d8a863c70522ed405604b91468f931bc488a44b3813212ca060c093018109160378244849b01bc126424980de0922123c06f048d092e037824a8503025c14047c3812e4382390c6f10e4115863798560889b01c4226415980da0562042c06b010902fe04980be817b024c05e40c38126030a2b3c6f30acd158e37985628abf1bcc2af45658de61592040c06b01011c8e37887228e4f1bc439347258de21c923c1c095219d064e04a8192832302540c84197812a065a1f5c04f220d034e08891c080ff01bc863407d87d601f47f590251ee2) (q (ReplayFast.packedGroup 6 0x3d161ca873e9e870bdc14b4f2d827a069278ec27b0d013bc642585a09ddb222418991db06f13b3613d83889d770c4c1bc4e6f8122022c7374eada40a454a737c5130989395e43d915286f70c641d6837a9cab14dc2d04e4185c60e148f94db980ce206c8e39195102e003411a4db5812606e26cac5c30b75361e02b80be9a131ddc40a4c8f84c232361fa8463170b10dc445d25500f121d60d180a08fdb0b241e983b48f8f00fc07f826108de01e23e2c60b0cfd1f062e581bc8f6b397430e8e548eaf012c05f46a18bce15142da463d83aa04940c846058d2a13722ffc5af0f05175e06e860b23dd10c6302872f0bfd100e087835f80a24412158c1d502b107862a285bf0bba16d20dac2cd03f632320d0c0fb008a130405241198322065409685b480fb01f408c87ed22661d5a08cc11901fa046403e92950232100c03e81b5034207846c3811901e63d220f0c0f3059a07ec89980f703de33b402982b103c23494915811d1b2a0dc413887c70ffe451c197815901d603b40ee8db50e82446a0f0d13308624a6c6ca41a1859a07ec1af81a100d603cc445907520a64a420dac11900fa395c73781051b6105f63a086be823304643da8119080601f48fa81b502fa18f416e816125323cb20bec07d08060464350816d20f606d48fa817d01d603b40f0816d038207ec03383711e3a044c8598ebb0f8213c4851856d0b7a175c1854797807a01e22ebc3e107be0e342eb85d91f3a2e1439c860082fb07040fd80671e8604740ac832f02da05f478e907a82fb138483d82cd03f60dc40be82708d4301f42018119036a1a840ee8f428edb184c43a46a183820b340fd80671e8615bc0b6907b21463c7435084f3216e0b7c94541b5836a47d47a1863da4563aea0dad1f5059a07ec033808f038206d407580d91e86077431e907920fa139c3c4922f236118f60fd80671e3a05b485784e7216518de31b863d0dd106d60e081fb00ce3d0c08e8159065e1db40da82cd03f6019c1b88f1d04e213840bec7c50f8e478c3ff823b228e18540f4910302f91db60e0856f0eda3c740da476d82da42bc27290a28d430f4403683711e3a09c427087c70ffe451c19781590052006c08b918f1e22042c0cd80f105fe02f20bec2cd03f6019c1b881cb1e3a09c43e287c723c646b411d817d0bb21a8485c411988060b340fd807d023234e41af8d871a721db4089879720a636523cbc76d02260b3464781c103f6019c1b88f1d086209c469287c5023a478c3cb8d0919da067c91c8f449b53173c39f4d0983f60b3408e879700da13840898093056244b23cbc0eb05be05646dc832f0d4208ea3b6cd871b621db46ca82dd059a07040fd83d92456349408d905301b2042c676819f238a1e5a647c05300b233b46478d4e8edb07040fd80671e3a139c2728db51b5210c4778435f83823424947815b237a0d7a08cc403059a01f4720811922663ab208cc10f1e9244fc16681fb02321db20d0cecd02d2417a08cd13f021e01ac4459113010a41d400c84830232068492990330af9390603e840322663902647c19f191d39061668e411d5b44fc7418f531cde380c0d18c8e9c8344fc16681fb00ce39043b6d26320ea1db2720d13f021e01ac047888b222641d400c80370232068416e83d924a60c0c0e0828304d646dc91792250efa3bb4050815b1be11db67208c8f1f6906867258c8f1f75046678881a10232323c6ee44039d5a1db2200c40308021ba27c7c08f059e488a756c07d22663ab278ec08f059e0dc48f34ead80fa44fc7c781f9021e3d64756811902b606747ef8f1d1e22494c7f5529da33608d294dc2dd25330f64945529789f2113294acd391cde03dc70152938292173c0dc51938a7a157a158c2b12325395e07b81051cad4a4694881191e2203dc725529181ee37721afcd9506be3422947c19d1a114a368cd8232a517044c185528988fa1132943c4e710414a1603681db01e13a5e01781429c2f0f7c39f41a19c2e068474b528383ba0562940c05d0855497e3488684a37b34946c3922b237a34241b781190f2d494e8c892518036444a8dec1db05ba0f641a083c4a36348e4135505d87960f341cb905ca25b03c40ee8db509ea446e7ce8db8a16b044c296506f8b9a1cfa82ec31b071d414e1ec82dd0615412e1dd80f0a0670b740ef925a9dbf077c76f4f9d8d4e3e0630586849ebb14f48bc4f478bea146279dc3f1086939be035888a80fb01f480e807d1cde4022794c50923dd3b7e175911a9d87182c3254e6f80fa3dac83781fb058e3b0c143826b245e03e4047806700fa07040cf92530f1239bc01b80451b0e412c8be905d09ca414c23f91849d8701f4720807d24c6361c75dc16d20bd1f0685b84f5216501f603e87c11d7648ac794816320653aee76181692065323e1448c8e9cdf00e407a8c8c8f8344b403e906f00ce0b1c0818e6f1eba380c04781fb050e09ac8db8ebb1d0648ac78281c3244a1f040b08d388f830b1c7ae8e0303f63aec741828704d61f148f1808f0206013476f91b10f813b7e12b9113230a46f47c04ebb8206068c02092509cdf39bc76f8eba9e470c4c1b94edf858e07ec76f803924a53b7e0b38ddd245605846f84e6f9dbe39bc791922b0ead3bbe26080a29dbf4a0401b90b524be4a0c0cf8041008a3e7412b91851dbe48ac7a3848b1e75) (ReplayFast.packedGroup 6 0x1c8a03ec07d12cd24c694e807891670a3c714407d80fa22cc4e449118132025c34180e301c2026404b8f9c921b026404a85c50b7123e61fa91a0919f0384458c02b0489229e3a6931480fb01f44a846098b92182203ed3171cce23e4458890d00fa233c453868d117624c437587290fca4cf48fb48a78dd603840498097005602540ba83191eb637ec781828d0e521fe41ba8331048a3d5a03ec8b100fa26e22ccc5210c0d01f647c88b11cce24342cc88a70c1201f439d874f1cce038406f83cf07cd01f604c8097012a1a1437185bb00f9182604c8093005a0064348934c8b3323e44588e67121a26e42e485bf0e72233c03ec3190df61bac07080990126025c01580950d0a1824305824d00fa265c347809f21c637ec2cc89ac921b251c4dc4909812600a400c8095029206ea458c8f903d6254445888cf0bda1bac48485cf01c6035404c80930d121a3c4cb84dd2696136a458c9431161231e2e884da9163399c4a886fb0dd6024c04b88c70b0622c48a988790fba21748708293051638a2484c85d10f243c247ec6a70d0d23e647e88f91211241673d819f1ba923e647e8e67262e23e42e785c7122123e645d890d0132024c04a88f9115605d46fd8f6b1e0614f448892b71ede164c0b289011a6645e4244890509763db2488c8ab03d6244247cc6eb012602541cd89470376244409890f111f24d3e43c93258fba47da484c8f906321bac484858b02760ca43f187e51082220c2aa90f10a6e4c929a6c4dd09b61484214534b883614c29a4c329268f1f944419152a68b024c00c809700564caa9a1c093012e4ca415b5341862204dc194533f86220ca24a3c39b012602544a3526d8e1249b299ec921117604dc498533b833e373299cc6eb075a0f2271bc289050a38da985c7df21c141fe7ce86829cf321e43ee90e09c2b38541438fa2914f229c45886fb042a43843f288831295399e45983689cc324dc10a88ec92c31bac4b049639cf2067c73c8093012e06746e84961a40a252e32e8712928f172c0dc48b39166250e1cd9292927f04ec19493331257161448fc5370aa922ce0158029064a1d3498b88b3005200640a180e3005a1bc429e870523ce15ec83f87209177026404a85c1266122ce014801902864c5c0498095124222ec49f88b3123e250c18983290fc621047309339013214dc4a381e103d6252a490c921027204dc4954921916204ec46348bb917600a400c8143262e231c06a80192226024c04a8e6102c6058468648bb805200640a180e10056091406a9113262e037c04b8095124222ec458831906521f6c3f187e71082258467d8cf506620f3c6814961863205840b68e67066a1b242aa4921805200640a193172616248418883290fc621044b180990126025473081e112c214dc99cc1630aa9258e0f589629cc339840cf8dc89ccf399c1b88e60a61700a400c814301c2037c1e783ad26154cde2aa933586524cce3f28842a527024c0148019012a4a4c0d953318a7e16ea997c30b056d189631286e8a65b21cc3b086baa657089415f486f90de21ca73cc093012e02546fc81a31cf132362758c8ca65300640158224a64f21cc3b086bea64b026448681e112214c2e04980951cfb4c2c73e514da29a2272991c68b111d4c363f2930ca6431d94441531f8a62136a98ec31322414c6e2ea859ca633026404a9210a62f00a406f8158a62b1c143924e058346067470253138ec221ca83dd07b0ea94c469508552a61f1cf41f6530d91061c4a73ece7d034637f2985c19d033e375a984c2e1040e091a983c2db2605083e106820f0dd14c1604782c50f114c0e0ff8246a603044c297528987ee4a2297fc61d08754bf62e18fb4a5f7075c1c28190a5f31bf43a244cd8b92133439f52f785b20c1a97ac5370b394b9603692e4a5e74b740788095071d4bc625d84b71bb14bbe17b90f2a5db1af43b0887ea5d71a1c34884b2a5d31d2c973c70506ca1c92972c0710af9222e272845d111610ea784c1f91e11387616282c71c394b8e02c8148a5c3072408d8178a5bf487405052dd812e0b8c07852db8d221a0296cc2e704894b5e16e83cca5ab04ac8bd52d380ba0892968c05d00694b3e0fc828924314b36306870b0dd14b2e18083990d2a02cc15e440d858a0bf42069218a59303bc06e8247003a0202956c4ff25594b1e1c29014861b0e841338388860b0c3406d83049013452c40452c5876e0c6c1c452c3875a43348698746a583174405d81bca57f2ccc95ec65d14cd4aee1f690330c0d4ae63a6873ea56f171c2af414d823e06420a3c14d0036051a95ac27b1bf14ace17183cca56314fc2af52af821a14ba956c3ff08994aae3348720a5531a4c39f442d8dde21ca211c423003e10b2953c8730ec21b0a952c10d01814a8e18887e5064d4a86420888ea53f1d2c94cc5dd0c014a562e0853f0ac14a4629f8564a51f0e941bb52398d161d52911c68b1cdd47d6386857ea3e71c341ad51e78a7a158a8e2c311074e0cd28dec5c7236314f42b0518f895a07828a3c7f3229647da896c27b2261446e1d0838aa20b170c25685b4a17317140c585b6a16f1abc3a150b38baa167a857c8411102454a851c08d0122395429b907d909241ee41e8554a0f31bdc8a9507585c60f2a82fc5130d161312829c1410ac93fae28585f69f77062c7dac5450b6d)))) (q (q (ReplayFast.packedGroup 6 0x9e01380170aba1724212477da762113c07480d70efa14b2691cdaf08a6369a24ec4bd09391df632688e525ca1df470e8d22a7d70b1c0fb828f27d54f7e06b801727bd4fae3d880a508661de48f18234a78f0f146c94e1d80e201ac6078c0908a6301a691d3890bf617e4691913500d635440378d6301ce008c00b8e1d1afa093c6bf88db05ee234c9c0c39d028535fe01180171b81348e038806d00d635fc0b18d229c3b0f7c9454d7f80da01ac22981631a41229612793808fa314f495b477da7da239432692e5096a131c26a84d3089e4e743be93c7277a0db23bec5fb0bf24d443e8877d0bf2009489591508fa301c403590ff07be35fc6bc845f1af91df61e882ed0efa0e64160477da7d601ac08180e700da009414088a50fa238743be8d159a2a058c6a8477d80de01b40358043014a1df43ec82fd049e358c0b18d169c3b01bc03582c7058a35523e8c06b020601c4037806d00c233ac66e8ced19be336470e81c3049e13ac3e853eb81ce01ac012828305024fac66e828519c14fbe986933ea7db113c9f253eb850e0a3c6a153e5a78e4e969f693bd0cc94e7601380170de610a2268c027002e13442ae8424a70f134c29653478046005c379814899df36c425e8cee9cdb062c18d838a9a0f4d1c8fb464d8c9a26d2682c6cb065126ee43c87dd267d24ee49d847308ea42b249dd0a508ee42a2472c8e500d601c4683806d02c239b2472c93b0c9a113c4dd938708ba23949c48e9891cb01bc757825111c926ee227893b08ae11848de93c71dc524ee035893b27663434229939d1a0924ee326806b1276114c682939d0b2626ea9cec44f237a4f1a49dc06b1a1919362f6864d0a2a113c07480d700e201ac49d85311b5537061cd81429ac311546d0493b8c9a113c07480d70a6224ea4e5c6e30dba15ea4a9d39d1ac924ee28a93b301d2039c037806b1ac236ec2c693ef139618743538dc091e316c42f5464da7ca194428a893b08c24f8c49d84610c9a145422793b301d2035c03780250a623fdc9078fc304a223c249dd3b327e24fac2c685811396268c9dc893b0dea1c344a9933f274a1f6a9f5c515089e4faa9f8c515089e4ecc9f593ef8b1a16044d193ed8e124ee29f5c0e901ae01c49f653e58a2a113c07480d700e24f949f5847727db14c485253eb889e03a406b80710a6242a29f2c46108c6145422780e901ae14c485e464d8a2a113c07480d727ca193423185311ded4fa63ee832ca497492c21e464d8a2a113c07480d700e24fa2324c64d0dba19229f4c5311dc94f9e2e691b0a7cb113c9d9866ca7c714cc38b53e188c24162826c45720994f7e0d780bca7bb068c0ce8e00a7b71bdc3a153d9895a19fa9ebc6950176137a925d24b09394f561d2916ea7a70e5c1e553d187ea12729e7c8790fba0c9a9a7d34f0e2d336e66d8cd7279b067c67b4cdb8346067466d4b85a7923612003c013000e2e129cdc39727353b7622e84691db94f2e68384511a094ebe036806b275d4f2622e84692091342668480a2a78f009c00b842892871c1c1b18942a78b1c1439153c38276156291ec31124793f46038806f00d635747c6cf8d04b63f429e0c94d046226fa9dfc24f04a235f29dac0e901ca01c403693b4a77b1c149dc53bb80de01b40358d6302c23c7a732c06f00da01ac9dd8d1702d639929ddc06f00d605940af8cfaa77301c403693b78a7a15ea9dac57b0a8a17aa81cd28b20714ece97280e901ca01c403685eb0e0a15142bd53b180da01ac68ecd8b02c634729d7d3ab1a0201b403593ad82b634729d5c16102ce39aa0a8c15104754ea6011801702914e9e036806b1a56056c68748578dfa17dc42b93a5a1a24e8e34c8742a7430e9c8ae939f87aa2034451539d849e35fa960c39d25814e6e2e2818b036d4e663ee8328a72f039c06b830aa72b085448953938b8a1cfa9c8d33323ed4e3e12a82511f414e36114938b802610f29c4c017004a08929c3c0e901ae14c2995c73726554e16889801d04894e0e33d867d0c891fb60e287eca7030b1c11447538ea608d29bfc6e30dce08429bec5c503794dee1f8845308694de60fb937785aa08d29bac14902864dce2e7855ea6e310dc0688234a38314648e08832a6b3012c9ac536fa24611329b6c50708994dae351860b0c894da6267936787f212ca2d7c5af22f54d968ba8244a1d30e5c87453638b2e05fa89bc1c9226d101e2a384070dd14d8606b80d507f2016c01a535f859a08ea9aec05b092e109a9adc5c3094a1a829acc10901014d5e1ce81b90f824d5608f917aa58b0e4c9625353a6a604dc09d8a36a6a727fc09c8b20924f249c456813b1189249e09c8137124d24ce474821512654d461c9873ea69b14f49a5c70d0dd144ae3a7912aa67b01348c253378e0e4aaa985c6c90d964cda301c5cb0c054a7625684dca4e31c342ba50f18baa166a261c78f0985438e1ce869501760af27c0c01b24e13dbe04c80971f012546377930a91e7399c47989510e0a23ca4a8c74d0e4923ce33388ed138623cc070802b048a399c4a88d3384623f9a479ce670ca234cc7b7894321c6273432b88f29edf34cc7b790e38cba194c4774f6f9a663dbc38288f29edf194432b89cd1eb71d344324d339a661c0c73d89c89e07111c3254d339a6639ee32e88ec9a67399c3288943139126b638189438e9a) (ReplayFast.packedGroup 6 0x64aa2fd15328bb21e4a10c7dd10765082950c6d10aa9341642e875510f2452c68287128aaf4a842ab53a38dfa4e8aa2dc24f0c4151663828574a8af1c0c3225455a2960cb2a29c40500621bc4382857f080e0c6c0ac5451a7d221e2a27c53721e1513601a832310cf1524374406180c2219aa25c6e30afd5126092857ea88f05542a4812ea88b17549d2544382721c52a20c01f044950fe18082c0a5731bc495c51579d76455c870543da2e2454aa1dc3a5172550e60738034a86f4344a17543580ba137aa19c5231daf107426f49bb93764332769cec91dae1d0476954258dfe0e9ca124c3da2960ca2618cc3d18621d0462054318dd61bb4592542f8d324be2a16c85d10f247fa8c0c61b230150ae1d291dca8530be495354278e0a1ba2a12c2311021508e9098744999b17d46664efb9de617cc77d54218aaa1b4419453578dee3ab2902d2050e2d33362f98ccca38304048e0532b8b964d5a961c6ff2585323e2758c8e9f1f072c7c751d189e2474271bc7332655385671b8e149a671964699488b8202222a545c50b15154c1634993049e3f010c78f4f4d80ce3d326b0c2db270917e62318d6089a313442fc5363839a4d8a94ec5c325394d36379934ca5ff13cc97f4eef81f63bba43ac04110e909a6167826887931bac1e454178b8a505aa08c5c128215016104940491e30764478541f83b242327a5c0411e954f5e2e893d6a83b0e9c8ae541b83be0d227ddc5c51f750ac609282b0a4a7043c929488d821e223243ec0f510f916be0ec85aea8331d2c98a45ff83b217fa3e1c2e10f85001e30e8006a82f062c2dc5415831616dc373838ea82702340478ebaa81f142417280f09af735ec6a782551f5135ee12782511af539be28985f6898b24d437786890f1e02440458689281e13142858e6f136e1ce43968606a823062c9f850dfa1be0a5aa07c6911329503618d8358a81721ec8ff540985b6092aa03c11d003600c421493e7084d501619d8248a80707fc12454018dca192a975d2eb0d014ffe07f8006a7fb1b9c1ae443987e210e23a9c2851e69001e0038752a7f714249afc1df0bd52f1e0fd935e951b20ec2aa46558caa196c5f94a8b88ba40aa449c8930ca619745454893951a195c5e3406180c2224a9fcc10f0615219e0308dbf10ce370a49dcb15177204f4514406180c224ea688cd2d02b634429fbc70d0ade0d729fad3f3178a197454453f38cbe196c55545af825a16ba3abc1090ead4fc629f85b6a7db07640a653eb8c1e00d28c0c6f723021d0a9f2c3cf079a4f7e1c9838ea6db18b49b64ff9825a16cc8bd4f8d9f1a09547fc48f18a0223c29d8c12523214e763488611095619fa9c3c9df13d608544ff5381803e0fe49ba537b823a0cf40ac53778e121912982c27b0571204634c8745113a1fac42f83330d9e1882209c4650982011407d84e507e24dec40a91c7102220cc20985850a3147460468069039a1d6c9bd510b87e213940d08779238e10d2817c61d26ed009e817802702ce01b403581691a5142ee2e881bca15717342b250a78a6e154a84ec74321a6454a452c1f71149423e09891bca11b16c40c95039a43248bc9824e0783460674703502f82b6009a816c4b5084d40ae815846908de42a2815d08908ea423a7fcc2511f4d3f4600b91d09f8b07840c94f4b83463d2a7a6c08f03f600527a5c0f701453d062e791b09e7f17342b34d6188b6358278fc28f0149385e1f08e169007200c2ed423383ee08ca72fc699074e4be270ec397032537063f2832c91cb1b9c370857e804f009c2e992e491b71c4c8b6832891a7117c2358d9c8efb1d3c300464d88ba41822fdc47320a917e62fc908b08ee423a2fcc46d08de42b2268c45708c6118484f406188c2117423190bc804f113c472864d0efa0184268845d08ae118401388d30c0e113c22e845708c2009c72f806101ce035c01180170bf217ec39f8f3d1b820c222fcce5f01d2039c06b904f2516236c2964027804e42742fc90969aff07ec11448d391ca19343be84d108c235fc037806d004a38747958f1f241e09547898f3d27be37cc14788d29e7b008c00b93809e730b349674e1d82c21df26bfc44f08ae118472f80611c3a35fa72fd39d195d387622780e901ae1cfc348852c9aff1184231845708ba113c85e93e5212d1346472877d09a201c449d844f1c391ee616687b889a31df4036807109a2058479f45fb81d2035c9c344d18efa11b426885fa91b70f7c88583068bf701c403681611e71134606b844f01d214b432688e50efa13442fc8061004a4e7490784d30e7e17ec6bf8e5f1e7a0e7446982f711b53cf64728023002e050a72fc2ed04aa3f422fdc73f0046005c6e0807100da4e5c0b28f2689a301842278071215611b4239908d214e1344300406181ce01c43a780611cbe3cf42fd928b205d3cf60389397205611cc8164e5f8e9e039c22e84611cbe17ec9cb90369cbf40e485d4061889e03a406b806f00da018401280ff1e7a117422b84611e8209547a5909d21763d34907852d1f8a12d426a803d03864fac72f4f4b80da17ec0b08f4a9e833fe42fd8ff69e7b0584038806d1e7e3d0423985fb1e791df6472844f00e201ac3be8893276238746d753b180e201ac449844f276238746e153b180e201ac449844f08b238746df53a5a2e247fa70ed3a52751)) (q (ReplayFast.packedGroup 6 0x222a9b7c70b2b9a1ba25a6d5bd16992cde1d28b3694d70fdc9b74a69aba229a453550c1a182351c9c78f8aabc308541314b738b1a2dcaaefc21521c157761ae81290dd1576e0ef857cabb3036c06c83caabaf407c7db82852019575619e857aaba71c3443355cd863a574a81ac0572069570e076844ca1871514ad950c1ab9a570a843d0c3210e1d0486055d3863e00d2ae8c3a7075a29da86ac2e9048d2ede2c58591176d427637b90d496df1bdc84e4b4d96de0eb45a655299fc63edc1288d8a977754a45dd8be0ab9f06242dd55cd84b6093c6ac55cb8e1a152418f86e8ab93173c8658035027e1582ae3c5d32815508e05d88c686ef0e94a1183769ddb1bbc77655c58b062ce2ae1cfcf271e35d2ae0c32507f556fe02d8148968b2d9c1d68b44ab7b0e9c1d28b40a3eb055c8fa55bb8fd62272adcc5cb28e956de09081230dd156d63768c7e8c0b174430255b38b8a16d2ad8c547081156be1898311167556b673c91feab570be49d055a9823e06e2ad3c6e9024e15eaad2c3a5285d566e287959aab471a2c39455a1815e06e2995c0f1015e4caaacfc54d0b6d297e1d28a5ea7d34fa4435559d84622b92acdc4110b02425aaccc2f910dd43963768e550d164392a05d40b27b5565e1b483e2a0970ee4825559583060e32ac9c6930b9644aaac8c39d015e0c0415e4ac58b16164c562558f8e12191aac6c57b250615d2ac5c18b0b75562606d80d90799561e2238494ab0b0e9c1ea55838bba3eeaac0c01d029155fe2e586068ec71c0c3a58762aafb1d2c2cc557b8ece50ba28ec5250a3a03c2abcc5cf0ac155de1889572aaeb04c4a985573aab61582ab8c30f224155be38486e927d718349f5556d8b162b42ab5c4190ac948ce02e9232aad31b442ce511b90f221dc42390d122361672a1ec6f72879477e02e91deaacf111c24755658a8a3652ab1c5470c1a5262966c54725991dfe3bf8518aac31b949bb5039858a40e2aafc1312361557605b90baaab704c48905477862251da950c16f036d401602c9004907b161409d8755224220f4950555982763702aabc6ef23ae1b2c8904839907224aa291c2310c41146e28d8522a663173c0c59330aaab52e410a8a88aaa708545495551827654c2849c5790af614142f54e538822425c84984bb1ca5553e0db81b900a60522aa6c2e926c9552e188893ea1ab43548a94bbb8b1e2eea53fc2f705ea29faa93c68d0ca61a64a9355498a8e1104204554785ea1af2aa2c5470dd1550e17b886eaa830bdc993553f909220f4853553d80ae06ea959c38f25660e2aa9dd537157b2af417c8a56aa6f0bdca9b553982764482a9bc2f5150154d62e98fbaaa67142c2e985f69e071c24781553186224482a97c58b299954b62239376a15f161c20890af214d14ce2999152a5eb439497a5509876e5422a95c56b0dd14c6e29b931aaa5316142c48bc0aa4f0bd4a8148118dfe2042a92c3110df60ccaa91c2f307a94c7e049809901aa038c98f5521812a0084a8b551faa260e22a8ec5130a2a2c4aa8dc5130d7554661cb81b6a40b1bac902551787160e3404b9512aa2b025404b838ca10717c42fa9082a10b42042f99084aa270c841918034a2431bbc8905511871219e4374550f8a2631faa86c6f72691542e89180df0bd55426386940ca8f314d43689478aa0f4e7c3a25505842a0c9aa81d2ed23fd54062e79192a9ff1a6432986baa9fb51bc1d3939ea8f351e42b254fb82de1682a7cc215297153de37d94a4a9eb14f4a2c54f38e16183c37454f1821602f2a75c6e30dbe53aa61ec6eb18793ab63758eaca9df143c2fb54ed82625142a75c2410c9d53a63728388a9cf0c6c9a654e582620692a71c3f929c3016c21353578dd64d5a61ed4a50eaa1b2c61e54df842a2a92a6ec31b07820e2288dd16f02de446aa6dc6ef254553661d390f2a9af1bc418d87070dd15356377885c8ebf1d7c38954d386360e42a68c3a7247951cea398574a2e717448b954cf8fca533a988c5372621533e3658326a99b04eca2f54cb8daa1b5c32254c9842a2a626b0c10f1ac14cd699a8558a98f0c4438086d2a2d30e848b454c58dee5292a61c54524e153062d986e8a6231bb498853cfa79e4332a5fc809065952f610a832ca9771c242238574a9730c4419354158b8a0e5ca0a4dc19b821ca2951d2a30e5152de28180f0a96b0e4c18d83b7071552ce2c1813d28bd52c602a80bea94f0c44a5354af8b06517e985945ea95b15148fa54ab821a02fa9f7c6f90cb24fbaa54c13d26165142a53c213064d52963778eaca947123c0288496a9430c6c1e18388a93f1bdc37e8bf2a93b0e240eb8192a79f0c449e7549b81720af2a4cc7090dd1525e27b8530a92b47dc19483111679524e0ba8a28a8a351448a954918132432c2af856107f204fc01a548f8e861aac2fb548d83d62892a45c5910b262efa829c0ed0799395e2e6842120a51fce3f986f71cad52261cc92b8a90f047c0a154858dd62ccaa41c2e32903075c1e5547f826247daa3ec16f1d7551ee018801f029151e609883288a47148c078547782760ca2a3ac6f10e961cfaa39c6e30c8951c609d8714a8df1bfc1d38744a8db04c40b781baa8d71c242ba54698e12193a98ec6ef263945b68fb916d23fd519e32993a32817502c44e54658dc61b742ba5463a2b21d12a30c1d5024a) (q (ReplayFast.packedGroup 6 0xf44b5283df07ae0e4c0a193ed005e045cb4f81c103e61e943c981792d7657ec6b583711b013c4e07b968d237a5acc2e3874f0c02181c02d96a107a217b487a85950b625a7c0e081f302861e9408b879302f5088e793844f0e9e180430380f707a217b4111873b09a60fa492781df1a2a49dc3bd87a703e60704b4f811f1f89345668a816d1e2540b607b92771ee21dec06782a18f4e07ca111c44f00b603dc1e893510e7e4fb40a1969f005e00c40e081f30f4a1ea43d187770fb249dc11182a12d5a5af2793cf2702c2353e0b18d7c85430a0415082c31a9e40b2b5ed6bd02da0584792422380ee088c68a56bdace6350ab5dc16d02c23cc26a7c08b000200e44108d4d09d6353a793cf2b1a361184793524f80b6493a816d02d01455ae688f920ead67171c8de855b0de61d3c30085dd023a0774941870d00b6026cb5981432d6f0e6c0dc56b5841e0a02b59c06d012a06640c98393258a0edc18d820f07f65512266c4cd0a0216c49b3411983ae0e1408c56b18a024d9ab57c2070c5e091ab56c287058a0bf21ebc3d72d493a8616982cf1d410d1e1b4866b06760d1cb55c6290dd15aa6adb814287bf0f7cb52c73f09a642d2b50d1bd03365a34b50811f2d495a9e1698820ad4b171c3a78601283e07647e256a180b6067c0cd8143023a5a7eb50969ead470fd42758436ad4305b40b18d12ad3f34f40b08f06ad3b1a34563569b81b203b429656998b8e181ab48c01b2d215a5e18c8374ac3f07640c84e699cd2587c67f56958222181ab49c08f011a37e2206c1f9050a1032b48c031084d570601980312b815a3e0ad8dd4ad1b1d3c2e3917d0c0d5a2e0278224ad130e7434995b8ad0f0444246853126b214a427b84dca1f31d2c303508583ba43e2841d08321095a1610382e10489480608e920102b15a0e06d9112ad035954125812901d60562905c10f241559fe0268148801f36e421b800f002608a29cfd42f05f24e7ab3ec2df247e440a7a3c4591e8d17de27a84e90bed59ee0328067066d59e62568d94acef0ba41255675872616dc2dd850107f2412ca8b567380ba089ab38c74b10c959be09c8558acdb1834225864aacd7099c34156698a0212cab33c6e70dc215e2b32cad50b0a2b7aab6c5912ad94ce634c86532671598e34892b8acc32e2c1d68b5cacbf432c2af565d896216d2b2dc5490af550b6375942cacb301745ba52af89924aba85bc859113642dc2fb51a38e961c82002c08d000200148d153ff858e4ffa8a6c6ff229a4572874c69121d1595e0d381928f0b018c3c25655a2ea0922b29c09701260adc46a56518c6a4a2292cc11100d6077c92c564f89d60fd421a564d824a507ab25c10d09ee132405f801f096539a60b381611cd14fc62e093f09e270584789564981fe01e29d3c60b1e3939ce03693a702ce058473944c38d16130a8acd15923ed4ebe0a493aeac8f0e5c1c55645893619fa9d4c13d267d4b961898374a30316448b8515586320cca4d1c61d2301264e22b909a9273173c8a4491b92361c144e2491b8e1a1c244d18939123525362e6855e927324e4013898492731c3407480e51eba4b942f5894d1326170436f868b2aed246e4da89391236455443b90d125ca174c9d149a3936a268c036806b0046005c2c881492be9268e38289b500da01ac4d193a90b0a57d2b21d46f2b764512b20c31907460cca766c3951d9958fe78e827b29d158f632e82f50d1a540a78ec6931e39567e1b086e70af5181605d8604aafb1724abe558b8b8a562a301c74f0c054c161ca93049e3f03e478f529d8d224a7243ac0f710e94eb62df93aca90b1714acf52b18b824ac29c0c6ef29091016202938085430a841134fcd8c3a3f34817563b86020bfc0785639809a0202b1bc2f921e558d609e91f6884b016c2125633862645c609b93488e2f45c438b56318baa4572b17c29b07d150fe057943eac5b01448c2562b8d021f0c3274db5812a36d2b14c095013216eaae8c4d11b4657446e1562782aa15ecaf38578ac4b5734ae956238dce47cab10c6e1212554861cb8095012e037c070905d2a41030608480c0ab671714ad9543981c250e2b0fc16702b6346a31fc63f0dd158761cd87c0ac37174c300561983be0f2aad9d5b30b761a840ec80f0ac2f1c2c3255615a0ea075c0dc5613837a06e408f92e2ac230c7c8bd560f9fb209446c05545806a061ca8b553f8e1a5512a27d53f289d518e1d2946321c12f262c88bc8a75b17747da53aba7564eb4680560d86265812af1c2152bc5582e365874690cf1c24433500d812a025c1c75001874a578a7ffc73103793e661d2952291673ffc4598f969c57403480f82871c89240646a80771201385670a90011c560a3c7cc4b7581322dd2b04c5eb11e2581e0ef838aac0b0e941ba560381aa0384181560186da0d62affd5cd2695567e0c4959ea69715149a555f781de57daafec2d905be1a02afdc2d9050157e67db8e45051e407aafbc0dd06053bbe0228eee9f93075c8bd4b7587f200d25b9cb7316ea161c5bf4b738b062dca6e2cfc91b8a09447fe55f5abe257ce68681611ce157c60ad81671a5157be20284b2abdb362c80f82551fc550c63779430abd74ed497255e985ce091aaf3c5050899579637f91c4abc7548c40490e0aba311546d65065a08641943a09068ab7b06142db538f807a) (ReplayFast.packedGroup 6 0x12f46938d211e72109c6a189b09e730264692809319b2038c06a802d003212d425e8d21084e1d8c29748cf919e27226bbd1c7086d35b640e8dfe99cf038c06f96710bd5233e3288ce70e06233c7614ce7812a025ca6986511286339c4b383a512ed339e00c802b044a025c0498ce71ada35241448f391a92038406a825d061635da79cc0e101aa0c2cb294d6f812e02546b4c3930719350e04c80951a6e16e2670cce11a860a3c6b44d3781c6035401680190b7e22ec2e1852f0856124a46ad6f711aa2722675c0e101be025c04a833f27c92356328870311aa1c8c3968f6e91ab024c07080d50032025c01586511a6e250c1128d4d265e024c67580971ade0a24b0188d504ba35e269bc7030c2a038404b802b012a1944122864b0dca34dc9ef8e669a6f038401582451aba0064b7a80971ade094c69b91cd0f7134de04b8d6f03f6025469b809319d6038406f82891e7209a41b793c6adef5bdc32b88ecadf315142de56f791de038400c802b048e357412996f5844a3532b0fc0310a963654b0f85b4ade70e5414e82dd071e075c07856d9873a5b62b78c18b2d6d129634a82ff2c7614742529118addf09ec1ca9305057e5bb608580beadd33044b748cc8adab117423496d4add7174c88256d5adaa32e2b74c45d197138de3298b3080fb1b6c39b802b012e0064049900d1c6e01f2b73c4850af55b9608080ff192108de0fb8251046d4c3637d930d29715b8e92a843aa48301749208428a9bf537c56e56e18de2199ab6fc4810cd95b76378866cadb7062ca5a56d9ac760fa2b6bc27b25895b56658805d2d8d5b4e16a82c7192d5b460fb96cf858e08d2663c5f10bea331ab66c4cf08555b0e24a84972d86361e26a8d869a1303ecb2784bb1a115b2e2f28600ad93014481256c78de64092b62ca3b0276280ab61c10d0212125ab60c4472d7f1bc41a356bd8e160d82b5dd58f28d25ace223866cad5b1bfc1d68896ad4b1a4cb50c60b0d015a7e2e696628a471c042915203a4065782a88c3870bfe54426d4c6f3073a36a29b2c2e726c95a36adb8034acbf4fb42da565184ee44c2918c01d246158961a582449e633cc48d85607888e1912a60d6250069505e2569416a6430eb437d86591f264c848ff52fb83b2581a8aac5452bdd3e4e118915492a73e4c4a98d529f273e4c12a82511f5d3e4e7c9825b1fad0c5618a832894ab0be452a503189ca13a481852cf8be607ca927c06301fe0b149324f7187a60b247b851df806600ac012801d072e547a893c5d527b540ce2df85cb032540b639c873d05793f362e7965e8183012c0604fc58a7a46c42af805b22793e0e8de85c71e63016c2af4f2b875a0c641b94f27a9820e3a792c6fb12953c4e349827b071a0e24372812b283e1a12004c28f002600243d987ad04393a0608f81230b6d39fe2e785648f4b068c3d24b6d834606746fb4b4b96da0eb45a5400789e6001a73bc0f500f137fe0e281050f1537ee86483a322c135ae6b58fb92042093c7f34d6b9ad609741298fce9ad73e8412b8f8a9a9f1bb442e4d29833a068c6ff48b19162376a455c8ab1b9d347e76186a69a3b007c0404d1b9bc2067c74349e7833e39fa458c19f1d0122ae0cf8e768faf37646e78ddb09e607dc1f884531f991e960ce8dfa868f1dec1a38aaa8f270854599477b8cba194c55444cd95e6085455a43df875a39f21a3c65717e50ab634692a6854322c4078417984aa389a0a6c74f07a2171c2f686f3013603dcb4696a1237a156c30386012d66088c0a6839b2d6e1cfc26681791a2a0a841ec83d724ee3e0c816877b04b609743d381f3038634b468b84870cd20cfc17393650e060d1a150c0f72d1a46f4b5985c72d420534379874f07361cfc300809b2d6e13340bc8d150086181c4a3822309f6016c1e885ed07d20f7c2278417090e0a84156828301421dec3d381f3038a070c68f42ad82260ab418342a182c20a82156c0e705be0b64ae486130d0d05e63a78947073605e41f482ad044105e63a786070c02016c34984d32ce6009401982050402109c2938edf0d0d0536b4691bd2d665a841e885ed02f20a0c0a688911a291dbe0f987a70fad053607b804301421dd43bd91e50f4e07cc0df80cf038a07040e1969f023e05341b792cf0ede05b479283851e6d1dbe68f92fb1a3105e6b4696b302f21e4c68a4223ad7634720bcc2232d66171c3a791bd0c02181cb50968d0bda1bcc3b7848702f11dbe1e880430f4a0a2427d805b2d4a0f7c1c98143005e57ecb5d8d6a82f317b41e880f72d1a5a843a785c70c0e1804b59822300861e94144811302f21dbc0b0816325ee35ca3b7c2a125ee3462150c3d102da3d3c798825f07b201e479b876f038a0a823d2c0f7115222ac05090330ef61e9c0f981c50386347c0b68f36844705e4b59874f0b8e181cb50968d07a217b41eb82230f263454147902d13ce096c12e84871a591e4e8de805b2025088e07b968d237a5acc02d96a107a217b40e181f30f4a1ddc93b90131a2905e607b968d237a5acc3a785c70c0e180427d855b2d420f442f686f3089e3c4c0bc822307ee449c1eb8793038607cc3d291df0eee49dc68a47938bda113c1fb91270f2634a42c991df1a2a0a3c7c189ed1a2e5944b38479380ee40b48ef8d1487af0f5c0b681611e550f5e6a78d1a82f3113c27d805b01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x44c61fa83f31bb6376423f80869aff023c6bf40d381a643b63588de4a0fb095c12782551bca373466b86b301a6377a815c61d09e6471c8f18437002640ba68dc24f050a21c2498c6191a36000e001800d12613ea60df81c3038237246e581250b6259348bd83972175117e0ed81590036378422c846108be377c66b910d1bc93e8e0e082b11b953e3e7c78de51f2b094c89f8dcc9f1f16942428ddb08063764087808f05aa019c30e84f307e237549298dd7010a113c24684371ada377a7c4c0210d5e1ac46ef8dd305ba221a7a8c61d07e213cc21e4795a28e4b923b7cf3507a607143b7462ba26e1e5497046258c56189279cc47d26d93ba61ce80af037939eea9188092a092eee5dd8da308ba425a5ddc45108ae36ea5dbcbbb0b262eda735c58b0b222f72482cbab0b062e8a3d2c7a5120929e61d28a789ccf50ec5d84e5397460e945c04e1f96962d241d68b6a96970e9c1d28b3c967f2d2c1d383a5167d36d60b481631cd536565a68d95074a262c1d395c49b2b2d142c18b47968e0eb45b449ad872a26b26afcd5f05120a146f74d5f9bd20a1c7864d5b974a289c09e8b109aaf55b4b324d558ae61ba26a4c4df00be17440a34aad82ae27a6386857893cb2ab44f4813b13c92ab609b81391559351e2e295bc9a87174426c44bd9a863ba425e8dde9a87130425b8ddc9a6f301c6908c0a99d733ac6504d31803e1132695d1b704d1306e378836d1835349e029814a9a43015c3798d209a4b016c0a54d2187f25b3268dc2d504b21e02689c6f106da30ba675c169185d339e0b48cce99c7338c30c861b1975338e63d861718e1338636b86d52c0d3366607816917ed30f61b691f2966f1bc41b68c02939b1bc41b38ca2937b015cb6349b193623ee47f382511b1926c64d8825904a6351a4d8cf8b04be35624d6d13103ae0e224d2ca39027628020bcc179134a338c12b8cde934b09641308e1e82f338f40bc8cf28b3714dc83e859a93170e941d38b3a92f325e40f881eb13ad25e654081e913b9254e095819091df254c4c588ef12f2254c4c588ef1a89266e088963893330e9c59b498b92a6097412f82531aad25e612b8d4092d311742288da68b4b043c04244cb89961694b584963885200ccb394943803a00cc21449198a7a5262480c6eb21e523f609e91209197381c68d48bf826e30f23adc58b1341008673d8020893b1bdc44b4021804227220a2c093012e3de2010c0e301c2026404b86510042219439686a70d050086010865110ca027e39787311b690086381875b01be194401088bb0a7a1c84849872f1f89008647e80d501c20c2c47e875b003200a40a28921117e00840158225003203540408093012e0adc24e890111f2027a45fc963117e07c4465449d812e024c15b809519ee12748cb8cd691fb19447ad4021888e008247cc289050e3a323adc6512ce22722181c39320190a863498f6e844f1a5487641c98d1a4bba04ec65108c640aa010c09d01c203544e4802103920c2c9a141c991da089c01080d501c20c0c12f826100c6026404980890032025c0158095043e0a847d08fa91ea23e9c7088f95048e0d1419f84eb07ea118c07a86151e1a3e8c21b81c9059e1d6a295d33b1ce9089e0108365044d0a8607080d5003200ac181821f11dd089e32893c501c6038404c80970e5a41fa010c6511286008473389ad11e5008601080df01c60354070865112860a8404b80951ade4f9437282270a5523be12c826104be3e2246ac4eb11f105ce8e3964e82e305c40b991a0919f0c6c80648b1812e025418d91308e474f74458449d8126025c670849d19ba0a14671449d850e0a246a242278dc2500204fc093012e37446e682851ba5027604e80d50032444a04ec09d093a038406f8651013e089c4e6896912860f2c4bc83a501c20064015824711de08946ad82531a91089e04f809d093a2354328861b01c2037c01589c912ce250c1e58977074a091c6ad409f813a127446a80e10032025c0158095063644c411389c30c36245c73082471a81027624e88d5013a186c4e6809f0132025c341872d119d027e07080e30d4d027607080e30d4e0384015824d0132357c275809319be025469880971aaa01a406f8d670c2e1a0c34386930d221b9448c899927ca1c8c04f809d1f1e356a467c65110c91c8e04a8d3101be00a408d81591a2d14ae07180e10132025c47e449d81c2037c04b8095119e1274370870b27c91276295899b093a053c328872328961912391c6511d86233c070802b2c4a2692295c099012a5be446789b10ca214ac46a80e301c2037c06a8099012e025493f87390e5e170c3848d370a5e3e742fc86490c8a262c3728ceb0e4526c604c80950ca216fc2dd86df0dc61b9c322864b134b33ac07180e10132025c3288f9d0e5a1c8c4e4452b917602640168019012a5594215449d8c2a23544d8852b133622ec2ca80991a4a0fd4275809319b200b400c80950a8a10f46ca88150856208c24e8d20933719444cd452b8ca21c242b5852b1337339c4e4452b81c6035404c8093005a006404a88bb24224eb46ca872f08561c8424a89a5137a266c4c5852b0b02394a4d8c9b10ca2233c06f802902b21c2c1a88ec29363185446a8099012a19446898d2b1a4a165c27883f5249634ac04c8d25012a344c2cb809319b200b400c84b50976) (ReplayFast.packedGroup 6 0x18543128de5100640543cd8dd0a02b033c0fd83710f723d463d98271a36e09c2401c4bd04ae09646e993c519ad1e6e33c94988eb31a9c11446438cee355221ec023005212f4079810501e213f46ef4229804600a425e8de7045203cc08280f11bbe13ec31d42299bce04946e581cb025e373c033808d019e18e440b91c70c7e376c30e8f5125fe10f46ec844f002608a4b16807719ad18fe2b7863b8e82378a31cc127024a13d42798de32282376a097d1a1025d0f1631d86430dd1034660a80d11bce13cc30a808d0e121ba43148de508c63e8c3ac40cf819e0f1489b831f182a0b5c1678de71ba219e4ae943c5819e0b0c097c02f0489034631c863e819f373c1668dd105a6375c1e28385006200a4011801b2a260b546f3802f182a19e40678de30a9251342b8812e819f373c1668dd105aa379c33d8ddd05a6375c1e283851b960dbc011920b1bbe034406781170be6165c9b188030f350f166e782c71ba612f401482c3249a0b4c6eb802301e20b346e882d51bce00bc60a90150cf20c04ae583c4a49b373c1668dd1058e374c1698dd705aa379c16184bd182a49341e783cb063e0f6433c95dd06a65a3c6e4524d85aa379c2818ddd0a0e376c1fa85091bc60b346e882d31bae034408b836f070a372c2cb93630f36209c251520b85aa379c25e84fd2415474627482d7102d472e12a964890a31a642f981c70ba6376c1f884e5089e041425e8437103221443578de51bc2176c34f87410b2a472c8e88dd7011e372c6e8857d070a06626bbcdd91bb60fc427280690132113c08284bd0a0259946f396af00d6043c9e2924524920b746e78dd11bae18740e28d7724995abe2858490accb140428584bd05be4f1424855bd8a0e12f416f93c5003200844468de4a453043c914543b891a044c04251ed85be47b28e5c10500d2100c6ec81c708a2472a9c2c2d104d543de08880849f2b12f416182cb278a374a68ec25304ae37341f58dd2897b50ec66b84bd089e5b3225ecde11f2a377c25e84e71bc60774b7b44bd897a375c0ed95c4897b3e546ef8105097a34746e481dd21ee378a68ed3851b9e3e546ef810500170b4c00544bd8c2a56f46ed8f951bbe4e146e7943b19ae3474242847f1bca37646f086190bea379cb3295bd1bb63e546ef93851b9e019c0df84bd2d5e49944108851105e146425a91010b2a17a42ed8de2ad5f4e146e782cd0cf6374225ecf951bbe377425e83f30a3220c4411849e9a3b56f46ed80ed01b234742265665811e0244b578dd0ac9b00fc6ec55bda70a373cade8dc903b6375c16981bf03aa372c0468f951bbe0414033966519ae11742728817238e03b4075964caccb5994b664f3b88a23ceab32cf951bbe1394ade8dc903aa372c04681bf270a373c033810503b6375c1698817238e03b4075844f2c9b10ec97f86150d4e379a87bd64d2cca379a7cad3851b9e50ec66b96f51bca5b1c6e98f951bc243dcb7bc1631b9143deb638dd32876335cb7b96f51bca4e146e780d903b644fc6eb8dcd22260b4c0fb801f21ee08d2b7bc7bb103a5bdcb7a8de52876335c9c28dcf089e120c2448ddb1bb2186c21c56c7adea3794a1d8cd7270a373c0df8257058e040cb7b844f090612246ed8dd90c360fc400791e12d8d43de30a861b21ee376ab7bd43b2d9a335ab7ad43b19ae1234b66c0d9010924c612c82d512615b1e06893851b9e186c27882391bc607740ef8dc90662375ab57c67b1bb94e16ae2943b19ae46849c25137a26e375a527cdd11b9a374c15b8285149d4e1606c80eb270959ce1838dd2abb7076caed564d9bc20364075943b19ae444c0b1801d1b923754b268dcf068a0912b26cde12876335c0b18dc903aa372c04681b301b2444c0278dcd037e0b4c0fb964d1bca094cb39822903ce277ab39d43b19ae03646f081631b9207546e582d32c9a379404280ed0c2a186c6ed84831bbe1ae48818dd2accb07746f181db2ca71d046eb564d82da335c1af8dd9010a12142468ddb1bbe04148e8563985360c1ab12c1010f09580eb4291a12b8b3724adec1631bc155b627183f3093d55962428de4aa47120c68e90f6aa0b1abc6ef54d38d62374a0a8c7bb103a10e2008c4831bbd003635c8dde8017073c03283310016205c8da91e3002208ea005c00b001a05420e1c1c3038a37241a88dd6a4a7494c6ef519ba33601e2a25ccd7287705b46f05401809e373412785a51ba54f7e2428084a7bb121431a92c908994f1e00c809901aa00846ee8de5010212346ef848502e6376a9e2c06b021e03c29a1c4611bc14b466e5836f0321493604782cf102d482e16382cd1ba649346e8482587f64b423e0c6b91bc905ce905810507ea01a427180912686374c99d8173104a205c0df81c5038e070c0e08dd71bc637246e584e30d66379c251859528c206649fd83970f814d0e20192f1020a138c6f08f4702e620ca99dc2c3058a0b1c1658dd11b9e5abc6f3520b88a23764028844f2309082610381ff056e377c2728069050604149058399057e1ce40de82091a570f646ea4209840e3744047820903ea00bc6eb8389038a0b3c0c892251a56372a905c20703fe482c15b532f9ba237346e982b7050a097452c52ef891a0212970c06b248a49246e787d71f1e3742929c6b91ba5492e0808078a3430d146ea519789e610ea89bc33f1ba9)) (q (ReplayFast.packedGroup 6 0xc1c141938484d309a427c8ddf039705cc0e5426982e6379413483531ba6095c12e8dcf1b9a100e0ff968a86a709a40b98de500423e5403584bd021e49249e292451ba20b746e7808f03f63e3c6eb80671a3a37240e284830662377c11d810523c64742134c1731bca008425e82691b9e0d4c6e9810f24890d4e0b990ec84d309a46f1965302e6379401084bd0d62374c16e93c484d305cc6f284bd04d207147c48dd684d305cc6f294d302e637940108f9500d612f40879249278a374416e8dd704d20cc431f8dc884d31ee43db87ff0f66208c087826907a21ee43d991b703f60e9490c8283060909a600784bd24f20ed46e5836f22f616542d88ddd09de44c42514173ab8a05cc6ef8229891a43da0b9c00f097a305411481c7038a07046f18dd71b9615bc2b88ddb02e637742808fa90b6212cc8bd8383080d08a625e82291ba6100c08793c706a60fcc1348de71bc614042b78de11aee4b841f58dcc86a737740b983531bb509a62e982291ba6100c6ec93c704d2142c25e83f31bce10cc242888d07fe378421893dd08ca2a1ca008dce886708a46e984031bb2043c428808487e7140c16f93c486a708a46e9810f27bd08a600784bd182a08a46ed8dd5090a02140ac918501ba15b419e801f223908a61148dd904e3014493e42698bea3782114c3f108a2139499d81051bc217d46ea8069001e12f40ac9191065e375c21a83d31032471c3d387ff102e07cc3f6808d03364b420e6c4e508a2467a0e5c6af1bc905fe1fb8f38825f044c9458e170d2a0c1a068c6930581033e08991ec802704ac09683c4801f57140678117182a049409381291b960234007801301a2379c16f82eb05ca0ba46e98dd71ba2373c081837100ce04bc6ed856f1bc6190c6ee936309da4692097c00f01a2379c1748dcf05ca37440fd801b01b60b7c6e981cb024a372c1758dd706e2049c1c88013022e00bc527812f02fe1e6491781cc825f006c00780db01a2379c1748dcf05be374c0e582e51ba204bc0fd80cf046a444c66b80670206004c0928dcb011a1654114876b244a13ac27284331bba377c8e590f52c9908a600780d11bce0b7c1758127024a0b941c88dcb1bae37441b8801b01b6374c1748dcf0396293c0fd802f236e07368ce8268839709548898cd6825f003c0688de705d2373c0928dcb05d6375c1728dd106e207ec0678f5081a304bc3d9800f01a2374c16d8dcf00ce04946e582d91ba207ec009808d019e18e491281cb1bb640bc7c7807519ad072e00780d11ba6049416e8dd7024e450431d412f824a372c00780d11ba60b746eb82d91ba20dc416d8dcf03f6033c13840d18252049c0178c15025e373c0688ddb078a055412440d1825e373c08181cb19ae00bc0938129039a37540928dcb024e04a4067802f068a034412441cd982a09846f28dd5068a092431996aa8397003c06d9250825f41f40818013001e03bc0928dcb011a00c40978de309ea072c66b81cd1bb608a430a86192aca1132114c1cd1bb6040c06d88a51b9a1ac4ab2926a839b040c30e88a51b9a1acc0698dde8397004c03381251b9602340678817238e1e248ca81cb1bb618749c5902e8397004c0928dcb011a033c00780ef0252049c0188c150396113c88e8de508ee37820e5c7810f0a24c430a803f1bca4a246ec412f8c72040c00d812f19ae1ac43598de5221a377a097c01300ce04946e5808d019e205c2b78ddb268640aa009c1250382372a007c2291bce18e40928dcb038208a46f38699025e373c0678029004612f400980f101e6072c6ed800f1bba0d4c0948127182a35fc6e8867d1aa9072e1148de706a600a401184bd002603c4079812f1b9e04946e5808d019e187427981c11b724e32007c2291bce13bc0148023097a004c07880f30396375c0978dcf00ce04946e5808d024e033c08b800f1bb605548a083cf1bc60dbc0e691a526c5003e1148de7025e373c30e800e8453004c3538c15097a049409381290396375c1148ddd0c2a18dc0078dda845319dc33d82290dd1003e1a98029004612f400980f101e6072c6eb812f1b9e04946e580cf09d607040469129001e0cbc22f43538052008c25e801301e2072c6eb812f1b9e0d4c6f3907d1ba637541a083d92b110d4e014812f1b9e004c4018de50252049c60a86250d4d08a61a993e48027004c0e58dd7025e373c0928129020a10f46ef8de709f613dc2de822907e603f466b43f39b9604146ef84f71bba13ec6f1859709f2379c0818dd307e650ec32443f39b9e04146ef84f91bb618745504229a0fa374c94d8dd48027072c6eb80131baa0d047d1401389c203740e58dd7025e373c03381251b960234067801b0f12205c3c59195238e209c1148de707e613fc27b8ddb1bbe18742508013205e41f46e98d2b0615128627080dd086e221425043f3824a372c04680cf09c204bc6e780670f16209c11483f28943335c227808087e737746f384e1011a033c033878b104e205c8e383f30b2e378c28284fb1bb6377c30e83f5086e144424f43f389c200c400d84a309420fd41f984b51bb63764213847f289508a627085070a12140c6ed8de30f3637720e5c12f1b9e019c0928dcb011a033c0e58229087a1d6427085070a12140c3c58ddb1bc63774413879b8b2e22623acc229024a372c0978dcf0252049c0148c150eb2) (q (ReplayFast.packedGroup 6 0x1bc439989c51ea23dc411b839b037a0bac0ef8f89012a14242eb88f123d614a47ce818b1c821aec08ad33d02291aee0ef83d92c7619b43e193f72c2d175e3798733023e077c17585090bba45ec1c28f8f1f390d2e4e28f5105d6077c7b88f89046e0e8434b85d306960f3c0c593fb0e9e376c34486070a16149c3a4889f0ec21aec328886527e90d2e17581df1ee23e2411b839b037a047c1db8fc9138a3d4404a870d1a323ca42eb934b069a0d2c19c966d2bfe01341114d198e1a0bac0ef8f711f1208dc1db85af1e5218b4312834d0af5271611b8d191a3619441d086971389346e06b839b1ee2142495c93b30e963ca43b186910a5a181a68ccf2905d61424038806f0e12347a11bc2eb03be3dc47c4941b07960e5c0c381bd0e1a08dc00b806d00e24edc0a449c58792271211bc2371e5109be6a484b2846f3d44a0d81df05d60f2c386831b1f2a1ccc2eb86e91ee20bac0ef8f89012a506c1e5818b030e0e141cb81bd27f63d447ca831b0e664b3439680f306de066c2b5853d0c0e49640898f9b006a00dc02c8237067e088a11bc615065e346c11b826f02c2058c6b9426f84de34640da828707ad34660b08d4084df0a240fc80a1241a09ba11bcd5f01421de43ba91e323ca08dc0da8f0904dd08de7858d19046e3c5a68dcf9f1bd637a46f78d1b1bd93e7e0b0816319e13e6e12092e326fd3e5617581df1ee23e241e5818b27f6506c2848397037a0e140c3831b012a182c9a686851f1e1474adf84de9f1f51ec2594f8983725adc9e94f718b8a172c9fd4f5183be0bac2848edf25ba025482e96b7128e17148f54f39826e04ec50f4f21a1c20cb470ec1370276284a6f3c62f2ced37968b7837591361fc4423956906e9065e0c8819703b216d26f1cda10976367a6eecddd1525378602d947b0851357e04d8d5f1e160a3c7904ddf81360a1c4594ddd9532104454449a5934a04e409b8b229bb71d3c9a84dd9a20237542484dd78e7a1cc4300440d82060f4c1b8840c9bab13dc2594dd38372014c0db48d5812223526e8c5e3086213e42be4dcf8d2652226e6d65f2421372e08f81929b93014ca554db980a602fa6bfc0ef05be0b649754d778d0a0afc28193689127195444945e18bc2351a6aac69127b134c6019828105ca4e72695c04f23093476349827b072a0afa66bc68b2859305637790f2824b52d496283b7024a4c241b04b1f884242aa550c60b003e007432782452d0a03bc9754a878e5e137a52dc39d036d293e03b8d8c946704dc89049fd9c3a0e224fdc031003e050a498c139027627f244cc899146604dc58f4899827204ec4fd488d813201bc17494b6910b221414382891f4a13047d54885910a0a3c80184c1200d22167cd84c11f3d2146290911090371a2c5e7481983b245ea401c31b2c211ffe86a86808faf1d3c1cd83e68f832eec2348dac8f6f0e6c1c981908f5f1a54296479b822644223ccc31122e11e2e20d8f3e8f031f7ca7c47598d2609ec3424753a53a1064324c0350c2609fc321c4ad24bd02f608680bc8c7f173c05b842109b918ee37692f48c731a54a114633923657aa30dc1472755185e08f96568867040c219460d83463dc22dec39b07d113b63978ffe897b075c0d944a3820a4a1a250c05716e9117e35385030d0910f6049839708791156085829d25ed030e26480c2887b02dcaa243f3894e0d4e34887c48663036c12242d1807e11a492542698b4e064a10ec1ff25a50826b429187057d0036006944a82e709440fb803d249608743d7877081a708dc008c03d2335003e8ba8246801b004430a80d3001a09a46e9400d81a6004430a800d1bb6003c6f381731bca008403584bd0412377c27e917d01e2376417482e508aa0fc46e78dd104ae47843dc420982e61f02008c1731bca00440068ddb02e637941048dcf0c36003c6f3802100d612f41348dd30d72095c6ef84fd22fa03c46ec82e508aa37440a887b884d300346ed800f1bce05cc6f2802100d612f406782df07e6377c0788ddd020a139422d850907ea378c21b85f3238e20cc28c92f1047301448894209801a376c0078de702e63794010806b097a0ba486a80d301e213f46ef82090d7259ca069c1731bca0046087811124a500360b98de5001e379cade8dd3002204440064011801e379cade8dd30a0e05cc6f2802100d612f407882c305d20b941758dcf1ba2375c12b81fb01a6185411a91e30faa1d4c6e686b9002249aa069c00f1bce56f46e981731bca034c006400f82e6379400786150c2e376c0699504839702049648d3081a70444a91400f82e6379413481cb1bbe45f46f0800f1b9e034c6e682530fad034e0e58ddf04d2376c27981731bca45f46ec845507e210dc40d9195001e373c16a82390222034c6e981c31ba21ee47c78dd51b920cc46eb82dd245108e608881731bca08e45e3825704a637446e98dcd03870b64b1c400f801e27041348ddb09e605cc6f281cb1bbe45f46ec845507e210dc40e806926123744168843d03861e2c0818dd3260e0d4a21ed3091ba205cc6f294092806374c15b8dcd04ba0a1452d400f84d205cc6f28697004201ac0078649087a013c0ff80350c1a4dda21ec69702e609a4324960306a510ce165881686a705cc6f281cb1bbe45f46e682691bb613cc6ec845507e210dc40a91b70222374499781f905b6) (ReplayFast.packedGroup 6 0x10061ce839508021c142a293ad0bba4b42200c395073a1004009839913ee287457c89f103da2bfa50ec399072a0e74009840113ee1cc439e8a1d145a28d41ce83950e621cf450e839916ce07b45bf4afb8d3244c251ac9f706962e2a516ca170696284a4fbc7310e7a4bdc4fb8a1d8e0a15148c991b110ca431c94d8dcd0abe13fc223928893ef0c4c4fb88fd143927de38b89f688031c1439884010e41287698e813713ef287c0f88a348e2f0c4ca9c4401872a0e7420044a9a082405c3599046880310049ad873d09521c142a287370e2e17a4b3c863d12a6494a38bc545250d123e37686ef14c910069ad87050e62433c200886480270e741ca83990e621a2c966870d25ea179c009848f219e21942008b9d03d228ba247d2f50bba174c1ca839d25921a2c1cc8a1d091e2bec5cf89f70e2e2e640f68a2c93ef2e6c92c8b7a8e2f194438b94b313ed2bee5cf8a118b162f22247ca1d00264bd42f385dd259a1c34964868b0a8a0e741ca873d0e6e123c2979301021a0444508863d0ade48440a38495096210ac02e82b70cfa4e0c9a59139067a3b540b38d8c94230e74386857b088e44e40a392f102da3442247c39d2592004c50e92f5259a1c342a283950e7a123c2bd84471421123e31e856f2422528c24784b108552846966870d0a8a15ec50e8013073a4b241cc8a1109323e0469292ae9423004c2208071143a1a2c1ce92cd0e1a4b242a2873d2c520e6439b8afb2b9a284257dc04d25e20db46da4a1d8e6e0e641ca839d259a4bd42f48b070a8a59e43868a1c88031514b3c84ad0c7a10042bd4a31874a4e7a50ec63d12a628461b6835a88031cf439d928909021362009d2f50bd24b343868545073a0e541cc87370e62284431e8953032215ec9a584012bce004c313835d0e420db2508c5452cf24aea4fbca11143a27dc518831315f52c1e2a2860b2cf2254c9a54afb8dee49649a48b79027a284238bcb0715f62c741d287168fe71fccb0652f5a59a0e741ca873d25e94bde59589ff03da2c3297ac5451f6a18f44f452f1a6a62f645e5945f16354bb670e945ea50f4a1c2da52eb8ba6053c8a652cda5921a2c1ce839507321cf439892cca5a318f42bc52cda59a28bc5ce81ed25322f4a966d2cd095a15142da85bb03c2174c0b792d114164b860f68b5ca5a3507444d87dd0fe247c45808b8127522862966c545174628945b58b49161a04f4b3c816f228e47c2964d2bb27ce1cf41ca839d257615142568dcca5771cf439892990d160e645ce81f117a54abe1b693aaa54319f4374529b8e0a3f142bd4b9f94622e7c0f68bd4859f0b4c1678fcaa50f15147da863d0aed49f6370857aa2b345649ea5279842650aa92cc3a528792c2e57f93d51615494e88e857aa4a31cf41ce924f9d020d520cbc1970b7525a61d6915c824b0c7c092445b88b625a248cc6f3123112a6254961e9e270e54789524d811e493a925c39b287d47462e591d0a48f13ac9e8522f896e55b2844c475211141ee3a7907a9e77139479d52298b9a55aa90cc093248d39de01c8e76a41b13dc95751b7805a46da905c08b2d253e0e29e8f82833307540cc4d87821a361a885c4512215481e2809608a3db0e5caa251eb8a8a56ca8f4c68d2a8147961ff9452a3c31bb43ef51d18e624a628e2c5cf2921323e07f8c8ea36f0064a9045998b9216628d2c31d29e502b60569432a05b088411282012059458e37586ef1651422e02c916286ab050c0a3805b25610936018803306aa0564075844b04990d561a783550801133e02b83f9099e109a844c03d04be492a82ac1d725b909a60ec811f035609a25ddc6df27f91eb63d68bbb08c211642298da08f5b1eb482a846d08ca36aa82ad08908e636723d6c7ad21152e165c29054a343050409f93eaa33f0b9c125519d8dd61d526a1c50b0936350a8cdc55f218d461e3f58332a2e31a649964f938e023e4a8a0c695070e526ca8942998f9a0a6289bc5ff0af544c6345951aa2531d3c2e5839b25761f5a886d2ed0e2543b609892a0a1571c242239472a14b1a641e4507d8d1a50b283dc5cb0c01417635683d4a05f1a547a247c18d1a1d523d6c7c12149086e102920e826b13f42984009849e07dc033828f0086022c3d980090eee1eb400a92771e3e086c18b868b026a4482815c7090af540560ed83512319401ead984af01e2351e2f48d46a0071bb45dc4fff8de21c148aa86e89f53049c1924fa38d0a3e6e33f8f9585ca1a9a7c7c08f23d13e262bd811d2b19084613f821086b70d6c1ae82e7001d3dc678d81611ab13d46173824c9e2f174c9f84f0b85f24082784c71f0e7d39e609b95309bdf1bb483d455f8a7a46c42af805b084e00c41fe83f70aea15ec0ee815926f64d326f5c6fb1bd31bac9034d5f8b0a2b4a6a4c5452209148e436885f0a4535068ea85f12989347e32186e32cf1346e189873d2ae534662c89078938b1644a62483d8dfe0c44377885d22421fa40ad91c48d771bbcaac45d79cf241e21a5c6ef107908de1a586f30e66271417581df1ee23e2411b839b037a047c04a85d70d7623c4adf84dc8d771cac37987330a3a16646f084de8baf1aec794834b0daa1cac37987330db2271417581df1ee23e2411b839b037a047c04a85090bae111c4788f9d1a3258ecac092c69a330fb4915857a8d773ca41a586d70db6)))) (q (q (ReplayFast.packedGroup 6 0x2eea099cae5140a04f459c4005873a1cf439881331f0646f43e88143023a047c0028f070c0e45f40b08d3c800b04cc1ce8005237a3e0c0a1811d0fa21cf4398860722fa361c0cf81719f3e37ca099c00500260e741ca873d0e620a0c0a38dd70bca178c0ca840d00da15bc0998e871dce023403486071196592c15382b3055e361c0e08eeb1d7a3a6c7638ee309d60fd416281f90092040c0b8903882670e541ce8195062a22640ba8f7b00d20e541ce8315113205d44908195028e1cf439886071196592c15382b3055e043407882c31efe3da47b08f550206011c0fc81e302662352206c39500260e746eb85e5032a051c00283990e7a1cc420683c707960b7419782c305d6181c465964b09c60c5431581751131138e7438e711d8e3bfc775808d0382046c08184ef236910366eb85e50bc6001439e8731081a181a0bbc4bb02ed10361ca8013073a06540a3873b1196024cb2582a705660abc08684e301e210341748682881b10340ce862b82b63c1a206ce871db23a6c75e8ec71d62093c20644e3828e01ac49395f2862b04dc09c8afc82ef138c3d84005873a0e541cc80050e6227c44f9873d0e6e0c5450187052ce205dc0a3853d256e3e0c0f2d29b1f8a230a0bbc60703ca05da18ac73d0e621fca0f2c9f113e60e94b38941906ca0d0476c8167144105de4f889f30c0257d42e9811124b2280c9779670800b0e741ca83990e7a1cc46eb85d3000a0e841e395d90c0e05dca1e8a1b03ca0c520bbc73d0e62375c1ce8399072a004c00295d90c0e0f1c2e9817724b207948de8767062b59c4a0c834125de57d20f2c73d0e62375c2f2839d07320e54002860707960b7483a81470a7a4adc6c38891056d05de39e87311bae17941ce8399072a004c002860707960bac83a873b142e14f495b90f50d0500161ca8013073a375c2f285e30e621cdc39e83990506181c002853d256e3e0c8de917d02623cf40a18029023a04840bb91f70fca220c83c81e5144e1c14b38929b13ba56da0f2c3a503c905de507817703cb36640b08f3682ef0f4c1d383d7140a496c38682db06c100162f281950ba6051c0bb8a15141e22d45098e1d0c5607940f785370aaa3b64743859b0ade210c1d48ee70fca13ac1948315000a0c5c46a4177828e285c1d281771db21d9c0b39671144308a46cc4a179442287c79c863c8c57283c70e8e711db23a1c1d3862a93bb189c94449c58a7a43f495b48c38af227ec23e81430a0a048488e47f3ac3649623b3ca3f080228ec31e8a1a82ef1bdc8a988790fba3c840bb92ed142505de37b91531106203443c87f10fba0c4c1d291f70fe6496490a8373213a04ec44c817703de176416581f911863e3a37ac65b240918f69c8891e88035b1409c81371649004e398873d25320e541ce80130a8a1cf431e870d0ece271420086f503da346cabb8a048deb07b44ff440185060e641ca839d0026100431e870d0ece277437586f5142e2be457383ad23ae4a542e99250942f151439e8a232aee2cd24e2c395002618f43868767142e0a0c1cc8395073a004c200863d0e1a277438489c4942f1cf42a28a232aee2cea4eec9dd148a28260f48bac93bb27745048a27221e0c4c5194a0983da28b24eeca0303da2c423b3c63d0e1a1bd42008399072a0e7400982830ece50c44ee8a091486285c6a04a43944e28b641e8a0c943b160c9ab4a098e7a22248ed81ed142e475c2e98fb502de28b497293570b062d9a4eec9dd03da282250bcb4d1b2a4d5a504ca03160e160c4fc49dd96224d5c2c18b088ecf0e54200863d0e121c343b38b2f138b2cb457f933915e11d9e31e870d072a0e7400995af0ece285c47e8b7e8ecf18f438683952b5e10041ce80130e121d9c47e8a451486282499089dc8ecf18f438684010e122f845ef8b5326422a5a31ec63d08020e6400982830ece271453d873d0a8a16dc2e9840107320e541ce8013050628741d28b0b0dde2cbc0f68a029617475c36581f1165e28cc5224a7ba21e2c44511c6ef0eaa452ca3f9294938b10041cc839d00260a0ca188755229627145bc910e938b0e541ce8013080207c4a18875522962f845978b8f2c6a29123b3c7670b221d9c37b86eb0e7a151431e85b70ba6004c42e90b724091d9e1cc8bab0dd61cf42a2863d0b6e174c1cc83950026271451187671615288e4e2873d0a8a18f42db85d3072a0e740098b69074a47524e2c73d0a8a18f42db85d3072a004c8ea942d074a271432e8a7a938b004c4e2463d87320e541ce80130a8a05bc31e8b1d0ba64fb45bd86eb10ba226c5118b9b17425314a16857b252a2dcc2238b830b06194c5c64b838ca62e0a5d0cb0b16d307b44f84a2380262dec3758399072a0e7458e85d327da217444d8a2316d22c2c9ab8583252a2c22511ca2326ae160c94a8a1e96d30e641ca8013073a2c749f68b7b02de174c2d88b690dd6217444d93db0dee1cec94a8ead0d2e160c5b3966b1dd92da65b4831311fa4a545d04b9fa7aa484cb064b7b872a0e7458e93ed0ba605bc200839900260a0c5bd4b9b874a22248eb91db0d9658125bdd295286221743aa88891136452c8ed8b7b143b28745c74b7b96f20e94b05960496f3356c8fb8b10963b15141ce839525a12c1e9ab8a02946b48d48f84a2d945a2d045a692e4945b47c450ed10f03da286a4fbc3a32d2d) (q (ReplayFast.packedGroup 6 0x4a425bdd389173223a40358b8f1aa22dec9cb8d7c971f2e7c4748255272e2e3a5cfd3bb173301b403580251732483c3a44b99a72e23a4037806d00d62e561eb816d02c634541278d16971f23a40378b8f02ca3eb41288fd4971f01bc0368f0d04a23c625c6c3971cd92e0e8d3876923952dfe2ca84b296f701bc035825b049e358a46ac31111a92de61ce80bb0d2a0b025b9c25b1ac52dc63738ad116d309fc1c74b6780b654f24c9c27b225a0e34372831b03be0d2478e445b88b636fc4c990a896971b9437086e70c965534ab04a8b8cfe1a1417296b488b72a2c22d8dae967714542898b708aaf478419486d10aad2cd637995b70ab6422a43ec4bb10f92cb685d85d10e76137a58bd4df165514ae58b852a9647067c0ce800c963b2c54590841116352c5e0d1819d1be917f639587350bf92c469fa8ca2961f2fb42ea8bf0961713fc8aa4b09850a384a583c47f2c592c1600282c09007022c0488e028b5b16b428095ee8723200c1c8917a95ff19747854afd872a0e2257cc70d0af6272c3738af095df0fc45774af1aa7e5302577c06909e64722573c6e915a315345684ae58b96296a568c54b00692a1683486b3203d214634a885094bb297417b8a84955b4a2c07789f8952f16fc94f4a95862a3e8a53dc7590a063c72166c055044909ae0fd82cd04d5298e349861304f21a021edc3db2bb1290e03c8e770076003251dc39504f63de24fec6ef027a37021c8c9fd0721072e24293dd0c6a00cc0e580db048d28e688b958e9467025ca07495383ae0e0c4a94a2d88ba4ffa511c0d901da14c2510c8692a66441250fc6f320dd286e1c98388942f4334869946e897f12fc88b4a1580d60134b464a138a8a15e2507c8930cca419a47cc8f9001928361e395132565038e07184af0b7216ec76f86e30d0d281650281b2940f06cc0de85c51f9128169be819893f3044c29849f59abe2b421a1c74f07da0d0c2de49f397b21a3c57145438a86050a4f8d333123d27be8a790b293bb1a5cb52497b861e255e305891892430e94b1b48d58df6236a002c00503e200141cc839d29191b0e28986c2800b00141ce8399175607a452048c38dd6341245ac3f72bcd228636593989087160c48f44efa2fa5a1a161d5cd006a184c9a641e58df2196438941779f6e407c1278fe281f703ec0bb40138a0612ca002c01303ca13bc398873d000a0e8c18c86010ba6058c8a642a7878e0d9c76440138e621cf430081e505860e541ce8013000a22841538b410ba6210c1ca8b4a908747549d2916f1146203435b83d4854f0e946eb85d3054e22d48ac8a0d16b605d4421960c916b0e941538131237a22d2153caef13de0a9c57b48b5916a04f45ab819d173d22d6506858b140d2286161839925d1210e3fb87f91096228c8b2859c8fe70be490a47df8bca2ab23a4c16d02d2058c67a4747848e4c2416d82b68c571ac490a42c3873a00140f284ef058618ac3a384011bae174c1d2916f1146203490a93a50d6e47523a3c4ef03ca0e7400282c30c561cf4398961b0e8e1d242c581e913f11d260f48a028e8f0e948fb87db0fba43444038749242a1ab4aab462b8e1a1cf439b87310a7a3e0c8de87d10262050c08e95cb276e15e42e985e313ba0e9431591f70fb61f740b6816321a2201c3038749242a45f43588d2c8c570e940f48a030b264e944fa8653088e2cc22cfc68b0fbd0b0e1ce873d0e6e0b0c7c191bd0b3e00a40a142c3873a051c1ca80130e621cf400286010bca0654a0c967109de07941d287f30e8e210c31582c29087210c2c48a63273e2c5a3a3d67103ca0e740a387310e7a001430085d3283213bc3a3862b03d228da3a3c3a5073a1d1c90a81e905f227423a3c807100a1fc486887490e8e1a5c365837304ce5a9244cd325100d1fce39890cf074a051c39e86010bca0654a0c96710fe6210c161c899152a276c0ba82c291330e949cf81e91471210e532939f16451fce31581e913fd18ae1d2873d0e6204ec0b681630c0e08a4681834119e913be1ce839509de28622cfd6710e1a14f47c191bd0fa24ee47e28579253627ec23e85e32b9a4472277c1e903c910363458b7c8567199c47741e38e1a078a0f2c399072a0acc20684ef0c561cdc39e839d002607948de81311f060a0c2cf83290fb61f948ed88831086138c3f98a26908747fc887462b861e0c44189934d1669167e1cc839516d60e641ca839d00260acc8de81310e6e1cf40f2840d09de3e0c8fb87db23b6167c31587f3975205d49728b4d2b96050a315c2b3237a04c41cc840d062644843158f5d0ecf1a2c5ce462b950619845cb459f873a0e6451244ef881a1cdc39e8399072a0e7415981e5237a13bc098802112ae45b44bd44ef8c26182c15986dd27721f441fe87310e7a46f47c18035023a272c87d860689c71bdc46d44bfabce272a206c399161907963e891bd1f0614f438281e52ce10ace1598dd6862b1a943e242b3800a004c1ce83950732174c2f28195174e051c39882b316ce2c2450f8175062604dc1618ba50b260ca48908b950fb61f8c2cc88450f3e2e642cf84bf03490b0e09b873d0e6259c40b68607045233da159ca250e622dac29b81750b3a2124425914b11420acc2c58b78856758d42c48b05219e4e8c58742af8d1623f2153c1751bc907e688095ef0af5078e2bd962305ce) (ReplayFast.packedGroup 6 0x19744ef865d0e1e4afc53e83131db31bdc8c04ec98cba2a9275ec65d13bd3ab618988fd13bd3a8e1ca963e9a0f151c6834e73950a41823f4c36920cd180e9fa8b4f0ebe1fa48ff88790fba2c543019555158d180e58a91ff10f21f745a78311064e084c3018e71a68228a2301c27b0c0623446d7460393121a4c13d95910c062f0c9d386a30d4a2ea407881831ad1180e43b90d110fe1d849d194ff0ba6142ca0a86031c07380c5de47e98ebe2d3c73888931ce22e5c58a83a70d520c4432886eb0fd11aa635b86a929f939c65cb83a723fe0f2444186970d3220345e19585274e0bdc5634e6d8fce54921bac3ad2c6217540ba8374829b46f43e88131029939a62e392989ccb171c300414d829a0692731c5c90c0d15de2be857708964ab270ec39d1be702ec2e881b880df162c037475f8ebe2f126f2c3ad21a2476c8ae85d32d2e05bc9f8475fa7ea1d7c6f28b77169e2c541d69125274a05bc78b8df28ebf4fd46f2875f16ee0e6c2e78b4f162a0eb489290ed22d91d7e6f285cf0ebd380e2ea8bbe946b05d451a4df58e9e16f26f2cbc517722ddc5a78b15075a380c6f28df49c072c5409d916c9beb53dc354909c9a2f251c68b907a922717444894df3a9262ef26f2c58b17711fa637f885d23ae1fa444d85d306660cd43a2822b029e1a5c51c4b6585ee56125a1c6a30d4a03c24ccc999168626641d68b6489ff1a8c9b584ff0f89378e15e911f059924e637989389baf14f46834dcd926615826dacbc50b222efa6d7c68b176536560c18bde99df085458a4023804633bc25b84c119d906d6724803901ea06d2468c39d11a11d7e5bb8bc5172e2d3c3af8b149b0f076c2bf4d63a4ea0ae26afc1d7036d2dc646283d4802f005c5b84b35802e2cd2519c01714652be600b8af895cf005c5734ad1802e2b42578c01715e10b0e00b82c29ab7005c84540e3802e038a506c0171419350600b91a09a7b005c8034d1b802e415268bc0172251345600b91409a23005c9f54d07802e55ba21ec0170879128600b84a0904b005c4124d05802e5962067c017019d33fe00b96f2894b005c2524cf5802e5b62674c01726dd311600b944c97f3005c7e64be1802e547a5efc0172c752f2600b96749777005c8f64bad802e47aa5bac01716e92ea600b904a974b005cae4451d802e14725d0c0172b992e6600b932a8a37005c28d4b7b802e544a546c0172a2d26fe00b91c4936b005c92449af802e4b724cec01725e5264e00b8ede930b005c937496b802e496a078c01701e1147e00b851e806b005c01a4933802e432a496c1312581249e1ea826705da438a3afc3a30df60c4c46d91250ebe04c40b782f714b62b1a48dc6952911244e1ce80bb0c0a06ec24d94fa91eb182cb1548e987361744b3148d18d2a02ec15f48c585f22a2245bd0a1212a165c7bb48ad872a264a454c41908420d8a408c27b29d21d623b6c017072e062c99884b12a2d1d4e00b875308424a72319c633070a59e2324c50924fd18ce34884ad0c861a0c3058f2882334414a0b86e30b8612b432181190b710f5e00b8ad12cba00d21b1c017084e59e40c786488687087c37442b38646050a10fc0170ed903a6546886a80db170c89a406b88322532013c0170d2628ec13d87590d061b944d680ce804b044c92240239bc633a200bc8e9004e261400b80250c661d8c4df4017802e00943198b7b28320d8c30a93c0802f005c0128023277a0524036806b17323994af84025804a23a2072c6e724f901c63a7839b07d901be09d8d06804b087c012891b0046005c1b493b9029201c4037892d136a03a4072834280df009448d821f06d201c4037801700464ee40a489b501d20394159899d068717ac2ea8e728567161409d94af12d618f44d74071804a4ed4038406f96f601bc036831b076e0d8210fc0251236008c00b93b9275d039e1278bfc80e301c403694ac81af08c432b8810817f1a4c3404025856602fc45b8913068604c40128017043e039c06b830707ad0d0e0128017043e039c06b830716f6008c454839b06864ee40a488f5272a2e82454c025002e087c01188a9028622b410a8ba0916f2dec07280232066171c2e594b511a222b445b88c5124e19742c5934e92270acc5bd891300de01b4349912b0db61b549a3836107b201bc036806b1cd224cc622825517f124ce0b0815b17ed0f5e035806d07ae3454afa824f1cc9244e1598b7b0e9e244c5d283992552172c4994ba581ce035c037806b002e0094183821f2181244e037806d0db61b541ae42b380da01ac14fc369044502fe5d2836912262e949c480170046066c0a1806d00d60a7c05f8e6302c233e214fc19b237a249a05fc01716f6008c0cd814301ae01bc0358bad053e02fc34a912b17ee0944615429f802e2dec011819b02862eb4072806f00da01ac5dd8ba903224b1418d83b7053e5af41594ba9802e008c0cd8143001a01bc0358ba897772dec1cc806f00da44ac16086db0daa487a5d6c19b01ca035c037806b0046005c81985c9017e00345d4c8ab04a24f325d2c19b126701ac0368023002e050c9d549139fa2066c07380d7060e244c499806d00d6008c00b82f51e1a35140a1815d174301bc0358e8919f2095474648f581ce035c183806d00d623d47344b9f9d4633fc1288e8c91eb0bd447a4b9980de39947584b8f8b82))) (q (ReplayFast.packedGroup 6 0x27dc51390c89a3f1a3455d4b478d1a2b724c5c98b168d2916305952c944f099c0b78d1e9413282451381f1148936d62c98db4a5e3087c7b44a279412289a2f0c5e101e10f361c483cd25df0e240eb838ea55b4ab48df867ea5db1a3457145278a4e181a337c6130cdd2436a4b84dc8cdf087c3378097213d16de4868ad10b6d4ba62ee83d6a5bb062c2e2854b096216ea829c0ef20a537ae6f58b52a5a31844698cd312591461e06d80dd0d4d19be10f86790cde038489150c58dfe1d148c3889c887f0ffc21f8fa2968b43145f24b39968a0e941d38b38a5131a4492f92890cfd43162088bd8915743144554a0983d62822967c68b17b14b3615882bb0715421684284909b0f1b8437381df1b0d448e308909f22461a9a964c4ab24bd4aee06081b88d4312bc35052b78d1a1a2c5664f178fa20fdc78b459b8baa166a89dcf6f1dc942f6348931f043d36de85e85789b4f181c300811309f614b26d0c1d90af919363268cda9a471c2489d8f88976b139c3c348d38b2e36da235cda7176a11dc23584711b411346ae884d111a6348a772c60b1a0f219c68380349dc34d9c7d14edd9dba3b8422b8ee4a55f4f2c685509b99f2093c67d4da7976a369c23684651b7d369e6d3847321352b16562858915a942f6076918c9f2300c42144a918a2a14445484a0789da281c1f44bb59f222ed423384691b852ed66dd846f217922ae5da8513178119362958251115517ee2fd864ca53f173426e529b8b8e44aa94ccfe302ca3c6a326d0570c9a362a948c45f0d014a261728280a50f427c881845f0c22448a84fc6810d06026410f504d846222aa7a7cdc302c23d3a7c8d09f212e11d46d14d8da20e4b641f44b7396e64efc6a882551f592dce7ea8b731f21116e02d8428813b027422d4d2389a2348a5c2d3e11b1911465c28451209a36222fdc5fb1b1211646c245fb88c217ea228d3c908a2360a8ecc0ef23b149feaf4835c8a47148c8984e598b8e59c429e91b10e0a464c23e8f88896f12dc2608e58a4fb58340ce91f6a14f247c489d0a70262244a93ac09701260afa736ce6d10ed49be1d191f8a4b70c4484788daa4b32f2c2898bdca4a74d6499e81bca02f095480b5251a7ae2dd431c524982764d3a922c51517a548d605780f0a4533bf40b38dc2a39347240f4948d175547b61cc95a0800703140014f47889e47b2082c1051e8d475e08291d68ab71d3cabf41238ab6048a408c3951021200e0468802a43f15049145213870a54426bbcd770d01466e2e696f0979358a45e444058062101268ac70523350df61be8d1499ff024c67f4d3d8a8a34f23ccc6fb0f31377e1768dde8007032c00144a3838e128a069c25101a51dbe081876e8ea722ec3a951ed88ea5b528f5c6932ddd001e16a8006a3c31bbca634f4789ca3d1a8ebc1c7259d2f86a8a8be0a39328940f88a40a0b304dc5055051a0a241642289062a38b016c21551b58e12111c29e958ca3431ba41fd855b0849151e018844b0a8d460622387090a7a3e248f351778b96587408f96b6a2df197453949138816244a8b2c72d0e620ae28acc653148d454e09e9530a29f15148a74b538b222d4a734c74f1cd1453e22387092df20ac42bf514da4aa5a8a1a4c1d70691452637d86f916c12db60c68b6d0b721b9c97d4b6d831a16ea5a5c6db169522ae5b688aa96a7162c5a951418062151e2a3958ca2530e6caed83e8a24b35045aa5039a0720ae288bc697224d180e38786029baf222486885f12839287e34a8a1e9b57423c4dd47d786d21f5a6cec5e51cc917e63798dd6813b02742fc8d9d08ce36aa887c6f70e8943f60a3800ca1a71f6c3f39144a1971bec18890caa19b03c40c693aca19704ec2c59348a16f4cfc0ad95e48c8f34443235095a6124252854c05500b206f2825c549209542862e5874f2291048e09195bea12b091c16d82b8a117036c077852ea0df412c0a15055a326170482a85788fff4c243ff505583be424a825c70d2c4d411e0eb9176a07352c415e4ba5882e2e92803c5bf0e7d3f465d7865915053f365588ad329662b727cfd623001d351e2a28d469eff12cc3414f7b8dc616d27bbc39b26f93da6379853f0dd13ce620f8f3909313d8679880349e7b1bcc4998ce89e7301342b14f3785da0b32794c5b50e6a1ba2790d35d09250f0e02982c087830f041e180f09e33001415f42cd85720b3415e45338dee17542994f179f06109c3e84f0d8a3e181a76fc21329d9350638783470e1e4fd476f870d0042194422386f71a82171c8c98f83276e105c0aa80351a223c1a6a0cedf1e2e197454f8d4128862a6257cc15515f1350638783470e1e4fd42238edf0cba00843288ebd0b963c3454c919323623e0c20b8d411e0e2e92786c6f71dbe111c78b865d153e1c3c7864f178bba530a26cc41509b12026870880924293c36a3892be9e17177c25785b49dbf3b7c7644f078482585a76fc65d0e1e3b7c53e92bf0b220c4c32e86f72a1a3c2c0378131153e4a5454c4edf8cba3b7c78383b7171a3c3454f4f0b8dee17547854f0d8dee17542c88f0b96de1abc2994f078cba07c45414eff8d620f5276fcec90cba277c76f870f257e3c1c9628eff0cba1a3413d8a589e0f197438792bf29662a6477f865d0e1e1a24346868b14b22a4c1ca8751143d3bfe2c888be9dd704741ae4edf9d92) (q (ReplayFast.packedGroup 6 0x2dae68e8fb501722dea454c27f17c121a629f88a910d1182634a85c90c1244ac36d86d716d534a634b93a699ff449c6ae90f0823312b43ac88110dc604625b5c27b1d9a29ec9658ba89087210c0ce931a948b14fc6aa91050d2e571a4d6c27b274e1a941e645658aca016480940ab809602ac5ce8a2f135a07b45e949ad81562c6c02580ab173a28bc5228b511a8247fc45f8b7d0636220c40688790fba26b419695531f6a2b32522c9ad2a621aa446a49ad826204f48de8bca92f7197454f42118642084245fc8790fba1fc493e42af914651ba055c2af0d160c6405545df8cba29f2055c0ab03d21bac5208a0b1bae4d5a157c5df01561a2c45f82ae920b17742f048bfa37a04c446191bd0262171c29e9577224225ec51342afa85a350415745df8d1602ac18c942d0ca2177c157916f22a6194c32d8be3177233fc52242af8ca21bac57986fb1c6e196c1578b148bbf19443758a0b0df6456432d8a29055f0e9c6948a448157012c58680ab144a04dc1578bab0b221e6445f8b490d1e350455f934f135a2daa157c04b144a2c3409b80ab0de646f47c18f7b25ee050c3498b6b005e048489d8fd122d902ae157804b144a2e8c586813d12ee517c4828f7b23d6347434993050bbe007c05586e526fe29ecafe90cc9ef7012c55f868f11863504a988b48855f012c51282af16d50e7e002839e855f2c3418982af1745177e68e91eb225a3b3498286ab0036075c0c9903314f6177c2578f7a9f6b3b348b493049d5b182c6744ea7ad0a5a926f5c6931e8933fe34b83a70939289e6a08a2699af517c8924bcf8d162c6a51ac2b11f69084630982108b6f17142db4a2d8062412a388c2550e21150630892c880d715040354a1d8a7a41524b0c68b2a1d0dfe1bf92128c67172c0db43d7a6ba0f5a08cc63302311c462728a2c81c70374071437d812a0df2355c10b19fd17862e0924f25290cd66f5920480e3161c388404b809601c46a086510e1e0d1c9fa83350dee258432e84ff95324cbc50e407180963504099870f0d561a4c3289593249601c436c86d50dae0d1c17f934909fe178434291010966192c01991068d5704cc0258897146a1aac5e7865d265d2f3e32e8a7d1d5a2a62355c133009619443878d1d1d4e1d5c1a3958727e9012e02586ab270647fc43c87dd146a335c5be8997a3ee04c47a046ab82661a4c9b7804b23fe21dc86886f712c2335c4cb8bcb0b0650b48ea8bcf224e1aac2994961954a2f544b05383809604cc9bec693260a34749258093016a36545d48a7b0dca087c0c3912ca6df04cc44b8a35285a3c2e345952f179517864a385cb1e161782025ca3526de012c37b942d17aa1644345840d2c6628ba4d6c27b23d63a9c97b801b003e2e3c9bf86e5135a44b2025d36f0dee37a451a81330e1e4cbc9be93052dae47ac75392f71a3a0da400e801f00962e3c883937f1362182c333537f8eb229ec259537d97aa1a2c51794b317954dbe0998897146a335c5178bcb0b161c4244bc6f3112d365613d88111ad23a8c2818d94a693172c1cc829d037239043eb407186d201c295ec3a10d2e3a8a51ad2bd14694a6e34991d4946b335c58d48978d264a6a18ccd41285904ce0998d41146904ce9b78a3526ee1c3c9fa8651066a04cc37b870f0c164fd432886eb0e12111c95b8a451696192c95f86972d0a225c9ab872907422d4c3f28a1b29f20c6453e41338e1e4fd432892b702662914352907b0bca4d22099c70f0ca24fd40998335888e2d2c4ab41338e1e4afc375888921a21ca43f286f70e1e182c9fa86510e12111c5228b4b0c961a5cb4287450742286c19a949529f2577c09953778cba29629b7c70f068e28d26b6cd6d08694dae2c694eea6d32ad49908abaa6c7319463c825118214d7604a80990b713e361cd939286b705541ad4e919d2242526aec6972c8935367c68d5d1a994d6e1208360a693251c28f855aa68f173c0a081bca687341c01a86e7089615fa837c53d23623cc44fd906e893b1bac24e423d847a4a426d0cda122f547ce386952b23e54cee28a8532a4b70e740d9829d07d147566a3924b0b8a0e743508d3d17be09d415c4711827a4c2ca2e87108d871a2c36151cd821e0b0214cc2990fc12b2e345868d1595401e37d925a9d4f47ac02b8d1c9d234c2411e8d6294731d3c8034a358dee4adc6f443198dd61ca43b293570dee0eb48ea8319112d0cd637587290eca22249ab86f714fa29cc4ef8a35075a5ab454f91d51bca0c662e986970ca20c641998335045618640a78a390b162a6a681cea71a0609447484fd5ac1e3ec26bbc2591fa92b0e13c8d7694bb2b0c52e4a9d954e161454e51158d1a4bb45a3858315a53d6631389ca9af735ec7ac45278a4e4cf26bcd263227e0af2135d115239a09aa6aecf8d1aba093c6bc4ac385f22b0a99cc4a701e126b64d68192a66750242de5331a4864c025eac68b17a52b26346868b15912f365ea858517992b0e17a8ac2a65f1a2c549532b8d1a296278ad2432789354e78a81611aa5149e293911294a71a343458a52a64b1a34aa152458a224912694c697112d2d165a28bc493cf34a44f3800ca60f2f942c28bf09b93372430352ff8d021a0c30884b2a5ef47ac0298d1c89331264222852ea5eb23e47454d31843e34c401a52f191764bc2979c5091f45289e3298b6093ef) (ReplayFast.packedGroup 6 0x24643469353155e52bc567418f8c162464200818f0b5616a42d0418fa8622cbc56f8aa7042a1a340c745ab83d628fa2d4c849229607ac50189ed297a278a28ed4b50636182c96283032dae02b433d9167030619249a682670442012c137c9f328622aac3c98ae3031f0bd414a40ada58a19ec33a818d0c161c2c24b827d06360c0cb6b94b5076e0e4c8b380d901ba063c395874f0dd2101c47895ef0f0621a405690eb176e19b49fa9086831f037406c92c50cf60c6c18194b5076e0e4c39f86d90de6088413794610326063c01885eb096649b428e8f9107d21154888426f81ba03641c981870b7a11549e28113037a51ec0a495bf04dd063e06c8dcb0de64d4c618418d8c161c2c962831b2dae52d41db91672db63da40c7818d095a19eca0f85b30dd208840558401028e30c20c6c545296a0634385831b0c163da4b6d8497258a09f418196d7076e0e4c8b385b50dd21ccc3958221028e0fa422a896b09b602ac20085a78f2630a224bd4b50636125c2d385a90b5621bc385860b1e5121be39a96d7092e5b6c2e083930e5e01b48b38667068e08840a380ab08021e4c74f44978e5e0edc1c993e107d24b1413e96d7060e043c39c87352142490c874930105da24e48b394310636088495b804b168a48a4385860b0dd257bc3e28697092e19444374497a7c6190424b53e3888e585a914d4b503561cbc1db839307d2043c8b383470cce4c1c91453e187260edca5a96d70e5e4f7c39a831b0606064c3c1801b00623ab43868124a7bf48dc1f4479395561e4c57153dd8d1a551a6fac729299e37a26d3cda71be94f6e2e78d1486671bfc19995bb22b94f66109804aa407195c17a8231240653e27c9c3ad1f254f561d09212a7a7412c9bf430d83920c3414a4e059c0a4f4a9adc6ef16291b7e37386df26b54f4e54182f5157d4f463f287f924f92d5e37086e708a20cf42bf4b5396a62d5c2c28b5e9f53080c7d44d058dd2447c0958d04a79b0b1c1278232a7971c34acf53c98ef2471c0e686150ccd2a1e3968a86a78f2efc0f88b96a7831944b3853bf83ee002412796cea77b29ccaa58a9ea7134e240de53bb95062c3410a8abea25f15ec2be8545225d4ee63a685bca76b4e1c0f58b16a7671cc43968305237226d415f529795a6532459051198de6395c75644d188d64a5c26847d78fae43b25b6d12d0dca1d62404c2f910111f5e1cb85c50d2212b43eb941716da1b6437190ff223137063778dc093f300144fc82c0964b2cbc2c28b24a75f39ac3bec5dd0b7e1df29d5d23125a54e9614d82208fff21e443b884721a233fa11ed309047a1ffa1c1c38325a91d263a495f4972b2e545b9539984ea0afa91fc0ef247d4e5e11490f8a72b5a14a0482b69f23006c7c85391880e12ca9c6d263239a02129c5d6950109158e4998562a71356a4b3f4eeb93f6050c5d08eeaa61f13f435352698e5e4c3a443c8870c9d456e28492689d0b35041e44e0585f20bdc52c45018a0217aa591cb231c0a3a12866d3092bd20e221adc70d17420d6c01a491f8baa456c48f50ad8b86246a42dc5d310b52ece92285131765269686693d69347051c77e90ad1ff6268c4d25385863e511a873c68d1565065e2e184ad032d350e29b931118fe439c2058d42a70717549f153138d1a195c34c9312a6df1a34989d3132a8d4d860f88b0ca6bb17545de53498dda1bbc5905287abfa4a1a7d7c3470cce3eba9a3d6230af54ce6205929ca5ef2b5409e89ec9f3f4f5c31c840b0936513a75bc5352dd52436486852886af1c1c3788f9f06ad23e600688f9051e3ada979c17525c92d165db8b45084622ac957c529212d3b7676e92aea5b714a477952c98e5a1cec1f65257a4ae1e2a5b3c5cf02822d9c73f52578282107c73f524f87360efc1f344098c16112c25584190811492e93384270ac5484e18d8ecc897f184425f51eb8d22441425690f0a3ab2d0c96d4309a4ae0c228bcc27907ad2fe608884de90a309dc8ef441d816a4d1a05cc0b9083a21425d2c3b728191e2e5d28bf88a8745e42a1878aa2ef10a422d955ca2df226c8acc7dd0fe23f4289dc5d1016e50d2866c0bb073a174496090cd037144963058b432a593b5e2e880b71dad446634891190cfe497c0588a32a1e34bcc33f50ef895600d2185c0bb073a1a442e888d116f24b040dc827504f24a2c08f830b118e4d8426f50ed872e1f5c37184a487af1714a4283d6882b12ac20a86112a91110e26990a0887f110c21f50eb82825572866c11f2b7d42e68258d5a9b2b365451d5055968619227e4c4a717512eee1cd86e5201a184c308843d17763f2402d90ba9f93184c30886e50d22174450d843d0cfa13723ebc4ad2b15192634892db0cfe09f499c44a58ba212b46aa941703162db432443cf8ba202ec34a874f21d65adc8bb90ef128e18243eb81d9079e45ec2528df48faf44147e487d6879f077c1e782e305d64b6a825c0332881404eac88ba89fa347dc87692e4802f062c2e290b91ba6005a454c5cf0a7a5404798841710d322a45dd476d8b9e062c3b6814116ce2e3a15ac2b52c251d4e29f88bb0de60e4c3488f5d220a59e451c8869031e442408687529d4f3a9cb5d42af93ee35543fc8697055d0d8e90f853f171e2c7c1b14f7b872a09ec9828d1d0a82024c05c8b7b17c2414c3554dd7865a0c3c6aec2131f69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fec7f080f301aa31b44088fdb00a2041425a84bb1fbe0fe42d696b1042e16547ab819f038207cc0bd811702360d0c2b88f1a83e7139403485f5235a1e4493287a305e207ca082c7fb1fc213947f1880108e204144198831238e208c3bb92090ffb04247108f4b1d4a03cc06c80a30ffa066c0cf8595104b372c7ab4811821238843fd84131fc11ff607980d91e96028c92387fc90031fec7f08fe50be63f9403d8fdd06b6388404580690ff63f84273847101e62044251882f0f3214646ac84b5097613040878fdf1fb63f3c02886b91fce122c400481190221fec7f084e708e21e646ac810f1f9e0b147e588251066471c33d964f1fbd209623887fb1fc203cc28c84bb0cf63f7a408cfe9102207422b9d1c7232d0d6e08487ec80f701ec0e8cfcf021e1fb203dc7fb1fc21acc35c8fe91fce18b48c340658ff63f847f284e708e203cc045807b1e3601940e8835a80f73f940e3808b0ff63f84273847101e601ec1adc8210f0e20bc2ca8519096a12ec412407b88e21fec06a8c6d00c63564087886f090a11fc03d8fe30862238c0b48d6b2ace11042b9856d1d4a447c1ad920090df10c44bf44718ff63f847f1847308ca11642388d591fb63f747f3810f02fe3f3c3598fe88ffb3a943fe8fde9093043c35c8fce904b44047ef48118ff61acc7f0480187f2109a3fec19b033e3d5c08f908c8ff704443f6c7991ab11ea60b68d588f3305b47f147539ab23dc40b3918d1d491be661f873e87470e8c8b089f68b53201c7cc40d181764a7433884ad0d2a355453186830dc61b9436b86dd04ea59e42d4882501a106ee0dd826728f9155e0c5827b0aad1aa656895cf006919c60c4854d2cf11926349839d058245fc05a91788b6b276c09b8a648b6311cc8e045ab97423f4a2d4c5d10c7226142da4557915a505228ec72f1dd1146e960813123ee1f6c3ee91db100e249c79144dd874a02ec26e88070fba1fc48fb946d25c9137690a82ed1be62de40b79278893b1bb42ab437d87323b3413d8ea3102215041c6850322060df224bc3990d2609ec75188110a06461c8819038876b1a5428d8ed724a10d4e3498ecd04f61b9494842998d1a0bd4a7c821505310c0e6a08a73074e1aa448086b109390ad615a822084df28dc5aa8799164108ee7b78b428467285c3569584842f16c4b34418f91f24bd2092c01d1d2d02b697b8ab2801304946a08393258a09fc18d80ad219a125cb6b94b5076e459c1b7832f0cce08840258691001231947dc8fbd1c2e3ebc08187ed10021ea43868361031e51842a291050ea6174c2b793af1345063e7de81c507a2066c0f985911f8d002638694b5092e0494b6b822100961a448b380ad0cce09bc6ed8393096a3504962827f063643341db836f07a20cbc5d28e1700123fb47eb87ed0ff61ddc78f8e2724c635940b393b5034e3ad2004cd41065e063c81393cd0012393c9318d9b02ce4ed40d38eda831f0cbc169818f03ee08846a0832f0ffa1fec8f18777046608ec9e688ef042e1be49318e3d01ee02941498de884df04946a08393258a09fc18d80ad219a09f418196d7076e0cbc3958ca918f24f7c169826f0ffa478c11993cd26c63c5464a426f9a820edc654836f07a20cbc0c7c1c50769049605696d722ce04941a38667031b08843c98c64824b4b1418d82672dae459c09286910ce6063a092d4b5076e0e4c962827f063602b4866870d06c20634a3081252a12125c18191671bb6385c137867d0dd24d34578856d215213740de955d241a0d4a26ed67f0cce0c1e4778aaa84df0e4c962827f063602b486684970e7e376ca5a83b70e1a0d840c6946104fa0c0c8b3826f0dd24d34578867f0ada13749878353271213b4091830686a7498c02b830789222d12137d4b5076e0e4c962827f063602b4866870d06c25184a84849704ce0c0cb6b9167177609bc454855e831b4b1418d80ad0e1a049424b83032dae459cb6d934b0a8a087c33983470cce08846ed8f3106aa10049da8e9e815b125c962831b06065b5c1db8393015a0c1c0c687330e561f149ef82211686012c1f484550226136a0c6d6d70c160c1c056818d092e4b1413f822100961a441a9870b06361ba418194b5076e0e4c683822100961c2c2d484ddaaba02dc09184dc860f459c056860b0e16125c962827f04ce0c6c18196d7296a0c1c396872b0dd2147409185ab034e137413785b3828224ca2d5d34d028d1476a5a831b0c161c2c183872b0dd202b439687c5031a0edc28e85a9a8c217fc1b086410af91476a5a831b0c161cac056872d0f8a125c962827f06060e4c0c18b43037a02a457843078c161c2c24b92c522ce0c1c32893f50a3a4d4433896068a3b459cb6b83070ca21e4c9fa822107260edca5a860b092e4b143798c5b0a3a047cb3f93e317f60d140b08c428a3b1bcc61484010b7a11540de430787260edca5a96d727be02b40c6860b0e164b1413f831b0606459c18394610326372c3c18361003600c43748f3d0e6610043e2862f187d0c1e1c983b72dae4f7c056860b06360c0c183869106a641542de80b1019e231a183d1670c164b14133831b2dae063e9a6826e815b4b1413e96d7076e0e4c056830707d24b1424d818d0c161c2ca5a816f04ce0c6cb6b91670e561d3c37485350a3a063c6a091ff10f2211c2d085a920fa2b5a2d4c5a1285a) (ReplayFast.packedGroup 6 0x4c45728ac683df07bc1d08b15118a305214ac31128de5074a6d914509ea071c45241ef876e2f149e0831b0ffe0edc5e29167172e0cbc4c1898724262b1c17b935b162a4c943aa81c90d3e1a6434e87bd075607bc3c48a89232a33bcaf08bc705290ede18d86f71a820edc3ff8de8876f350437b871310ee434437583a1076e0f24a178b970d2e2f0c0e493a7158d1ffe766969c892f0e9424b8ac71512578c58a44978cda125c2e3900312422a2224bc693000a51d2038c07117b90df61be84968ffb34a4a3742a79076211c15347fba30651ba3f6c69726dd1026379853d08123ab22ecc53d24ad07f639487f91736581494785d903fa3e3a159c2b317e50c26398872f06111ebe37787ab8d1a223a3d4d5910e7247b23d3d23f21691e8e9ac80852c5a2fe23ccc40922311e463a6898a8eff0db493f40f581ea4b7c521475b956604ec56a47538f26254238ac39925511ad6ae094e08bb7156c83d850b10b5175e2e38d148b5b4a9c28590f88ae34a7429f8b8f059e59e22acc5c9205d1556afe92728aa75a148c482b88a3304f424e425384a6337a274ce1b1c4e094467944cda08640f42308d8089831bf4a8344a38d1e1d52238d0171b0110062668a7287df1e4c62d43cf80d63d821dcc4470e12596c8da438796864e9a1adc40121f90d360dc8dd300f7043403d430381824e22139c39304e60ee41c642f18a6e1ffa177c53f0ce2291472b821e859f014c08f81a702850ace118800084df3a7475982511a1d0676346819d156206741378bce854f14dc853426f833a2c842c586f720f221e4440883b10aa09bc9a987150aaa156459385350816463c5108b2a84df162c83c8879108e20ec37b8937073a02ec1378b2701a24a7434b840b16de3adc2a9426f8b161c5429b8912833b0bbc785826f059e0674178813126a60a1e2eb9079042621e43f881ba833b09bc16782ef1e161c3c34485931cd617240ce82b3225605a48b68d410d6a1d7c1e78521028e30e20cec2ef000a3c2c73585c904de0b3c38783d1074a13740ce814726a60a9a137c2ef1e1609bc2c98e6b0eb618241598287017254bc5dc428784f615041ca8b7b17c20e840ce8f7b135a084c143426f85de09ec785952f0dee41e4441880d04de234476f830284df4d4c137945100120c6c1098fb505650c0e78592c105dd0bc64dd8cd7269d0bbe346952f15a506ee2e8839d017606ec46842cfaa5e2e020cecd4103390ace586952f17450a1e8a48287261a1c4c5b0943710ed0a1e32986b7144e48f45d74045a2aa0112140c0b5057907ce2e4947483a3363c12a9022838334ac9c6419d9d0a47fc441880d20b905ee377878082430e9ca834105820a19b40908e0501f60884182836d1f4216442c5816d162e4a5c6ba811b0916464a082ce05020a0c141b6902082433814182836d203d046e2e485cb0155041607d865d1506197418140fb860a088452e879306da3e82079c029005e2be2053c3651129028e23f874880f7135c3d792a480cb13e4240911c808b44042ba40418622434c99f4039a65242e2000c0010f32356401c8f1b02b63d24752403980723a940b48fe280731e646ac88610003035406c807b0dc2000471081091ab200e40cd81670ea63a940298eea807301ec0008e21021235640858fcf0ff63f840228fe509ce071c01c87a7249a3f2c106811b024e036406d81670ea63a9418d8053050202bc0a140398002388408d810b1f9e04240228fe50ff63f8403d80d923ae0f4c7ec834d0ea500060228fe50ff63f842f984e708e203cc04580fb0a3220c441788350eee1e9c02091d701460004021803909463e2c6ac913f1f9e0bbc053404180823a9403280d90336067c41240fb8ff63f8426080fb1fb501063fd8fe1008a3f942f984e708e203cc02081a303823f6c07d877f014503ee03287fb1fc2037425a84bb26ce3f7a039d21d034101962ca806500e63d5c07d819f1c4103ee022807b0b2a01cc9f88f5700ca066c0ce8ea50242349a039c065033601ec06c812b03220c6c0398e2102121d4a039c1d100f601940cd812b01b206441c38fcb011e254c7ec82cf008a3f940e982ed050e01cc6ac81a31d4a013415940738ff63f840228fe509ce01ec37286e10dce11c40798c6d00e6018c01c962501f61ec48608fdf098234147ed406580f603640328fd902f604120e0c4c10efe3bba032c0451fca1fec7f081c11c4201948eb83d303a101960228fe5038e1fec7f085f30116139c23880f30f461eac41b85190e8212ec7f48fdf0cf60b3c032882100d23f720e0c7fb1fc201147f284e700f603640858fcf0be6071c08d817b1fb20f4c8eb87a3109e176a0bdc127069a056208dc1091ee1011608d80451fba15bc082cfe302c63c6a022c1051fb6042471080450ff63f842608f3b102a208c3bb87fc823704147ed87fb1fc2356408d8fdd1fc6104c1ad8e20823715bc94c41058ff63f8408284e909ca3fa47ee817f0ade3f9c7b887fb10923f82082cfe3020a1ea403d86e10dce0354028811b0af60fdc5bd8ba12315046e03d86e10dce0d34093856f2b1904167ec87991ab201447f187991ab2043c7e782c906b63884045807b08e21fec7f080d901aa05a40b18ea51e3615bc8c68fdd174201a41f78d6c80f71fb4082807b1fb904160848e210116043c7e78fe31002)) (q (ReplayFast.packedGroup 6 0x1d34390866911d20e6c1ec82ff0e920d4c1588a0524b602d4948842b210a51924c3cdcf0b8a1a4c1cd88a722ce498c4c383d9021e0bfc0d9911306a60ac400d8da0930f0b04027902c87031d3438287210c2a19a44a9852713121a64474839b22ce08844d19141131626bc13892632a0226d4894938903664ee41c087390562390407789cb08be261a1c0c74d0e42498c11086690736459c378938907024ee24dac39b246e490c08793891eee440c4da87391efd26be110916716e648dc9218749260205647a08f810921268e242844516e6440c6e2498b844245044808f89238a1524b3f849126622dca4c4c74d0e0a1c848b385cb128e5a2483d855b0bba258c33482210bca08a4240881108863e24a3d8b730dc635fa4c1c47d2b19149e34c88e90e9a1c1439086511312149c4b18b2b0b0a148c7a08b1892c70e6c8b385cb0ab606dc114886d85621d22293c8e9131208c430a89530e9a1c14390916710da172c4a3968920f6156c29386690442179428f8983231a0b7c5ca486d8ca21c14595858f0b0a148c58c8b1312c65402291c2310e02148c89886cf10da1fac0b1833693131d3438287210ca2459c57586fd0d16176c595858f0b0a2ba44bf8aec930f3ff44c2c23115e5260e0b68d6692ff540429e957912c711f44804953a2ce467ca0493b8927747f497149339d263a6c2328e98924f4fa49ee4381a33e47bc2e885c50e72249c8c5821125fe4b1c1c081b32722030408680a91f461244308842a924f26bc97f492186d24d4c76a4913973e426c12d82551d11240629e8f8891f354dc52b48e397de29048268b5c918b4f9c9d591e6915309c499e91e6911f36ec99e8ef290df04ec24e485ba1c22e2a427c635280509b6188826d267d21263ab8053028e150c9ac4837873a4aa241ac21512a120ce346817a8b6b163c2c48bdc85f716d409c813b13a10a5642e889b0eaa1faca6c82fb052920c68d8872f218d20be4f8933e8fff16fc3ff47918e961e42079c01b01e50a061ce8280904b1a4c9cc476da8064e5220ec39d083912fe30584be8c13225c304460f872e1db2061c10d01850e0e3078f0683af075c1c143f38d460fca411c70926852086305912290231d3c7864527809a149a400c69315851ffe98c92e88a47195c29147c18736281a3dec7d114391e665088bcc8f131a347a1469d9cd64c1a21fc611087d19be305866e8c07113c56245e780ba258a221c74f0de61f446ce96991a2e463422183690e0a396478b93b689a71a3437a44978e9a172c6d344099a8e3eec2f38cf4876f46c4397886487471a2c3758df486eb00f45c193cc855f1bbc3e0821528a907be6a091fe832747f40c9406f83de2e5c1578b4f00de459c5e2406f8dee0dd45dc8b15074601bc5bb43a3855e0edc5a7437583de2e5c1578b4f22ce2f1437b8d410e2621e41ba853f26b60e8c42e85d3220a36ba1bacbbd06ea174c1578b4f03de2e5c8b38bc5074714f41578b4f03de2e5c58a935b13121bdc6a0871328ce21e45e1800916ee45b442e81311b5e2c7c2044375855e2d3c0f78b9713120dd45e2870d0a7a0e8c5df8db50baa14cc0f59467176628a43cc8bc2874714f48de8f8320f644f42bc4375855e2d3c0f79167172d0abe0f78b97065e180c5e2874d055e174c1ba849706ea0e8c51485cf055e174c58a941127e22ddc0b783ad2abe1e5224bd35d1cca2efa1d1cb151cf20dd41978603178a07bc5cb969d1b5e0e64b4f4375865e180c5e281ef172e2c541888bb907460dd45bb8497145224ec47e87952d3a36bc0ba90ad1779125e0f78b97162a2ee4157832f0c062f143a686f1092e2efc9ae8f8d0d12554224bc1ef172e0abc1d5c5d320f50dd65dc82af0ba607bc5cb8b1506220dd21d1cbb9055e174c0f78b97162a0c441d68b7706eb0dd447e8a29075641ec5df437583de2e5c1c982af065e180c5e2969d1b5e0e8c8568e02855f2c5418886ff055e28a41ba8bb9275223f43ed969d21a225a48ae8743257a2dda1bac1ef172e0abc1978603178a4d6c1ba8b770726125c3f2969f1b5e1ca224bce7116290dd658a82af145225a444d87dd26810abe1978603178a07bc5cb8b1507360abc5df85cb06ea125c5bb83ad22de25a224bc55b0b961d343788ddb1a2a134ca804375855e2efc0f78b9707360cbc3018bc5162a2ee41d19550855f0cbc58a935b055e2ddc4b4889b0fba1fc4a4a94b90262084c42e969d037636ba157c5ed03de2e5c1978603178a1d3437890e91b5e2ecc157858527b62ee2157d35b18fd07be5448375177e07bc5a782af03da56ac51483ab8ba63eec9ae437583de180c5e28b4f074e0abc1ba900303922b1c1ca83a32c6e2a221d1c68903e636ba1bacb150b8e07bc3018bc50e961bc45a783a7055e0c445448e7b1bd62b1a0f7c1ef07550abe1578b7703d21e2451442af87562ddc3af8b4f092e1a24b4e8daf074628a434e8bc30c160abc5de8375177e00140f943a39b5e5a74b448bbf15120be4ad583a326b91e261d28789178a1bdc6a08713110620345b8478987565a245638a8919de202458a4497892e59c234ec3a5273e2a221d5c3d1278d07be58a81ef0d125a746d783ab16ee0edc1ca81f317890eae6d7969d074a146c0f48a2883df2c549ad87550e52452c3fc81ef16ee0c4c1d2927d2c0a47dc0e48a2902de) (q (ReplayFast.packedGroup 6 0x21943288005037e0bb41ec807508aa474c04d8d031d4209cc0f3822f09ae0dc4743816d19ed079e1ef81e7075a2d820f3d1f70fb6476ca0987e30f3e43443f0876100ce08c45aa8a0b0d324e8c1d78f2d0d8217cc0ba81e7176901d68b381470de21c14b40807504e60f7e5c88231167908beace8b0280eb229c8b3874d028e00140df83d90de21c14b4082b100ea09cc4c2822e84e7176c67d422f94020f7c57a4075a2ce1d3437887052d02219403a91f6837f0fa410d919080eb0ac40a3807519f6336c13940758562051c3f188410fc21d84006808b0ca2113c03a85db04a20954291850b0902121c0df823114161c8c30e86c0837f0ac45238b610e4614ac4f386c1045e47f457781bf02b1148e2ed85230922102c2ad8a470a6a2f8a2edc16d1d61156e1188a0b16aa14d60b6966e8a4715bc21888e302da3bea220c07b028e11043a444d799fa0944745444180f6051c023874d066e2194382916724c609c42468485001a149c152837d8442110429a42a5801a0a0c3b685230ab609ce52382311415086e01791fd0492244a02fc07b008e0cdc02f82730e9a2194242837d22ce229c26b814707b2244c8fe821a84e7459c45383930e0a1bc4293827306fa0f641dd82a52609156e39189e722162c8a02fd167114e135c0a3874d10ca1c14110805f07b2244c9318271091a1214006855b0a4e11022adc2210a6b4e1c29a44418e46232c4f384131645017e3a691670726051c6b7805f0716286c15893df08820fa202fcd6f114e1d34110814722ce135c1c988650e0a1bc4373832300be56341c6848510d90a968fe91912b1a15f437385450bfe450c9f292d3044a0a94027849109f643fc9af45278562149a29ace9b1d323a4c2098e948a4f44dc2be4441a4860b649e2874880bf1b9c372832306425634242847d0882244c622845500bd135e03f9405233e286a023c07b0262011c8f39352808f01ec9a991670e0a0cdc3a6886508fa121c245807b09ae04c422786f10a7a3d748d8841f29ea15ec26582b12caa149c0b4804716e65bb4703853504a233c46d68db31a1236ea29acff71fe63fd46848e248a4f05a40b38d5089af04c48fe93530a7a260c8f34217842e29aa24bc5490062006c92544098a8a1e0a1a6c53d23ce15ec45a857886571524ad342b593f6051c22695e70a7a36da10bc01b003e570c0ac41b19202051a054ceaf1d621194754407b815223a403d40e9824e219a03dc74d219e1c1439093db0c1601ec1cd80e903621d249ac808524a63ddc39c812f225d06c63a687050e42182c10b839b22ce1bc415881b1036e1ba439c85c5024e08de097958c842f0e6c949860b0e9a1c1439090cf22ce1bc420487150d26171409791410e920ac49bf839b140a02bc10b84b30d46476492d96a4842f1a4c30587c5062a1a14351928524b504be305862d220219fa074c74d219e4f6c305807b0a5204c4037924500ee04ba03dc39b22ce172c83d855b0bc651d424b807b0a5a0d348c5947b021a085c1c282370d0d02a607480a9066d04be2da888e815323a409780a9042a2b8415a968917dd0ad63a691670e0a1c840e1812f11d22f8c5eb813b0a26161415a891f17d50ad609788e901520854570821313864a6a054c74d22ce1c1439081c317c62f5c345813b16c20c4419587e3108221540548bef0b0a24ac4a88e6f17d654d45c840a98e9a459c38287210386270c1cd86f10b9641ec2ad89630efa02a415a85e50452120428f947b231a2e544e58d7e8887498c9c4412f96621d34867839b00de01dc29385d124a6110c097855b1b7614545954443a2ce16242c78b211656110c9f3412f914e0e6c2e8925300de01dc3a686f1044e4ae41108ab109ae354417a8cf11afa0a2409782d91ae5149e3828721219e01bc9ed8b1b08462c8428885890822368c11490968813494c39c81c081d303a430a83378e9a1c1495540a9a33e4cca03dc5e30736172c2ad94752c3a14b4054807a836315243a691670ada056491b912881d306c47ad88a70812459c0e185270e3a19445698ab5046214d43ed88e9159a4adc07486cd066d03a68b38ab50e0204ec0744535a2ce070c2938ab528ee2b4a074c6990bb62b742c280e922610cde18887010fce214c8f083370c4614d40a790d68a4f1bbc98945239d5e0034755910b1d5110268b38f5b038619440d8852701ae0e843e083ad0d321c043a6895313422f2c5c0868b0812176c5ed8bdd24b21754291885692a7035c1d087c1075a185409d8dcf2d1217144c3858512fe2e1c4a98b7c92ff35bc4bf498793722e2c4bfcd9506a606b413949538a26247a3e0c74d0de2089a293c69922ce1d343788527044e2d42293c6fd22ce1a2c2ed8b5d226253544354381a4c646cc160421ba3221d220e1c70512fd06c6293869911d218544a9874d0e0a1c841cd86690702373c34985c50b9e070c0d8947b238a086c49d82c084371a4c3a687050e42459c89982ff1bb2086c7c484910dc626ba10dc4451346086c7d141c39b9e1714349874d0e0a1c8433488e9130e11144d19101265247f47d1821f00aa1f0418082ff038641fa3e0ca3b0f81261e6e785cf0b8a1a4c3a687050e4219a44c488e922ce45044c3898b16e647f4940958d09223764371908b135f4c3c33f498b930e229c8b387052282373c2e785c50d26) (ReplayFast.packedGroup 6 0x70c949822b24d20f8c1d083ed042e40540988023046e2bdc346825316b64484aab83130ba6005c5a042538baa555a11bc1310456008c37f826d21ce08dc129425f8fae062c95d4253a2ba0ccc44d86c710b908de02685d30baa15f45948b070a8a3a049ba42178262008c10b8ab7156608be37f826c842f1d3c55a8add156239b468c405f80be02aa0f3cd6103861b8436d86e726ca0f8a0e1c02306d106fe9e481a0836317fc79894870ac103a65d4838a817b13a405e8cdd04b2383a05ec25f04a502a6b429409057101ee2218146808f05b46964023804601ec054804722ce1d343828721017a4f9c54c804722ce1d343828721017a4f9c17d80e9215a29cc54f882f2a961624552957d00dd03a68b3932b037d02f638286f1028e06c429e8f5d129a10840fd86272d51011e8b380e9265e08dc074932f22ce085c11787050e9a1c8407480470b1e01bc867932f0b0a1bbc32880bd0b1e01bc10b91e70916121c0b68d0a808f03a42f6874d0e0a1c848b386f1008e433c03785290a2a079c4548dbb0386059c77941c38a52079c29e932f026255c4691404781d2459c0e18046845f144ca988a6c83874cbc28989d91cf229b2023c0e90e9a1c143909167045e09a40e1804705f6108c6ee8ee28387459c382874d0e4203a411782690bda1bbc3288481090e4cbc84591e704960bec7588ee7038618749964269836212040fd422fa65e08bc11bc13103d654c44e9422f9de6085e09b89de808f07ec8f38047069a5a44918821683f70ad40d841e7828e0bec77941c393c239e453a40e981d22a948b381c31cb22a620e1c74d0bae2a62074d167265e29cc8a989de815301ec01180a911d203a48b3932f037f554453940e9a2ce1d3407487050e422f745378a8f12c61a2caba40e98e0a1c840e193da815301ec01180a911d2459c3a687050e42070c8678651265e03a42c28a8f0a262a6c377917081d31d343828721265e459c0e180e90a262a3caa88a6c81d34cbc074870522ce56d42e993bd0b8a28d450940e98e9a1c14390932f22ce070c86786ef0ca202f68b88a9a8153008c05488e900de163c2f6874d27b6108c6ee8a8f0a1e4aba054c02300f623a4054813b0a9e01bc2c7916714da0c446ee9334815304ec2a7806f0b1e17b43a687050e4219448b384b50a1e10449e1883f103e11e421791410152109496d40a980de12d42f685292b3501ee0118a66808f14f424b958c804701ec023802322ce1c0c3a6872113fe02a40a389010c4e051c37895b702863e0c0f58b2a8153459c3a687030e42198c054806f00ee02f40df8d0c817b163c2c48b2b237a2c82054c06f0b4a58b4042933d230a34ac45490f701b600749a98b21126609142c480a9049e3b1a011c0470e9a1c0c390866300f6459c03781bf00461694b168085267a461469590f701b6007449982450152093c7638ec108ca3b12011c74d0e061c84331806f22ce151c37880bd1eb203a429e85790e92079c03b96a900b6014c7c1894d2cd214a40118bd3248a163c6dd41e7ab6e0d52074c0bd028e1d2205ec1bf0e9a1c0c390866300de459c37882b103ce051c0fd822f0b92246c1108e630c024a0c00d80e9017a18a43268077270e33e2117d1670e9a1c0c39081bf03ce051c0fd86630de2051c0378237045e4a0c8fe8f9101d23b74314879b122508be0a382b100de4bf4a35822f0a9205645118efb0be217d477a4237828e0ac403786270ade03a497e8159144608bc2da8efa845f2f745ae8be70b6a20ba0fdc66300de108c0fd8529248a01dc68541fb8e06151c33186f103f615bc94185e306563b748fe852d0c52044c48941fb8de210c4b4d81590a92049c032945883cf06fc3a687030e42198c8b385471f8a1ce42e685c103ce04bc48041e79f8a17042e385cd0e7a14f48b382b10e9a479c92588c524625a4402b92831b1a19341378a410baa28f20dfc74d0e061c84331916702624d4c9f391e723624a5429e96910e7208da03ad5b716f60c9202fc147009a150a023c33700f61d348b3870510ca011c02f8f5d00ea24040928891090a09240f39167066e1c143a6886500be14f403d804700ea240423e919303f606fa10dc215159907ee15882690af1079e02996ed227a2e520dfc33700be3d743a688650e0a459c03d804700ea240423e92b113f6111425981250492120424288911cb206fc0f3802302da3f0c25b8fc083cf01ec19b874d00be459c72c8f5d0e0a011c03a890110ca121423e8481024a092495889fb088a12cc0df889103f6079c51741fb99ba05b470c41e7833e34bc0b68f54837f06fc5e981eb145d06fe011825102da3fc425b8ff680eb3d7429e874d10ca1c1445391670de246c48f3847d0916107cb2a85270af653d4ac681dd099600a48fe821b07b25bb43268d03001a200c03a8043270e0a0c5ef84e1038a03dc05082730eea019cb53407599f205b474d405f808e0cdc3a6886500f6459c0a384410562017c9318271091a121403a83370e9a219402f8485091a09c4931916708820ac403d8147008e0a9203ac37d0019017e453916708820ac402f807b028e011c38286f12d0201d4110891307b248dc6818159005e006c08b95fb04e6135c0fd81bf1e2253c432641bf99ee094473a40758de2229c8b387050882011c03d81472d020ac402f874d066e)))) (q (q (ReplayFast.packedGroup 6 0x2caa102c0a3008e14f4011870525ce1cbc8d88f8908fa0d9439340a3a3ce028ca8088908147464c3978047040a4b9c7ae95010fa2028c102c2051eba011c8c091e70fa2008c18086671e92126424a4205800a464c39c95011eba479c397804705821d5c6dc80d9231a088c1028023053d0816973836a838700cc07041438e5237a43f28a27297238da070c6930c26050a009c6930056025c07088bb1042004a0afc693044a08140a1c2790025049601a8b7b2ca104562618bd880bf083c78c401b8036050a023c125008e0c7c02f831d022a2dd4a808142822b011c372831d063e017c092812f06361a4c38680050a7a19fc342809704ea00d40af855d07ee105c2af92710af6050c2848157146602bc0c78529022a070c0f3c5fb00dd045634986e50cfe1a14519829b0229063e2ee8b98822b14a408a415f824a011c18e831f0d261b943428097006a56c4224844b1f3504be349812f0d0a025c01a89fb08321812097c09921dd049602f869300b601640298f83024a3d742e6929f09be129c4fc412580be011c02d80590d261b9402992b1000a0b04386812523261cbc8638721067a0cec19c93cb2cce44040978505220619fa092c05f008e016c02c86930dca014c958800505823e0c026801f003214f40928dd90cfe057c22384452602199c79c415f8e1a15ec2488157019d0496023805f00b601643728141256202ac7c1804d003e04940c7910102bd063e29486930cfe1eb49b6846a80bf4a5402f40838d261d4445593f51c2e19b4831405f8106011c02f841d0dca14f458f91bd0d260014880867f0d2e479c02e841f00ae05fc05582c1076e4b3c45582ed27024c9a041c05f010601748f3408380be020c02b91e682bf59a46ea8b5680271a040098684810714f402f8b1f008e1074055818f237a1a4c00288250582479c00c870d0a7a107c028812524e215ec0ab833d12d617ea02fc047063e0c743728693000a14f402f9275006a057c5ba83f70d0a09d404185cf1b5214745d68a5b063e0c6c40c91f522f5020e023831d063e0014349805f24ea00d40af83f7031e487c8de80ab010628220c7c70d0a7a57544184083808e0c7418f80050d26017c93a803502be1b945ba867f0106487c8de9167031d070e9ac91cd0101063e05593810d2e4b3c45593f52659057e023831d000a1a4c02f92750ac5020e20b91e680bf011c18e8224808f057c02f91bd269a184430989570d26001429e957923ce499c8d8872f008e05549699275015600d420f93371411011e02f853d237a55e48f3934d0c22184c38689e9097e011c20f808282bf017c9a6861323ce4b4c02f91e70a7a55e4349870d000a1bcc93a815f008e107c1a1415f92ae28b48b3805f237a255c9a686930e1a001429e86f324ea0d0c58f86130d26425433588930096057c1609359060d057e02585a5115614a46df81671ded035601a92930285017e02f870d01aa1a4c002853d0de600e493a83431f0605048e440a38156282202fc70d269a03548b380a3077e184430989570d26001429e86f3007249d41a1805f00b60134335814589a201ba051c89722ce0354386934d0c2618444ab8693000a14f437980a302ae017c01c933d0cd649d41a1805b02822534268804b024b2f040f58a2a80bf255c34980050a7a1bcc01c92750686176420f804d00be2f7c33384450929028e3868005014503569a6861312ae1a4c386800502aa04fc00d80a30e1a1ef2051c36123524252041c6f306864bc4a85405f8d2605144fd8d5b0786050a023c01b0e1a0554051965a803715240aa831f005200bc386801b2cb649b423f847d008e1f7cb38805f0e9e051c20d855d1b9247f4408804b077a0d843a38793068e354a02fc01b02aa1c34b2d847d008e59c42a4926d02aa0c7c017870d0efe30f2023c01b02aa1c34b2d847d08fe152493691c902aa008c1a3804680371524018801b0052116cb4886f30b9a3ab483740479e9e058c023401780be057c00b8d610386100c011968524c6020c09281e7040e08e413880d501b6036493490bb10224d4c490822b031e4dda103c1c324c635841f1926925924b6426f801d24b9079e931962d21ee2a1c1f641259e7e106cb16405f802e070c6b0805f03ce091496c80e124f604920f3c017252a3584b4281c3003a00cc105911301ba12cc964868480bf3584201968524c60adc01181c30096079c0af801700be0074015823f2226461406c926906062044115405f8046100c6b081c3002e5a1493182b70096081c0af824525b2036c1f282390e9e2a7402f8b530f322c948458885053108ae9a9835b1d7e3b44747828f1aad085e617873e840f3b44aeb875a80bf1d6c02f41e78492092c00e968282bf0e641cd875d002e070c20181e7003a00bc88980d90f6e05643d293871f6e3a3c0af8f0e83cf35840e192d907c504962b380511b99017e6ab8ed0802f35840e183e3002e0e6c09240179ac2070c1f192c90aa635840e1840307da1d3c115926907c60e8410b801700be4a4c17392c903ce081cb3f9389060639ac01781092bae3d443e183bb07e62672103c403045e013409f878b0416081c2fc9290845f4d64117405f9092017c117d48b2bf1005e0e18d6107c6005c092c12525b1005e11581c31ac20f8c1d083ed0e9e04c40118017165608bc5af40179ac2) (ReplayFast.packedGroup 6 0x224046808f17164a3c3fc88a32b4a2704258860b025616dc56885d319d225a44a4412b811a023c13c8c510e5104964b98089011a024462985bb0b7215342a585d3024a2e6c5c5407f83521cb403f812b030a062405780b50cde19fc342827914660f5a095c07f034e02ec141808d0122022c047812b033206bc0fdc1fb1052417c4b6895b131e27bc94741fb811a023c8ed81fb12e24a3c4af41fb908a023404890b2835f031406380c9019602340488973132226a45c5868b03fa312c0ad8c36825701fc0d4872d016a061c04ec66f0eb101fe03f81a911e21cb405a80bb013a52141eb84af0cde080c7ff409d91e202ec04e88f101c3066488086f10e0a23942bf939101da3fe204ec0bb038602d40448183030e479401a407f83521cb4044809d00fe26da04ec0af016a02ec2ab8183030e09ec9828387038619bc943407f811206a4478920d0e5a02bc05a80bb073a027403f920d0e5a00c421f84b107f245ec095829d0702124204ec1a9241a133c07080310c2212c41ff917b033204ac33d81af26b219a404e806e835f515c38f9359044504ae8dc916481c302240d488f1241a1cb405a80bb00ff01fc8b280e107ae48fc25940e1815e02ec0708a63030a12bc11d910280ff06b405a839d0de209e414e82750cfa00d4a4090db02561ba438c87070e061c6c03f8d6b14d2420a0d4c1ad0de220da060d689036213140fd81af2b7208e406081a904a61d24246967084a70e5c8e8819881830e5c3b18253018240d4952801f04d247446ec4269811a02443e9425393820234045808f1bf2200c3e1867b1bee383430e86191c02120470542398b9643e20fdc74b0b3206be49a8239072e06bc09d81fb12b216248518a9712bd06be1cb808b011e06bc4b7890704a625720d7d1d10b961d2c8d887d1035e06a430390f51005094ea0987f5047f1f343c44239898a56e2103ca7b0d2609ec8094205ab261b6c76641fba28e504a0d8c023138d063e416932282bf18bc86a4143842a239a02fc70f00bd0506864964124de21c2084c39d0b8a192485483d681d31c3c08240df987230b43598c4081ab1bcc5db8ca081471a34558409f83da22ba03ac09f0132017c035918f1f0646f43e88047000a14f437980a30e12182c4ab814300e9028e3e8805f013e131c009809900d600b48c78f83237a011c0028665112610c42f28dcb141a22b41b58e1f2089027e02f8695237a00b40098047013e024c05980a30bc617940788a95062a1b740fd40a380be1f4426a8430813f017c34a80050b8e1bcc26d90ff0b8e017c34a84db1f061f4400980470a7a2714a0386950cde4c5c3428279079d017e023836700be004c023809f29c20204a7183fd0eb201bc1e38e1f207a133482184591336410204fc02d0fa2472204ac1c3044902061fb94e080c31dd4407849e80bf46f48e4802d805a173c002805f036d00b60418047005a0da4051402d808e00b4379801300be020c00285cf0a7a2d9c04093730d2604fc337809500c21c2404f95c1166a4a6a051c0470026017c04180050b9e14f45b3808126e600b4349813f0cde4ab43af8655141e19945c2409f808e001429e86f30e12255c0a18324812b0dac04f80951332164c6c5807714d102561e3836b0129027e1b583c7169a0256821816d1b01018629e80df1176251c98b88f30e12424a016c53d26e604fc041800500be2d9c2e78013008e02548f68bc9005a2a3409282bb0776251cb10900c805b14f49b985cf16ce020409f802d07ee56343708709259a03a4332857d09f6018204ac005236e04941fb958d0dc2591caed92b28103020408481b8810754042e791b1008e14f43828f8907ee04fc002805f16ce004c37980a3013e03540928d5b041e234435a405f8b9e011c29e86f3012a0ac47a08141027e069c04187052a0215ec1fb80a3006a356c396805e825f044c294869512190186030806e8107011c0978369010504be7a0813f012a050410f8693008e0ac437987d11ba2057c13d8279064a00d409787ff2ac63b820afc04705623d046e88897027e02540a0821f000a1a4c0d380130a7a3de4342909f2bfa26fc2bb834923be17940c740839e8204fc04a8141043e1bcc00285cf25521a4c0d38047056214f43a880831ef21a1478c909f05fe23c422f8709223e208a041c6f3000a173c95487511e8204fc04a8141043e004c0238e4104f20f8c097829b0a52012c0414143a23e184c40041159bc60ae2051c005143e3454009c0a3008e004c8da83b9005e049c20f86f300523b92009c207040a028c20f84171eba011c29e8693022a55e409f80130cde176413c8a630d0a140c88191ef2b2d04561038897014608149c0840b1eba011c29e815f0b8217840d892110936050c08a8bf082bf028c1038897040a107c20b8f5d046e057c055423797e208be0f58a4882874e048a480ab0426050c5e7868b045d08ae91682c0840f081c11580050d2646f4051841f082e3d7409f866f0026176413c8a6301c21a142819103275a0b3c7bc422b840e46f41028f5d04562244055422b976207a45244207840a3d74023853d040e2ccc9678b630622448409881372af22922103c207045e08ac8a48b5d17de0c4432988db026204dcabc8a4084574524115422fa2722d4446a8131026e55e4517422b8d161644a524207a6c2)) (q (ReplayFast.packedGroup 6 0x200c7b5834124c63c140ae8d38804f014c0d980c90de200c418d8707080e02f4005827f011200d4b238053016e546439793150682009a064c0530062061c9c240c58b9e46c4029c0030062002c13f805322a209f404180910116031440183851c96031e1e983051c7103160468091034e48849318f651a723d4c12d88ea80a700c4005827f06361c1c37880890116101c33e8a152b6e00d402980c519ca05b472240c5800600c4005827f01121bc418d8707080e19f4adb803500b2014ca6b85b3142a19d41cb808b11d603148c88345071601340d58f08818b1bc4018831b0e0e000c00580bd01060e5c045802721d21c7c90383050afa05e49848447011603142da8170818b07c44c040278de2101c88096690af9002e018831b017a000c1cb808b011e0e3ca50838900160d04013861701a1009e018839706360e2400180bd00160d04045808f004e37b4045815b0019009e931874880170c6c1cb838f0e0e1bc4048808b011e40247148407240e06b40d3900f018a3e5c00580b71baa009a005c08f1f2e0244804808b1c52002c013c027121e050c59540c5811e3ae40489009011638a402a800b004e2cac8d8813b17b902f6018818b0006020c1cb86f1018e1c1c18d8b8d018a0e3c19f827f2736454406480bd03e2239a05ec6f1011a0244045804d0e3e4e4c18286751af50136477804d017903262e2839704bd031e01880030fae020c04480cb018e2f7448789490dda2b2c17b94d8818f032447b89030dde031a065c18b25ba0e5c29f860f16ce351c50640c98122022c04780c90d1a1e243e7882d20be10b449240c98116023c11f4083800600c447f8973010625c43eb896d0d1e248c377878f2445020e4b98003010623fa062c31b072e022404680910b8a062c7b5838f04fe19f46e98ae68107248c046809100ff1ebc42590b2809b0b6491040318006013403f8030809b000c47f8955011a023c026407f811a023c0f88b8b251e1fc42d488e6809b248c8ab821511b900c648781f111fd009e2f9900a801713249524003810601fc0188803011602440478e2d004e000c72595d91a35000e0488031011601fc00180c91cb9000e0418003004e01fc018880303320134048808b208e392c2be80910116200c0cc8df1011e38b47ca80c5019a024404586150c82002c71140c9809a0322041c003004e01fc018804d011602440478e2d01de200c076917b025a4b5437894811c96020c33c94268107024404580ca806301340138003006203bc07685030796042425380e080630134013800300fe020c905811f21c646e4018411f81c2482a018d17b0062047c96084b281071c1401380030cf61bc4041907502124b547fc92a08213013403f808d01160492041c04d004e19ec03f839d011a022c04185d12c2a0424092ce091c1a1d046fe4109873a4e74531807f0112060485d803500b20c2a041c0032bde4404a2c804d800601fc382804d01da07640ee88031c3a07e2026c003004e01fc28087050de2200c8bd92d50b5e00bc37485eb0116024407785090a0a182c04189c0804f01fc013808d0116023c0c192b4804f013470e807f0116023c01383851c524ec4068cded02c638c2013c851009a009c13e90e305be3a8a013c18700fe013437890e9004e4f5c928805b09d9009e0448187076a009c2e884c7025e28ea013c6910112009c463404d81a20134001807f0de2022c0478109024a12f4095920b1c66075c0c4939114761c1c96b418980fe022c006839d011e13dc71781bd0be6173c0c2cbdd02762caa095c3850365049603f800301a23474751867727a50426046808b011e23c495a40d180fe022c048808f04f638b2065ce5d01931d0472d40838f6a091c711404d800601fc68e81c3241d000e03f839d0b8a000c0c581b88007020c001807f009a06140c48695073a0224048808b011e12b494e80d1118e38b417280cf04f20ed4160904b22ed013625688028007171403f839d03720244001807f011606140478e2d20ea392c09583d300fe0134001c8f1000501362e2839d037a02440458e39226633b4048808b239d000e34981890106171403f8089000634f413a80c88007430c2e2807f0d26062404180c904f219f477485c50d42430c7ff84b10112062401a85450d26061402c804d00b604241928113019618544f4808b26f60d3c0008ce51c8638fc709825108d2000a065c08b047a27a49bd8e47000233947218e1304a217cc47340c9873a0afc97181bc818f063c911407f81760a0c06280c70192032c0468091011e049403f81a912e626444d48b8b0d164a3c0fe87f70d8a3bc20d4c08d0122022c04781fa80ff0e7403f80af016a02ec0d489910d1602bc05a839d01120234047912d0d2609ec372831b0646427c1c68a7b12922cac17592852a62056c78041a981120234047912d0d262db413d8323241a427c7af838d132617cc7b1412580fe171409281a9015e02ec046808f0aae04ac0d782031ebe3dcc151829d05c6586432442038112023404785150a2625f44ad928f0ff2228ca1789c11a8e198c89241af817606bc28983a512b506be1ce86f1011a02440478f7d1ebe0aa414e867b27263d9c7c386b11eda1c7c7c241a9a41a4842095c08d011e25b44aa868b1dda248a092c07f016a02ec37889910d16155c2e2812512e6) (q (ReplayFast.packedGroup 6 0x172c41b41ab952201ba05ec8b3017a2c2471a41a983724d540de41a78156084c3ee86eb10ba2f3c870840c834b2c5c42d8b2a83332cf49a08a1883271c3c3f4418fa8de507427a83a7062220343f2876507aa52e48a28103038e04920c4c39728e906061cb886882f31a3441a4171a2421b446f7400380060a520a1c00315dd04be0018432825b000c3c3412b80065892094c0031bfd049e0018784824b000c45240158006005208fc00324c9035600192248123000c40b40298052049c094811d19d618940488ed480531944093812901aa0554384802f00520cc4761402982a600a45a140d58c6e111c2b786f10bfa0352084cb3b17150386a1c82468153500c05440d1ad422fca066c2f50559032e0f88ad681934e5c39e81c0818f431c0118364818b2f6c51e813d09c5030609d9420817b22cc6ef82891f4102de05b825504c23fea05bcd772075027e80292e2803f027c042810f2042037406d93591c92328c8c28d2b267a007400f8fb91daa113430a93bf0002056c1228f33069e15b41e2409f810a0444b16905100dd02460b49066811f07c45ee408d97ca022e2c4806e81071eac416905e80ff174434884ad1eba15c4338853f0c7e106485e91eb0bf21aa4106864280bf09ec3058387040e5652029c131037500c63768728804f0a9c7cf88591fd5000e001803110f207bc03f8003004e017c01888790df61c4c32989c100a6226c3fe891480ff009c02f8031100e2d9202fc8d9000600c443c865d23fd014e01888790006014c8ff808d011e009c00186f706ee00c4403862a80a700c443c8003004e24f48ff889b28de201c35895848063014c00181ef00fe084c06480d11a3a4c1402f8003004e0f4404580ab0aae02d4041802707a2155c0e182ed072a09ec018869705be0f343728759137e04844a0408b804e0f447bd407f80fe1f7405e4083908e000c36486fb018101fe02981ef0005017e2a780c900a6009c1e8800300be020c03f81ef1ef5017e048808d108e395406487f1018d014e045805f00a6009c05b8b2b005a027a05bc02707a2000c38780748117017c3e580270116023c3c488f680bf1fc402f80b6811304fc5bd8b690069017e02f802700060f44074405f804e220c40687dd011209ec02f854116d60e5408c827b04260cb41938131061e44b497792c10325017e029802700060f4402f4053933e031406488470fba1e740468091011639540658213019a03840298f2d065a24b446440e1823203463f880b6819b024404688471caa1fc43ce802707a2022c4c7892528263cb44ad85571181032e048808d108e39543f8802707a2000c06580ab131e155c4ad94131249032e048808d108e39544d58083804e0f442568119126a020c05d8b79073a18e4412928a81931f2c013808b011e0322062c7cb004e022c04780c501931e2448a40c581220234423899f1caa12d43f880c704260312063c02707a2000c05589ab0aae02da062c7dd017a24d40018d41074500c601383d10d2609ec75185570061030604680910b422512013c0030dee000c013894b11d5020e3f8879d011a022ca098082817b253ca5c8934816f24d4a09896480ff211c3f8808d0122014c05b941300fd02de42387f112ba504c029407f9caa257a029c08d0122014a013c975004e21e403f800310ee434441587f101120244045894f0df603044b2827b017a02dc1d08d95040a02ec4db905f132902de3a2942f016d0306046808f06f502f64668879108e1f743ce8003011a024404589351e5a52e44cf8213112e02ac4db8119216626aa05bc6972d4a2702041cf2d117101fe48a868d10f21f2c045808f052e0bd44754053925239544974027804e25d2026c1470de65aa2013c8790fe224d4a09800912c9000e0d88027009a000c09b89228007009c046808b034a06c402689230f3e06c4001804d0f5e23fa026c1e9004d00363f792148007000c0068027036207a44b9400d801a26ac4e3874b004e1bc40468091009a001495485c721ca267a026c053109a1e840028693138e023404581f3009a3cb44924053811a024472a8005009b1a4c4e3874b0de24aa40f985c7131900c682992fe8007000c0d881eb03e222f2006c1b112ea00340f6802780062332006c693138e1bc400181b1011a022c00688bd12e61d2c2df8f4512aa248ca0987f70f3e3cb44b794e52529003634989c7001a0e544db85bf28e900364e3800d152e2e2a006c08d011e4a3c3f88807074a271c54b91f911cd002e0c58e1c8007271c0d880c10016020c001800d121e252459583a7062239ec473400d8006020c05e800b004e242c4a2892f001a0c4473d88e0804f009c046809111f601fc48e4027874e023404890b323f658c2006c3a71289002e06486f100620c6c383804d080e02f4005802711e209fc044803500a60e5caae91011baa15f4006878d09421eb46ec806e801b00c41cb80030016009c1c2804d01921bc418d8707080e02f4029827f011200d4aae93912bee020c045800d02d239341e98e3a809b002c0188027070a020c00180910116013472580910116031a026c00b0062009c1c280c5098a014c13e808300060e5c3788091035a1cfc184804d207e0f4c80e404d81161c7c91392630e920d1402688d711ce237c995834a804f014c018831b011a0244b2380271d06) (ReplayFast.packedGroup 6 0x1f600c96e1192a30440038c6504b603fc65480fb00921cdc39586f107d201f43b887d91e6a0a0c082407d813201e2024c07d180e01245fd40fb8de243ec07d84870cc903ee0038c65195232e4608803d0032325412d82c90e6a1cdc39586f30e66071407d84eb198234841fc84c71846471430686f881f7304400c8c9501fe03ec093400781fa001a07dc461199d027e00c825904ae3002003c0070ca203ec36b86d5013e05740a7818d0c9646a408b8c26831b5afc003414f81f6001c04f815d031a194422786d70daa053c0d48bf682bb194400c86d70daa1cac37886f3068e4d4c32591af0b7a0db20a7c14f042e057461942178ca21b5c36a81a9a352065632596be829f1bc41b4814f02ba065400c86f1186a30b43e38769102610e40cfc615068d06566a086510dae1b5436d86f12352192c1b08bf319c613f48f7409f800e5b040c64007831a1cd439b872b0de61ccc00384811822333c04f86f925c604740b28c4e813f0634003848119cd001e0c6844f01f6006439a87370e561ccc0ca819f192a32c465c803f07e2027c37c815d189e045c63c80070ed6472a08bc0190e6e1ccc0ff83452d0a02861668220800f006464a80ff19721cd436b86d50e6e1bcc3258c7904aa001c66a80a11902470c7a6832f022e0ac4aa79352814313f47ca409f8032325407f86f32352027c0a38c7925c60a0c0cd91cb022e1dac7a68777190202841518c22833f1bc407d866723fa063400c87370e560db40cf919107d1067e36c926c832b303c379816912762fda0c6d6dd00de05846088099819e02620b0c6f127e903ee07d80fd1935056e379847b204903f602e80190e6e1bcc39982212096089421584d5045503ee10980190de208846428c03007e03ec651866d0cce12042278615193a328407e8001239605563b48813087103f639a87370e561ccc8d4816b042d03ee00c8c850de2098407d80fd1a822aaa07ec019190a1adc37892bf068e1b6c39b8951135a29f207dc0190e6e1cac1f640cf88ee11b46584099995e11bc667407d807e00f462e40679a820da2014c64b068d006604c8019005201f406786d502b603ec0ab832f00ce1b5c37886d902aa51ac8ad866d089e05840b68c77194e318c07e82d3048d05869948bdf0441055604c80670de25aca04cc0cf0daa03ec03387350dae1cac37886f31e06192c2b78601176e03546674019819e1b5407d80670e6a1b5c39586f10de6006478180990c95006607d80670e6a1cac37886f30032111c04cc56f0b4a18045db8c0e803301f406786d501f6055c03386d70de21b64a34946b05be456c3368099021e444c00c93c48133033c36b806728d20b7c03e80fb02aa055c39a87370de6303c0b48bf7028e56fc48480990921056e07d802907b2056c601810f047d056e01483d902da328207dc0cf00fa00a403386d50db60d741ec96bc819f019c36c80cf0c6a40ac03e83510e6e00a4395834507cd033e03e80cf068a03ec62787350e6e1cac399816102b6304489986f881f71bc403e80cf068a019c36c926d27e9033e033807d00521cd436b87370e561bc43798733194600846a080f706024afc9fa8be5088e54b409d8217028e51ec927888d019e18e403d8f2081ef1bc411083ee80fb01f411086f10de60da462d8793252e162c650407d8e6a1cdc37886f300fa0da403d8cea80fb01f407686f106d2300c39a87370e561ccc0b38161042e4634624407d80520c0417f807d0e6e1cac378836918060f9c94281611891035636b86f10ca23c0c9fa402981f6035407b87330e6e46e4378836700ce1b5c36a86d905ba4a2c93982092d76506c2bc802902b103ee37880d506ce326407b86db1d9a387a07bd1b90de20d9c1108c5b2776100496b83a71931035636a86db0de2035416e82db2c01035603386f1020a4a2c93993f90506035430a86f10de6113c223836d166e306c64f8c9d09ca442c0b0843b1936312440a81550eee56fc43a8d1281ab19b49fa836d1945026636b86d5019e221a033c6f10cce019a04bc7350e565b2a033c6f1068e03ec65183d919520714378809917e61b5c399818d05060bfc04b80ed22064a447d18cd5261211549d28c7918463194033861d008603dc65c83ff0d360b5c07687b1096a12cc2f4874119a5025e07d8099031a0bfc1418ca307b232a40e280970e6a1b5c36d87370e662f7c27092911d9a1a849848455274a31e461181a918ca019c169804301ee065406a8c550eee067c050418d8de2063207dc6f1068e27348dc809901f61b5c36a86db0e6659f411e8f1d2436580204cc0992d7e1bcc8ff887917c606746a740998de20d1c36b87332bfa4a4404c867b0d323352123c1f704a24a343cb40998dae1ccc36a86d921e23e8c33f85070ae9025e36b8733012e0264342423f90c233aa103ccc91822081c037423b8de2088437983691806316c00087930802094454c90cb14cd08365988af314ce3e4c5804207add246fc2348cb0840b09d4afe8f78804f161401341898b960622013c5d5004d02be05780b524260c6c1e0912d14f6061c10f4203aa3a2caa0fec0f9051e0bf20fdd4b3027a2d7455293ef17dd01c65958071148107e60f788790fba028c8708d1e83bb025c04c925e83b30c845b441d796562f54a6a41c18d1a2b4a0d8c68b179506be0ce9204835b))))) (q (q (q (ReplayFast.packedGroup 6 0x113c160807d98125a8c0e68d3680c7010c378803f0092018430a800700321cdc39996e500c631d435c86b318f231ec33680110c5a113c1608c710f2e1da4409923b039a31cc6908c6e80c7010c378803f0092018401e8615000e5b443d991a70eee1da48e5844f27e602943368cc901f60b444de8cb080c3185401f800717f6315c63087110d721acc62f8c650c5a319a024c04900c22fec12a8c5680c3096c07340498032300462c825118d5004602186150de219b422780110ca200fc0038019265601246008c5918d65b9406987970f261bec3b4910d234e4de2024c6510c2a1acc0248bfb18ae319c388862d18bd012608386f10f260f24a0582c909ce074c0928bfd007a04aa008c03f000e00646068c7519223184b72825500225b42021c03f000e00643788667068e304464a8cc918f25b9416382550d663354103844f008619ec660804918ca0dd43cb832f0ee227343ec83d105fa0a0c11d40498442489c1418c231cee487443e40438de20d1c3338cc90032325412a86b319aa0124109822115561bc433383471902010c36b86db0e66117c8ff82eb1d9a21dc13587e7065e4c341064049808605cc632403f80321cdc3788733007e199c1a3930918223254021804918ca0ae412d8a588093006439b873303fe0282021c2830442006464a8c65050a320201fc0610086001c031804300fa029401f8061000e024402440a5800e1bc4227866d2dd102461108615012218bc6648cb918ca096c9c740918de204141e882210c2a02443598c6704b600f44458cba8123332c65a8c610596096c01e80ff0ed21dc440987d92d4607f465e8d21183d0126378807d007e088403080430c2a001c052862f0cda0124227809119690296b74849300dd012602486150dae1b5437886450cda113c3598cbb1966319c0e6925501fd01f60308043000e18d43208cc90d66335201fc0610086001c01f8063982218bc60986b3181900fe0308043000e00fc65a8cb90c5e1acc65d403f80c2010c30a800700321cdc399803f0c5e3324b74806f092608741608c651a4200f407f8063198100fe14180610c2a001c36b86d50de21914336844f00fa02440528cb3007e073440a881d0eee1dcc0d080ff184a46ac63340a58d660182048c0192dca1bc46658cad0596050c64f8369067e0d1465281cf189901f600c87370e6608741608d2100fa318465e803d229a03fa03ec6b318ce330c01e80ff00c7495491d40618032001c30a80431802325431a8c8b0c5e325c6488061183240c436b8733190a018c6448d210cfd018e031810100321bc40e691c706d20cfc1a2869f190e311c0e7809080c3006464a8c910202018462c803d08ba1cdc378873301360b040828793009612d403e8293285901f605285730ef1018600c86f1043a46ac1108c8918320a0c0df40438032010c6008007192211d403786510c2a1abc64b86411916124c23a8019043a316484484e52dc5010e3288615000e010c35886b91996190465a846300de124c10e826100325b9439b86f10e66318401e8c8d197a348460f82c1051e4ddc3c94043800e1ae46064007824e001c0218651092a111c07c4007800e018403e80cf197d01f600c8c9318c61cdc3998d21098e01f41608c21015602b2067c12700c2303c00c8c93000e318c01e847b196e010c647861501f101860b68060815b1bc41478ae280fb1cd439b86f307f247140de4061800e010c093847b00fa033c39a87370de6018460583f91a42131c8e281bd0159033e32886d70daa0ba408b406180c2010c00c8c01000e2fec12e812708f6033c01086510e6a1cac097810d2d8640d429780f103360a0c2f686010ede077c602412f80c2049c23d8c09000e2fec00c8c01089e010c3788bf5015a066c93b8779238e067cb5140ad97f600646008bf5051e1ccc39b82c10de63e043788d25015602b45fb4061824e11ec60483f509d6001c5fd8019180212d426a8bf500c23c7a093c1610085045e3788645068d03e6b5f804280fb010c32886d70daa0652021c07d000e1bc40218ccf18c6120407c8666808705b402140ff84b6592207ec3d1020903ee6328019192a1cdc37887330582308c0828793026612d478f40cf8daa1b6427d85748087010c3788c110cce01f436c8cd924da48ac601407d800e1bc43368c1118ca333c0678116808701f430a800701f6010c22780fd17f6319462f8c63090e012462e81550032316437891cb18ae059462d8369068a310a07ec043089e03ec03e8615003203f46008c11180a30242438069180e0fc4093824f01fe2ff2093c0fd008630442438c0700fa03ec60480191802113c30a812717fa0544b6841279812121c60383f100d23014227861501ff18bc60984f3086e471c00c8c01038a04ba07ec07d01f6010c0b680f9889e185400c8ccf181e324c65b8487007a096c07f8caf00f20fc43b48813234e10dc2798cd10c5e31dc0fb9370808703ec00386f100de03f4021866d199d010e037800700321bcc08b8c01180a3024164806908a6301c21184c709aa12d46058bf509d6010c07c828f038a1ec208bc06f00321cdc37886f30e6611b42308cab1916108c26a82c1183a0a3c30140fd97f6317c2308c6281f701f407d86f12dbd03ee6088ccf088e033e39a87370e561ccc03780cf02b6016c04cc1690df1) (ReplayFast.packedGroup 6 0x252c43c87dd29f22c9a03dc079170e00245ac8b2717da1bdc54f894b10f21f7402494a726f901e65938a9f17da01e456c82150cba56b203cca9f17da19745f6804923fe45b4ad688790262084c3f881bb10365352039c6970d320342033c51100dd018e375887910ee220c42e90d1101a4174887404980922e9c0f48a3c80c3001c2ac404f833a0c62024c04900122c9c011804f0092350418c868d170e2b6402383130189013e00380630e9e01845c4804f073228fc5949163026e47dc3f295a321ba2f42031ca3f03d62fa2030c04f2dae0122027caa315b61a348b1875522962ca402495df00122e22024c04900462fb2024cb5912f62c9c51e813711a9010e3a78606807b00ec01e80ab161a2e7434582130dd64a8a01fc613005e09fc19081d90c86527201ec03b144a1bec01e8ba3161a0c4409e88db0cba2a0a01ec6fb1eba01bc32d871310f21f749a08b0c807700ec19786fb0e1e00f475e803f009250740f6889b113a228c3ee87f10fd620341a38e051d920a0c349804f2d42010ca0d8f130cba050453e404f84ce09ec86485de809300f475e81ed0ba63b241d386fb0052010e38793f508621484055821329724afa01fc6fb2742048434b85d30ca21c3c1a390ab27e900f61d386fb0dd61c4c1e48879110620341ea86ad10b900ee1d3802080531f6c3ee90d1100e3bfc3a240218ca6429200cc65d0ca600644389525218a1fac358916a80333c8c6fd87f90d62228c88740178dee2caca388bdc800f00a401e80070e6a1cdc39586f10de61ccc36c801700f6006493680428033001c00b80290daa1b64b734017800e1b5c01080290076121436a86f100321ccc24686670c9e100c01f87350e6e498c26f82c1020a005c099834501ed00ee014803d0042001c39a87370e561bc4379873300f600ec24194cb00870d1c04c403b80420064378803b00423384014403f8052008400380190de2122c23f8489299600ee1a3803a80531bc4b6e93f5000e00a44cd803d0e6a1cdc3958733013100a6037803d0de200fc01496dd27ea32c42328cc8807f0084037803d0de25b74a65889319721164664403d8de200f401f93f5199d00feb6e803d8042334400c8c93000e00f424686b3198900f60108cd10032324c3588cce8077335464a86b31991008600387330e6e0084110804f044a08046bc4021807605a4010800700321cdc378873318c61e4c93182c08077001c39a87370de601ec39980190e6e00f416080210de2169a010c03b0ba6008434b940b0de2019a01dc03b0de6001c39a8737088500f693180068077001c36a86d900764664024803b007a1bcc01f804300c23314666893117b901863798551198e2f72021c04918761bcc735403f807e010c0b48c3280931bcc0a34043800e1b5436c9260807f001c00c8c93198a32bc24586b9199d00ee01e86f3000e1b5436c806f0b2600ec01f8caf00a240942ba403f8de6164c6628ccd08ce01c201dc03b000d00f639a872b0c0100860108ca10de21bcc34e403b822204d2014c0070de65b22010c0210e6a1cac3034021800e1b5c36a86f1007612342418ca30052001c01d848d1946008417480970a3d00ee378866d0de22c42008c46500dd001e01f800700321bc40218615007a01240088c0118fa31acb7287b9234e1da401d844f27e619b464a403b80321bcc3cb807918b200dc01d91fd029230b2008c6f1009200f40218615007e001c00c87370e66004411091fd05060b3400e81f500c25b940398c75058e5b3c8f191a70faa1da417e83d100c6113c9f9866d199101ce00c96e50e661cdc11082cd03ea007414191fd0c2a1cd439586f30d7201cc03e83d1012201e401d814918561be406f87110c5a30d2048c7690ee2469c3ec96cf05fa0b14634407d80e61bc439980190e6e088416681f5003a47f430a80630ed2469cb67836d000101ce378844f0cda3d1a031c6f300f200ec0a48d1280c300f439980190e6e004411082cd03ea0af437880490086185401f8007181a2ff435c86b32d9e304460987bb0cda18b440e844f00f9012601e8043007e001c00c87370de21ccc0248221057a01840318c0d17fa300c5ff809f182219b422786150de20da41978bc70f7620743598c130c5a01f2031c6f304aa24ec0b38c2a80c3006401f80491802324c00c86f302d624ec616403d803200f4100822500b201846008c2d02d6324a030c061007a0804112805900ba08841419227008600fc00386f100c6098412a8c75182e31bc6158c7903424f24638816b0d6618b46684063800e00f491380610402089402e82210506010c01f86f1181a2ff45fa8c07013e01ca030c03d244e001c100822500ba016401b82210506010c01f86f100c2018c6068bf5180e1ae4039c6b30342304460993c90c5a3022031c7330e6a137c3798063183e32b461c8ddd089e068c07a40638c2a1ae43598063196231bc65987110c5a32aa031c61505a21da43b588130eee07340d08c23184a18b460e4061803232446008c19191201cc168403d808600fc00c8011007a035464a403d8032004462c803f18d607dc600803d000e5b9464886f10092010c30a866d089e1e5c3b491a7046a5b4c316888b19150046378803f0092010c30a800700321cdc399806100c630345fe86b90d665b446088c130f7619b4008862d103a)) (q (ReplayFast.packedGroup 6 0x38c13d80950386564405a8281220e017c6ca83d9056505ee57189f302f5060e599938107a201f40bc92cf15c62d8c3c08aaa82f32ec403e8bb115c62ccc0048b9302f22aaa0bec313224205ce09d802d17c9059e4f98753166502ce0f88bf0813b2ec4006851b23ba0a445714073813a2ec405d869502ce09ec51d807305da02cc599409d813a1cb4003809d0e5a560c02092cf1762060c0c3816f2702172c57181c905ee0e8442e886b074e2d8c1c8867329ce2f94303863b0a1605f20b0d2cf013a2ec40b08b63107a2cca0b0cbb10e5a4e0418d9647074207240038ae2813b560c02083970b96040c5d8809d02c20e841d3838b06362d8a04ec5cb02062ec45ec958300824b3c9c0816f030e060c0b98be50a6e06342ce8e550936027457181c905ee0e841d3874116c647a41c884bb04ce437a04ec18704f602743ac86830502182cb3e418d908a02945994173939246f47c181311666087ca9894e716c505862e5810317624e040e48ae30b2a0e5c456827b16da44b41c6910106360c8c6c3815911c902963778888810708bc5f292ed01062e4c38b8b328107020c2f681730149026e98e8b92810708bc0c9943113e606345c98ae30ba617b458790c309362f64041809b02c204c498e8b3283272f642f6869d286225820c6c5ed0ba63eec58741738bda1a742ea8be528624bb40b98bd90d22350a0b9c513026a2cca071c18b0b8a09ec2ab8d690f52038c5d4400b804e002c020402797ca07ac0138a4882d70f442ca819b00ea2e4c1ca869504f600fc03981671e6e02ce13d869513920f54a8388070d961bfca4f87dd064e2d8c05983f304260c6c90986ab1e31040655593810202201c8fc83d10b2a066c03a81671725040625a92cf10b900c6555803127020f44082810102cf0e841d3921316c504068fc880d2b4604645ec4031972600c41e88e6723f100c64e48805101a4344ad28bf30c16078425684b1259e00c45f2853f1bca2d8c7c1810082cb146c967407580822ec41d28a4902ea01d45f28b33027a1e520b0c5c51eee06f41ce8104801b0034b06415d872a53746b140b387e6484c51d80b30781056e34a85c901a505563d380230cd9054654b8040829f1bbcacc41439a6a165c6cf41418f5a12440374015802a2052029d0e123ee084c02941358b0a04ec48f4007800e06b208ac007022904be003883680cb001c03240f3800e03ca007c007001d00e60038038825b001c954412b800e47ca093c0072341049600386308243001c89a411f800e341a08dc007214101b6003806c822f001c5454111800e0932083c00721d1040e0038dda8203001c67440ff800e3c9a07dc0072d7103e600395c081ef001c1bf40f5800e5a02078c007044d039e003965481bf001c8d240d5800e385a069c007225503460039174819f001c10740cb800e0fea062c007223d02b600386e8814b43b402040a182762284a2840978d66363a03cd1ff10ee1f9c43c87dd216d007e00f806f00f2025c5a48b0d007a02845d5858d005a4eec9e740a1803e025c586807900de2d2432d9006812f025c00f80e8812f007c03c8097007a282c387807525c1025e0168079803e01bc2c9807915e6007c037859300f22c34037859320f20e9c0314079a0f221dc3f388790fba53345aa90b71745007e037801f00f2025c2c9907910f24d5c06081c0812f01bc2c98097003e41e443c8dab0fba1bac42e80070b8e1d3c3448ddb292a24e482c409780f201bca45809709a62ad204bc06f003e01e404b80412916028483c888110aa21dc3f390d110f2211c37d83112cf602b406285d525860292062c7dd29721fc456e8b8b1e560a2ca6a40ad80de007c03c80970082522c05080ad09a62b72056c36f06221bec83c88770fce59ec440885521a221e442380a58baa58c4893853326d60ecc1d885f70a2e04a408f8827235a35c4859859d0a76127a050d07910f21f748fb89bb00822d7459e950d0baa0e4c368830f2235025e03c801f00de39a4a45907910f21f7404b91f713762d7459e80a103d6282a050d0ed256e1bd204bce69291641e443c87f110f621dc2e080790262029404b839b036e05bc0c586eb014202b46f284a316a102b62518b7c814b04c4734948b20f221e445d8363003e39a4a4588bb0fba01fc052887720f102960cc8de520b1028655a91f11575025e29f85c1015648cc2b24091a676010203cc0790e1e522c9fa866d032501e6003959300f101f6003959280f3001c3a7839900de1a4c44b92a91472172402086f700f228dc8578a2e80f3001c3a783992552046c1098897003e1c3c037807916aa4fd498640798b0e52a200fca670e1e19b403786610e1e0da400f8a4e809311440374041808201e40118ba680832c9c03e804106220e9c73d8a9e8083025c0488049005a010403ec07d16b1027e0578d1c8133163c0374091812e032a020c1f1074e269c5ee947702761f6c3ee804121a2201ca37941d07aa0b540e384f5020604b203ec09100fa025e56c80792d120122048c1f117cd01f63468049153e08544048b8700f70e5c18d821505e61bbc186407980f62a7c5ac8bed1e4a220c43b90d116b201e45d38e5f031e2c9a03dc07900f62fb40f78883101a2e9c54f82f907aa0e8490983a5170d01ee082807980f22e1c03d800916b22b6454f8bed0dee) (q (ReplayFast.packedGroup 6 0x1c242a280ad088e3ea42bf4045809e012c01c801f07321a4c305870f0082070c02e8709088e3c0cb5d86510d2e1a8c86c940b0742174c2ea96610e9e0114b17868480bb182cb4282450d4a02fa027c0391c3e006402786970cba0f22027c7090c1600e405f9685003e111c32740398072020c02e804f063600e418781ef10f21fc43ee887b0c1601c418c8bcf064e0ca41098131009602ac1ce807f04ce0de40b7863280e31bac206875480a72c343f98b008073013c02e860b03ba0274038806f02b6172418f86e70e16014c05d839d061600e40de40718d2202e403a8ba080a707bc027831b00e2017404e815b01422e8c5908053146d02866a08587035d0276027831b00ba01c4348830f03de21e43ee870f020a046c18c80a303f20ca494b813d270d01c602e85c90c160774027831f063a1b9c1e7405d809e0c7c18e831b03de21dc8688879108e1f7443d860b0dd601740ee869100e206949448d31095a01043aa8cff05e2028c0e085cd084251e2038c05d009e0274023806f063e0c6c3738d410e1e2edc050819700e214549c1804081431c3c33680f10ba21d443488d4100321e8c8338dc30676035405b409d9a823d7473581ae80bb020c349804f063e0c7418d86e703de21e43ee870b0c16075c0d3809d0096084c01c822500ba015473f80a521c22e042c180a0814b2c841788f7700810276027831b03de21e40d386930e1e1bac3a8885d1b52067204dc0ad14f61d64af783950eb209ec07f408d8c16077406d80eb04ea4752027c60b1232013a044d3530659020e38781330209018e7ae801e80a722fc5c0403ba3fe21e43f887dd2b5a014c9ec40318b0641e443c88471076210a00cc01914e600c403180ab04261bac01d8a668033006400480888033018c4ef801903da2a0a031c06301120e5c0188083008217140c59535287a02341d08a83071a06e4913804a811b020c020806320f221dc8688089287a50741d08b8d14e5020e0319079110221540188a930032175473740638b220062018c08320f221ec8ce808320f2020c441880d00622a0c044932b0466018c5394083803216342c1808300dd00c643b90d111da022400c932b023200c488b8040811300645338a7d01122a642c194b328be4d5c4ef8131011a0a1c995408d811213fc00c408994ce29f4044808d10f21f744cb408d9a320062044ca6714fa0c4c00c8ed913bd01e62e980299a92010200cc0290032299c55289df00f202240048a7c811307bc43c87dd2c6a47dc8478a9880f300a44ef8a67003207bc4418a8300f24f4453e407995060064387810500c707bc9ea8062805300640f7887b0e1e1bac53380291506041403c9239152501e60f78883101a21e43f887dd00a602ec53e8073947645a49094029954a1d3c03e8073026500660148019154a299c0ad804b04261bac539803b9526167ca5c40298032007c5338a7302663d748658a9880331c3c5338a73020a0c44541803b0df60a0c1ce8079074e1dec01480190c160c9c53e821304f601fa041cf5d153101fe34982b90aaa0afa03ac5210b9212ac26c407387361744090406d96c22cc40c78bae80bf3f344f54027882201ba006d20f0379002e013805f0b9600345d8800b172605e45b183ad16660e6c8ac889b12d2009c006805f07562ec202fcb3300162e4c524813723ee452c02f86ef0ea9017e013808d1665009e0058b931666009c02f800b0135017e599800b17264bb43a94027949204dc052400b804e002c04e8236804f009c524805f03d62fc202fcb33004e292409b800d17620234a98800916c5009e599800d1762009c03e817925da2d8caa8831117ca556c8de4027966600345d88bf1004e4bb4004808316c6173caaf9530804f2fc45998041001a2ec4016802717ca1a745ec81350276166c25c805e80633a8c13d86930d064b2c7e4400d96660f440828031001a01fa018c03100820034524816b02022f62006c00d07a202cc07e80731c3a0582006c0b307a2399c5c986ef001a172c0368b93001a0f44733816517260f44733808915c50036377803100820f44524807527a205d45718729001a0a44a1540a5816a4c7204ec0310efa2ec2018c031001601fe5f881ed1491002e2e2800b17624e04599807f013a2e4c733806c813b002c5d89583016502261898e7b155501fe2a28b33001601fc4f987d72cf22e4c733816f013901fe599800b176217141ce80b32b062e4c26e92ce80db0c4c8798951014a1ca48ed87e506e63f44142839d15c5002e005839b0e9e01b40c1800b80fe022403e800b01372e4c59980b502f9002e05d807d17e2466c0054089a59e2ccc4e4802d17ca04ec071809a80ff0e6c5f885c51392020c29f807f1726062c5b381b725ba022203fcbf10106272403f8166811b2924344808d0b8e034c0a68b93020607a45d8414d808204dc8fb81750fc607a43cf814d1761034e482808d949204dc3448be5011a16fc0b98b9323ee1f6c3f191db0f3e4eb40f4816f17623aec79680d3051a2b8a0b9d2ed02324b3a046ca49008202345c992ed259e18240b58bb0811b2f94524813703d218f45d8808d0e9e166496740b597e208bc96792ed17260c4c5f880bb02e600b45f2869d127e4cd499c804080bf2ccc004805f16c639e4524405f95562ccc1c989c900122d8c0bd937d0d26) (ReplayFast.packedGroup 6 0x17340358f31013a0d940639185112a1cb407d8669263e189c0928635009a2dec01683c7060a430453490431f62026458b409d80361d2c063409b9b62165c6de40318e0a008c00d803112021cbc8c9847d014d0256011801b06ca20c202dc8cb19b6014c591404782124c74101401b8036171c00480230b9e472200dc047236200248c980230036016c49b891712ee46dc4768e612002259a02dc53d236200248c9801b00b604fc04a813f00b61c34023853d0586087c9688405082e045c39693da812b087ca6b4035805e00cc309803481270bdc1864035806a09fc84f86850a062dfa048c093246902366e388d31a7d0226227843480df1434037408388b201ba03fc45700dd01f622e806e80f31184037407788d201ba03ac47500dd01c6236806e80db01dc037406388ce01ba02fc46f00dd017628a806e80ab114c037405388e601ba027c58100dd012e32f806e808b16542f540438b2a45ea020c4ad008100fe0c58040807b1714020403b8b7e010201cc5450081006e02d801a8063008c97340299162027a010c5d30051007e9ac8b0480332cac5c58b1712a1005e31a90c080170ea41d085372c8e05bc31d8e550b461d041e986bf0252209c917886e801300240054013870a520a006c5c902410026009801f002e00c40068017003219748ff887721a221ec00486eb00e248e45eb95a5173900361ce85d101760c2c010800c8063005c00c865d23fe21dc868887f0ec2007c004801300fa00c401e803b172200e45c5403d802e2cac59880398d32519c89380788063004c00f807d003219740048017006200f401d8038807b2cac57d8b308063007c004801316fa00ec58d40218d26184c5318279040a117a00fc01300321c3c00f80210cba1a3408280830d22018c08d83348043007c004801700324da4570401f81061a44004801f03de21e46a080130e1e1bac082811b10ba028c68f91152492070200fc70f020a07bc43c87dd1a82002400981330d223d74488811b00de0bbc0d2858d0121002600f8013002e1c3c00480210cce00c401e83052486440c1108013072e00640258211020e17447ae939d07c20f7421e9389136100f600b8013001200c438786670042006411083691ad500c6b428249233e477a010c27b0d26004c0cd801700321c3c1a386671222038c8ff887f0f7e00849be803121c60a0404a4031842609ec14182ed05fe0aac131826506a60f640da901080431c3c00b834723fe21dc86888830cce1a4c0048013072e02a400c836700da34cc34c8b4920d659f457f400980121a4c34880828013005c0098021072e233c18d80090aae09ec04f80af225a537451d81870079007e0098397002e007c00488cf00621a4c2ab827b013e02bca6e91fd147600f6948967d247e4a2c337913b25fd00c600f8021801203a2009c0210086005c00c8031229200fc009803d16922d84022865922da21e444188db167a1f744068dd6808b005c00c81e516c1004e0218031003e004c01f8021002e1c3c1a388d51186282c5aa868b03f6056c5a8403f808600c400f801326a500c6021802103de011c43c87dd006202ac10980888063010c0238d41002e1c3c3339353028e010c3878efd1daa39ac0ad836c8043005c598803103de220c406887721a221ec02180190dd64e8c01085d30742484c02992391636056c59580298baa00a2018c0310156084c0218693002e00645988af323fa00fc99082ed160228ec13d94b100aa461c84f40318086005c00c803116622bcc08c9321160100c6021804113fe007c5798f5d007a2c840ad80311655010e00b801900862ac4a938b308087020c07480190cba47fc43c87dd008608549c38045003e2ad47ae93a9252d011600c82150cba002455d813722d9010e00c865d002e56b498680432a4e2ad40048aba80872d840048b9080732e2c01c8b90807f1964118921703c900e657d8b7c802f00e400b8082807300e400f80170e1e00fc29085c90086041201fc03f0d22005c3848039003e111c47a86971eba0064022804f0b063b24b3083c8809f58f45694045807e1a4400b87090072007c22388f50d2e41e443b90d116de42742e996611a92449c020403f802e1c3c082804f008a00fa027c60b03ba036c075827d23a9011601c801f0d2201141c9860b094a12b46aa86430b86453c908870901ed00fe01f8039003e1a440228f5d1cd600e400f8415088e1c2430581dd002e006483c887721a219740278b5d165620cc56e404f8082511489383a10d2e2a840c0403f8072007c7ae8691008a0e4c00b860b00321c3c375803f048a017c78196bb0ca21fb2022c5c90205005e02293a70d2e09ec305875914f60e543498039003e1c240098447002e026c8aa8b4b022a1944176819d2a05005e30580450eb20e541508039003e12ac00b80b902b62dec4d64017808a09ec150870f002e03c405d90e30ea20f746ca4017808a0464020860b0072007c00993a70d2e0e5401f805d1e061944a0585d5002d01163878039003e013c03f869700321974022815b23fe21dc86880752cc2502c89385d3008212b48a7407f8c163a9a03ac0190cba47fc43b90d10dee00e400f84470e120114046860b0e8a436434b8a63048901160278045009600e400f860b0e1e1c242a28447018a02b402e8b4b2d76194434b95c70c16)))) (q (q (ReplayFast.packedGroup 6 0xce0198d8500e24122019c05500f2360a017c01100a6020c6c191bb1b09008e05380531ae90076011801d0cd100ae053805f00ba0612014c05301063612011c01d0066069c0a2401d80521a4401780290e7600cc015801d00462dec13f8388804700cc00e8427005e0474014872d01d21ce401181410a52180401a80a30dce09042b596bc806b00cc00e8427004600bc05080df02f1008e011802f023a00a439680e9035a18d4373856d2d7a028a017c11d00521cb4074816106820074017801b02921d22014c029012200d408681130482027a01ac0230036250c048810d022600a4120801d006600ac5d0802f1a22047406c85ab2d7a02b409a856b008e052401c94eb014200d403180b1036601d429481870c0208ac8169387008604541d289d4806b00cc015801d014a088401a40b181221494015802f003a344408e803300522e8405682410b565af4023856b0072006c0a48023026a250c086811301b2018c0d98075030e0484115902d270e010c063409f82c6084451d8220812300a400e802f0036250c0a081490e92011e2b680de80332d1c00c40439a9a2dcc03c80551a9500d63178210805300bc01180d902b200a4051813e805304d41114023805600bc00e8d11023a037406c80db006604e409b872d0e5e1cc4099802901be034405680cf018a192c3238b7b1f3a02fc00d8023006a15dc3a4804511e204c402081b90a52024408292b7008d00d609980d926f613b4086810b0162041447781aa8047006c0b080d901b600bc00e81910296068c9da80fb11de0654011809f01860412014c11d026e1cc409c8029006a010c1c1856d0dbe07641ed4043814604e201ac0d9081100a608e802b005e00746888029026e04cc398801b007200d4294810d029242ea01ac0d9005e010c08e81370e621cb4015801d006a02c48b98123217500a637381370e621cbc0db81b9021a02c409381410ad22c2c0148038804701740118b2b01ee5344538416b833e013c0b541ad81be028a0d4cddd035639448148fef277e3efa0d3c01b1285041608281a7212e41c40b5804f2cc1069e0828179210201c46cb41a58232009c08b4023804654ea0d1c0231ac506260118abc82bb008c0ae400983120022009c0230025032606480088343008c47c419f8f2200220cec5ad0011066e01193b28333008c91f4197912a00220cac02314d1064e01191b8831f008c556418d80464d820c5c3570011061e011839e8307008c185418180461d9a0bec023239105ee011921a82f3008c70f417580462cfa0b9c02327f105be01193ba82d7008c59c4169804659f20b3d689001105968d1800882c7008caec4161804656220add57d001105468678008829b008c53f4143a8b2002209fd315001104e63e48008826f1c8400441358e3e0022099c74b001104a63838008824b1c14004411d8e06002208dc023150504660118ba2822f008c5ce41158046275a084c0231449041601183c68207008c5d541018046298207fc023175d03f6331800881f7008c18240f780462a02074c7250011038e0118abe81c3008c52840d780462b0206ac02314ed034e4328008819b034407040c7804625e205fc3f7003610a205cc0231c09028e0118364807b00f40514005800a28da059c02326c202ca01fc31b2c8e05bc98d803e816b161459040b38046002459580af017202d4532808b01662744b44830514960bdc81b40b5817201b4590808b1b7602cc05a89fe8173002411c8a670012008c0a3874b219e02bc17c935316623b1434c967d1df102deb388008816b00242e5874b271502ce0cd8139028e3bca057c023161902a60118e910151014659690bb00a23e444a1873b16ea231a055c01b24810266045809917b9029e0538d8902da4182053d06102c605a47978ecf023a006cb3f40a596f609dc57e409d97ba2cac0c2808b2669012e025868b013901ae0368d0c800b008c54c806b16aa00141d08e5324262c845699353055d0016011800926922c845d182f923f2203460a81c92b461a245698bcb000a07cc0f68bdc80d7008c5d183a72b5647e44058761014a01ac5ee40a5804600245d183a723f2201c3f8880d0e960294590934910664bccad18ad3170201845e5406b8012008c5d183a701ae2f8c30582f90e0a17540108039179602b4361830f00d6012a052c1510011028e002812c801b0014006409b80460e845d18a79242629ba046d419001101fe9da8e8e80eb279c391807f19b5018e02185492891017e680807d1d9500b602e88568047008c0044029805200b4031807500be026c69d4075a122165c7ba406380ea018c0a1402d805a01d40318da4805b36f402f90988053023445b80770059002e00480231756002c5c5931d074a2f5428d8b4680172eac37689b3063600a45a38add10e6222489081c90ec2434442286cb0742002c039c03f2c8d00a618d8bab0dda00a43948dc1101a3572014cbab17aa02ec0148073042652fa050c0a10146364c03890768147015403f8d98814341cc6c8807920d9027e73e8e15139d02760339428812b1bbc02e80cc8103362c827807f20ad01aea5d92eb24d9013611890c480630b340ff91648037006c004402d9f0a42fc2cb90b080370254382801b00622404026802d0101013600d91930e5e031a016c01b0e0a240401880230a7a) (q (ReplayFast.packedGroup 6 0x28400c8001000e006c00c800105f63704006932e803302dc00d8019005204ec08c81f1030900a605b80288063297c080402f94ce2cc49cf80ae8057006c58e4019803204940b28b2b03e200640574029831a2caa00cc0b70031009618d8073107200fa010c01b0232161448f8513022d006600d8019023200942c2817101824c2c42c889b291e00840c040258032040a011c395063604cc008827b225a04b48fe94a12065007e0368d7c803b006c54c4019803602dc0f88bdd001e002c0be4017a9be2d1c6e040139a8a498c1148271090a38447d58fa508263e9a008c69304f60572000c1350001003e05180008007051c1419353000603ec17b81e904424e1c74640038236051c9a980af0506085407d822101723a32000c13f0e5a1cc40008011001e5a1400180310332486410440038002003cb428197011a006c07d8013002e000c0278019003e007405e818900aa406a00fc6350cd100769ac8043005200d200cc403109e179c0194003800203ec0079685000638ac8af95d68007065c000800f1bce41a4b42813f0e5a000c34c96a101ad000e07d8001203e065c0078de720d2005c37686ad05f21a6452580031499005e00d808d01f6046400b89f514aa407a00bc01b011a2f7400980fb032e194402e868d029a027a009c13f001e0004092809101ce1cb4b4281971bce1b8c340400f800204fc3968125002e004c048800f0dc608f2009c0130cd2065a009c0190026000409f87310e5e1cb40cb808d003618bc3148241003a029c277852900be010c98f8351069e378408f812b2aba4d4c769401d81f62a14041905b0d66406a00cc017000204fc398872d032e007407e801902e6100c00f401da60602a200cc13f0e5a1cc49a280130022000400c8199004a079a00cc0130086006c09f872d2482108c079808d160a2de469384d50055005e000813f0e621cb416d82e1002e00c400c40178026078c06d8017027d006609f800104861cb411e801328ca1b8c09f873100020b8404681e3069e0ba416d824301de036c079872f0036049411080190282032cadf80cd00ae02f40de89e500fd0066008808d008a14bc02080748027000409f87310e5a02340cb81250c6a4c24031801306a215bc1a7856d022241941c48065001e029c16d80310bea0062009c001032e072c11140118002065c07580130022007431a81cb006e062a00ec01100260494aed9346802303640758001032e023400d80110495004e06c80eb0002065c04681250036055c07a8011848a03f431a8943144602140244001827e004c06c80010022005e430926309da0072008c01301da03ac00880910d4e00040cb84852bb604fc396872f011a13bc0c98017095239cc05387310afa039497d85f5033d004600980d9032e00041af813f0e5a1cbc04684ef002201f49ac8a868003004c0c98197011a000407e8a23014e008c0234001807200bc0004039802604fc398872f0446023400d81d502a6553c063403783b6088a017c01301da03ac3538193027e1cc4397872d003643040e882210d32298c166822504f601640178d5f03b6186a017c19301d611c40ba81570315005eaed815727950046009819301da036409f872d011a288c03880a7002e4d64043801124d62c1200bc017005d004e009813f0e621cbc00d926327120076046817c802700dc00980a52182084caf6801d0122065c046801b00a600e435d8bdc8073006c2c2811917c60be401c4053816a2caa01bc013014a4304af6813f0e6200dc397808d0036014c5ea85850361014e0be80bb2c2500de00d801d2692024400981970ca20884860932b005b21744358aa90d3202e435e401d802600b401b8047003a065c328801b26920884860932b01724a9a00ec047014e04fc398872f0e5a023402184f90a62043400e8b05044a42a40be40438066020201bc013027e1cb49ac802d002234ac58240118442006c046813f0e5a065c39784ef014e019c9ac8a87040619a430a81a902ee086c0088fb2805b58b4046801b002649048608023027e1cb403e80a709aa2c140008037203e3edc72281a1277e008401640378036023404c4023832e142c021803700a600a4011817f012d00de82b817f1509004e009808d00f2063c053813f00ee011c00d84231f2203ec0ac89a50c35004e01b808d00f2063c053813f00ee011c00d84231f22490407d872d024a0574a0695bf134a1154009805d00b6290201bc08d00f2063c053813f00ee011c00d840b024a05ec01b8359061e017404e4037808e006c21184b52482049405580f9032a10a402e806f208600dc6c040ab827e006c7ea816b2a5101de0cc807680f302440b480a500f21a6483482ed032e023400d80ab0232161408140ab800208c40468125273e0e841d2803916ba50345c540398d32194405593a30ba617542f78039014e12040a140ab913e1d842fa86c0814b0234050c11b03e22a9203cc09101fe02340f88bee80ab020c02a8079014e40648be8d74813f320c953409181fa04e200bc139008e00a4055801680fb06ac29480a680ef043c1f59359033501d634186870e5a1b740744071abda49ac0bb4063a612379c0af82e90252082c22f872d01d1017e092912f221215f201bc0370b61011e023801100a6360a023d04f00ee362a021c08300fa362a01ad035014d) (ReplayFast.packedGroup 5 0x1ac0a3893b01e205bc6a840038012000c005801f000203c400d8001023204ec003803d0042040a007c01b034a108c771400b8036002408c801f0212004430a86ef003200b4328800b0b0a040c0ad8117030223f44fe85191a9e22243678219081e0052005c01b001218540168119003e042409e817d02e2056c0c04009803e000c00780090026006c047813b002e161400540178d32030444d92f907420e940f892131715004e0be8009801e07a4008800302ce4e7c1d083a524262862001c01b0012000c00489eb03d2038a004c01f001a007c01586ef00124c4c55a4009806200a434c8615003e00cc1d083a5005a02e409d80190ca203ec110801f0026085455d8025002e0024344814e80273eb40b6801280671a6437e84c10e8a226c44e87dd10be04ec194832d0d9e0974a2d403180521a6400f80e302de04ec00c8651124d00ae34c801f062208c4b21920301c500a600d8699003e0464008802906220e9c0264029800200a432880d28053006c01581190d32007c3778029005e4c9455c402f8002041a015c01b14620462014c01f005600a400d8ac88057006c94b40298036046434c86fd28c62b4c5aa807b1701008e00d8bca8003000400c40158dfa005437783170a721b4a00ac89b10c61a643a1861f0c4213c4034822d002a022200fc0110046007c00e8b30803f007c87b801b005e006c5908019000200a4015401f80362c8400c80010052007c018802b8c0e398c01d8bcf00564c42018c01b003e00be595805d0165007e00c8029015e0be4000801f01f605540f480f113fd008e00d80af0cae06345958615269200bca129313074a2bcc0118ab0805b19a400c4029803600a400c934915622c8404580fd26262cc2014c019003602bc3288001164200a4045805301fa00bc1d2802380462c02014caf300361bfc05783a716420be40178151009e2cac0148b011bf6541c13389dc805302bc0308d29179e1fea00ec0fd00310046533800d80360034008801d005a4cac0148a98805b006c9958a990696056c58b401d803600442478019003a03f452980190ca200b2008c0110062007600e813b01164cbc0b840298276022c0b840118036003c00c803301fa0cbc247801102762a6c04d957a80230034109800f0022006401980010052001c98e80d503e22e2a018c00d042600c2014c029023500ce0068213265e00c608d8183005307a44ef400d80362a6400686ed001e00cc0148a530d76292c00d8003039200c41cb831b012500ce08080e102761a346e04029803200340148a4b02764cac6e0402980361bb432880030d1a0bdc2e8819d03e21aec595400d94ce))) (q (ReplayFast.packedGroup 3 0x4852005c005003e001c3778019001a194400a801300960254011800f0015005600285cb002e1a3400a800a802f00642e58007003e003417c86510dde0672000c00100790056000812e8027006c5ee400f800203c2005c01b15a5002600d8be2800b006c005801f000a4d4c0048a2f004e1a2c24e400b80360064008800705f20024005800f0d2a4d4c0a3817d019201aa007c0fb04424e1c7d6400b8036022c002400983d2001e00d800301fe046400f813b003203f4008808b00da001c00781a508464cf46d140078036000400180ff01fa0044003933d26b243dc0288e6302f9001e00d800100da0464045801f0276) (q (ReplayFast.packedGroup 1 0xc5f781f1000d0006000800b0276007a000c0110016001400f80070dde0be402582af001a003c0b3800117a6013c02e891e801b2b340178abb1132) (ReplayFast.packedGroup 0 0x38001003a000c008801f000a002409d81e9055e291c0b38ae0800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35538 : (runProg 6 (evenMask 217) (s35538,get4 s35538 0) p35538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h50 h56 h63 h64 h76 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,Z7634,(R u1 Z3 1)⟩,⟨(R u65 Z843 65),(R Z4947 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5986,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6925,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3863,(R Z7787 u108 108),(R Z190 u84 84)⟩,⟨Z1070,(R Z5120 u84 84),Z1070,Z1070⟩,⟨Z1850,Z6486,Z1850,Z1850⟩,⟨(R (R u117 Z2767 117) u125 125),Z7061,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4208,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,(R (R (R Z5334 u50 50) u90 90) u114 114),Z1222,Z1222⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),Z7176,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z626,Z4487,Z626,Z626⟩,⟨Z1484,(R (R Z5545 u50 50) u114 114),Z1484,Z1484⟩,⟨Z2253,(R Z6839 u28 28),Z2253,Z2253⟩,⟨Z3382,Z7386,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7695 u28 28),(R u65 Z24 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4983,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1756,(R Z6086 u108 108),Z1756,Z1756⟩,⟨Z2635,(R Z6961 u28 28),Z2635,Z2635⟩⟩,⟨⟨Z268,Z3885,Z7815,Z268⟩,⟨Z1107,(R Z5167 u84 84),Z1107,Z1107⟩,⟨(R Z1895 u53 53),(R (R Z6554 u28 28) u108 108),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u63 Z2842 63),Z7095,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4260 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5376 u50 50) u90 90) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6756,Z2067,Z2067⟩,⟨(R Z3118 u108 108),Z7227,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z657,(R (R Z4568 u50 50) u114 114),Z657,Z657⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),Z6858,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3458,(R Z7512 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R Z7736 u28 28),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5036 u50 50) u114 114),Z958,Z958⟩,⟨(R u107 Z1793 107),Z6166,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2658,(R Z6995 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z296,Z4079,(R Z7849 u108 108),Z296⟩,⟨Z1128,Z5242,Z1128,Z1128⟩,⟨Z1937,Z6666,Z1937,Z1937⟩,⟨(R (R u56 Z2903 56) u64 64),Z7120,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z484,Z4331,Z484,Z484⟩,⟨Z1373,Z5429,Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6793,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3231 63),Z7275,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4675 u50 50) u114 114),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1590,Z5691,Z1590,Z1590⟩,⟨(R u126 Z2380 126),Z6877,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R Z7542 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3784,(R (R Z7759 u28 28) u108 108),Z88⟩,⟨Z989,(R (R Z5075 u84 84) u90 90),Z989,Z989⟩,⟨Z1827,Z6382,Z1827,Z1827⟩,⟨Z2686,Z7037,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),(R Z4159 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z5298 u50 50) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z6719,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7147,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4392,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1393,(R (R Z5494 u50 50) u114 114),Z1393,Z1393⟩,⟨(R Z2185 u108 108),Z6813,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3335,(R Z7339 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z754 u80 80),(R Z4916 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1650,Z5772,Z1650,Z1650⟩,⟨Z2431,(R Z6897 u108 108),Z2431,Z2431⟩,⟨Z3568,(R Z7592 u28 28),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7646 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,⟨Z2507,Z6929,Z2507,Z2507⟩⟩,⟨⟨Z194,Z3873,Z7798,Z194⟩,⟨Z1082,(R (R (R Z5132 u50 50) u84 84) u114 114),Z1082,Z1082⟩,⟨Z1857,Z6502,Z1857,Z1857⟩,⟨Z2772,Z7082,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z361 71),Z4216,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u120 120),(R Z5342 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2023 71),Z6742,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7202,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z632,(R (R Z4492 u50 50) u114 114),Z632,Z632⟩,⟨(R Z1495 u125 125),Z5564,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u12 Z2257 12),(R Z6843 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3388,Z7490,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7707,(R u65 Z28 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z4996 u50 50) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1762 u114 114),Z6114,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2643,(R Z6972 u28 28),Z2643,Z2643⟩⟩,⟨⟨Z284,Z4054,Z7825,Z284⟩,⟨Z1112,(R (R (R Z5178 u50 50) u84 84) u114 114),Z1112,Z1112⟩,⟨Z1902,Z6594,Z1902,Z1902⟩,⟨(R u56 Z2879 56),Z7099,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2077 u120 120),(R Z6760 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7242,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z684,Z4623,Z684,Z684⟩,⟨(R u63 Z1562 63),Z5630,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2328,Z6863,Z2328,Z2328⟩,⟨Z3473,Z7516,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R Z7741 u28 28),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z5045 u50 50) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1802 107),(R Z6194 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2662,(R Z6999 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z308 7),Z4091,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),Z5258,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1954,Z6682,Z1954,Z1954⟩,⟨(R u57 Z2940 57),(R Z7128 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4343,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1377,(R (R Z5437 u50 50) u114 114),Z1377,Z1377⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6797,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7282,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4688 u50 50) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),Z5710,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 Z2388 126),Z6884,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z7563 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R (R Z7765 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5088 u84 84),Z1044,Z1044⟩,⟨Z1831,Z6402,Z1831,Z1831⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7042,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4166 u50 50) u84 84) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5315 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z6723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7158,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u16 (R u12 Z559 12) 16),Z4404,(R u16 (R u12 Z559 12) 16),(R u16 (R u12 Z559 12) 16)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5514,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2226 107),Z6818,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z7349 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),Z4927,(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨(R Z1656 u80 80),Z5821,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u107 Z2440 107),Z6903,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,(R Z7596 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z7650 u28 28),(R u1 Z15 1)⟩,⟨Z859,Z4968,Z859,Z859⟩,⟨Z1723,Z6022,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6948,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3877,Z7803,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1089,(R Z5141 u84 84),Z1089,Z1089⟩,⟨(R Z1866 u108 108),Z6514,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7086,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4228,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5350 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2042 56),Z6746,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3092 u64 64),Z7209,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z646,Z4527,Z646,Z646⟩,⟨(R Z1499 u125 125),(R (R Z5572 u50 50) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u12 Z2261 12),Z6848,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3441,(R Z7497 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,Z7717,(R u65 Z32 65)⟩,⟨Z926,Z5010,Z926,Z926⟩,⟨Z1766,Z6134,Z1766,Z1766⟩,⟨Z2647,(R Z6978 u108 108),Z2647,Z2647⟩⟩,⟨⟨Z288,(R Z4060 u90 90),Z7835,Z288⟩,⟨Z1118,(R (R (R Z5202 u50 50) u90 90) u114 114),Z1118,Z1118⟩,⟨(R u117 Z1914 117),Z6622,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2885 56),(R Z7103 u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z440,(R Z4284 u90 90),Z440,Z440⟩,⟨Z1358,(R (R (R Z5403 u50 50) u90 90) u114 114),Z1358,Z1358⟩,⟨(R Z2081 u120 120),Z6766,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z696,Z4644,Z696,Z696⟩,⟨(R u63 Z1571 63),(R (R Z5641 u50 50) u114 114),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2336,Z6869,Z2336,Z2336⟩,⟨Z3498,(R Z7522 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R Z7746 u28 28),(R u65 Z65 65)⟩,⟨Z973,(R Z5060 u84 84),Z973,Z973⟩,⟨Z1819,Z6245,Z1819,Z1819⟩,⟨Z2666,Z7011,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),Z4114,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1961,(R Z6698 u108 108),Z1961,Z1961⟩,⟨(R u57 Z2947 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4348 u50 50) u114 114),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1384,(R (R Z5458 u50 50) u114 114),Z1384,Z1384⟩,⟨Z2151,(R Z6802 u108 108),Z2151,Z2151⟩,⟨(R (R Z3315 u120 120) u127 127),Z7309,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4905 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z6889,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,Z7771,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5095 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1835,Z6422,Z1835,Z1835⟩,⟨(R u117 Z2749 117),(R Z7049 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4182 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1191 56),(R Z5320 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1995 7),(R Z6727 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7162,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z602,Z4439,Z602,Z602⟩,⟨Z1461,Z5521,Z1461,Z1461⟩,⟨(R u107 Z2234 107),Z6823,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,Z7364,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),(R Z4938 u90 90),(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R u1 Z1663 1),(R (R Z5841 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u16 Z2461 16),Z6911,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3591,(R Z7608 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7689 u28 28),(R u65 Z20 65)⟩,⟨Z878,(R (R Z4973 u50 50) u114 114),Z878,Z878⟩,⟨Z1743,Z6058,Z1743,Z1743⟩,⟨Z2620,(R Z6955 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,Z7809,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5151 u50 50) u84 84) u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1870 u108 108),(R Z6534 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7090,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5363 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z6752,Z2052,Z2052⟩,⟨Z3102,Z7216,Z3102,Z3102⟩⟩,⟨⟨Z651,Z4536,Z651,Z651⟩,⟨(R u126 Z1541 126),Z5598,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,(R Z6852 u108 108),Z2313,Z2313⟩,⟨Z3447,Z7503,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R Z7727 u108 108),(R u1 Z36 1)⟩,⟨Z942,Z5016,Z942,Z942⟩,⟨(R Z1789 u43 43),Z6150,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2652,Z6986,Z2652,Z2652⟩⟩,⟨⟨Z292,Z4067,Z7841,Z292⟩,⟨Z1124,Z5225,Z1124,Z1124⟩,⟨Z1927,Z6646,Z1927,Z1927⟩,⟨(R u56 Z2897 56),(R Z7108 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4294 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1368,Z5421,Z1368,Z1368⟩,⟨(R u57 Z2093 57),Z6773,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3207 126),Z7265,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4652 u50 50) u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1581,(R (R Z5666 u50 50) u114 114),Z1581,Z1581⟩,⟨(R Z2345 u125 125),Z6873,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3505,(R Z7529 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7752 u28 28),(R u65 Z69 65)⟩,⟨Z980,(R (R (R Z5067 u50 50) u84 84) u114 114),Z980,Z980⟩,⟨Z1823,Z6358,Z1823,Z1823⟩,⟨Z2675,(R Z7023 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z320 71),(R Z4131 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R Z5286 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1971,Z6714,Z1971,Z1971⟩,⟨(R u121 Z2952 121),(R Z7141 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4375,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1389,(R (R Z5482 u50 50) u114 114),Z1389,Z1389⟩,⟨(R Z2162 u46 46),(R Z6808 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3322,Z7326,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),(R Z4910 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1637,(R (R Z5741 u50 50) u114 114),Z1637,Z1637⟩,⟨(R u63 Z2415 63),Z6893,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3550,(R Z7588 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3859,Z7782,Z164⟩,⟨(R u117 Z1056 117),(R Z5105 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1839,Z6442,Z1839,Z1839⟩,⟨(R u117 Z2758 117),Z7056,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4192 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1200 56),(R Z5327 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2010 71),Z6734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3020 57),Z7166,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,Z4452,Z620,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),Z5532,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6832,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3375,Z7377,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),(R Z4942 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6920,Z2482,Z2482⟩,⟨Z3596,(R Z7627 u108 108),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7635,(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z4950 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5990 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u80 80),Z6926,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3864,Z7788,(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R (R (R Z5121 u50 50) u84 84) u114 114),Z1076,Z1076⟩,⟨Z1851,(R Z6493 u28 28),Z1851,Z1851⟩,⟨(R (R u117 Z2769 117) u125 125),Z7062,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4211,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1229 u84 84),(R Z5335 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2019 71),Z6739,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R Z7178 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z628,(R (R Z4489 u50 50) u114 114),Z628,Z628⟩,⟨Z1485,Z5546,Z1485,Z1485⟩,⟨Z2254,(R Z6840 u28 28),Z2254,Z2254⟩,⟨Z3384,Z7387,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R Z7696 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4984,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1759 u114 114),Z6094,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2637,Z6965,Z2637,Z2637⟩⟩,⟨⟨Z269,Z3886,(R Z7819 u108 108),Z269⟩,⟨Z1108,(R Z5170 u84 84),Z1108,Z1108⟩,⟨(R Z1897 u53 53),(R Z6562 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),Z7096,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4263 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z5377 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,Z6757,Z2069,Z2069⟩,⟨Z3119,Z7232,Z3119,Z3119⟩⟩,⟨⟨(R u16 Z663 16),Z4582,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1554,(R (R Z5611 u50 50) u114 114),Z1554,Z1554⟩,⟨(R Z2321 u61 61),(R Z6859 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,Z7513,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R (R Z7737 u28 28) u108 108),(R u1 Z41 1)⟩,⟨Z961,Z5037,Z961,Z961⟩,⟨Z1794,Z6178,Z1794,Z1794⟩,⟨Z2659,(R Z6996 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z297,Z4081,(R Z7851 u108 108),Z297⟩,⟨Z1129,Z5245,Z1129,Z1129⟩,⟨(R Z1945 u46 46),Z6670,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7122,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4332,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1374,Z5431,Z1374,Z1374⟩,⟨(R u121 Z2119 121),Z6794,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7279 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4676 u50 50) u114 114),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1591,(R (R Z5693 u50 50) u114 114),Z1591,Z1591⟩,⟨(R u126 Z2382 126),(R Z6879 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,(R Z7557 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3786,(R Z7761 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z992 u28 28),(R (R Z5076 u84 84) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1828,(R Z6386 u108 108),Z1828,Z1828⟩,⟨Z2700,Z7039,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),(R Z4161 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R Z5301 u50 50) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z6720,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z7148 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u16 (R u12 Z553 12) 16),Z4396,(R u16 (R u12 Z553 12) 16),(R u16 (R u12 Z553 12) 16)⟩,⟨Z1427,(R (R Z5497 u50 50) u114 114),Z1427,Z1427⟩,⟨(R Z2186 u108 108),(R Z6814 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3337,Z7340,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z4919 u84 84),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨(R Z1653 u80 80),(R (R Z5774 u50 50) u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2432 107),Z6898,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3569,(R (R Z7593 u28 28) u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7647 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R Z4960 u50 50) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6930,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3874,(R Z7799 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1083,(R Z5133 u84 84),Z1083,Z1083⟩,⟨Z1860,Z6506,Z1860,Z1860⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7083,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4223,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5345 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2030,Z6743,Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z7203,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4508,Z635,Z635⟩,⟨(R Z1496 u125 125),(R (R Z5566 u50 50) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u12 Z2258 12),(R (R Z6844 u28 28) u108 108),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3390,(R Z7491 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7713,(R u65 Z29 65)⟩,⟨Z917,Z5000,Z917,Z917⟩,⟨(R Z1763 u114 114),Z6118,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2644,Z6973,Z2644,Z2644⟩⟩,⟨⟨Z285,Z4056,(R Z7827 u108 108),Z285⟩,⟨Z1114,(R (R (R Z5181 u50 50) u84 84) u114 114),Z1114,Z1114⟩,⟨(R u117 Z1903 117),Z6602,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 Z2881 56),Z7100,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4276 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5397 u50 50) u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2078,Z6761,Z2078,Z2078⟩,⟨(R u126 Z3200 126),(R Z7244 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z685,(R (R Z4627 u50 50) u114 114),Z685,Z685⟩,⟨(R u63 Z1563 63),(R (R Z5632 u50 50) u114 114),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2330,Z6864,Z2330,Z2330⟩,⟨Z3475,Z7517,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z7742 u28 28),(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R (R Z5057 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u107 Z1805 107),Z6209,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2663,Z7003,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z309 7),Z4096,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5261,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,Z6686,Z1955,Z1955⟩,⟨(R u57 Z2941 57),(R Z7130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4344,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z6798,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7283 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),(R (R Z5711 u50 50) u114 114),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2390 126),Z6885,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R Z7768 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5089 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1832,Z6406,Z1832,Z1832⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7043 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4167 u50 50) u84 84) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5316 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z6724,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7159 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4414,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5515 u50 50) u114 114),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2228 107),(R Z6819 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3352,(R Z7356 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z4931 u50 50) u114 114),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1657 u80 80),(R (R Z5823 u50 50) u114 114),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2451 u127 127),Z6904,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,Z7599,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z7654,(R u1 Z17 1)⟩,⟨Z864,Z4969,Z864,Z864⟩,⟨Z1734,Z6026,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6949 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3878,(R Z7804 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R (R (R Z5142 u50 50) u84 84) u114 114),Z1095,Z1095⟩,⟨Z1867,(R Z6518 u108 108),Z1867,Z1867⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7087,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4230 u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5352 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2044 56),Z6748,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7211 u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z647,(R (R Z4530 u50 50) u114 114),Z647,Z647⟩,⟨(R u126 Z1530 126),(R (R Z5575 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u12 Z2262 12),Z6849,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3443,Z7499,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7719 u108 108),(R u65 Z33 65)⟩,⟨Z938,Z5013,Z938,Z938⟩,⟨Z1771,Z6138,Z1771,Z1771⟩,⟨Z2648,Z6979,Z2648,Z2648⟩⟩,⟨⟨Z289,Z4064,(R Z7837 u108 108),Z289⟩,⟨Z1119,(R Z5206 u90 90),Z1119,Z1119⟩,⟨Z1919,Z6626,Z1919,Z1919⟩,⟨(R u56 Z2888 56),Z7104,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u12 Z441 12),(R (R (R Z4290 u50 50) u90 90) u114 114),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R Z1363 u28 28),(R (R (R Z5406 u50 50) u90 90) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),(R Z6769 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3204 126),(R Z7255 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4649 u50 50) u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u63 Z1572 63),(R (R Z5657 u50 50) u114 114),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2339,(R Z6870 u108 108),Z2339,Z2339⟩,⟨Z3500,(R Z7523 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7748 u28 28),(R u65 Z66 65)⟩,⟨Z974,(R Z5062 u84 84),Z974,Z974⟩,⟨Z1820,Z6269,Z1820,Z1820⟩,⟨(R u56 Z2671 56),(R Z7012 u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4122 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R Z5271 u50 50) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1962,Z6702,Z1962,Z1962⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7134 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u107 Z532 107),Z4362,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1386,Z5466,Z1386,Z1386⟩,⟨(R Z2157 u46 46),Z6804,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3318,Z7314,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z725 7),(R Z4906 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u16 Z1614 16),(R (R Z5732 u50 50) u114 114),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,⟨Z3546,Z7582,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7772 u108 108),Z141⟩,⟨Z1051,(R (R (R Z5096 u50 50) u84 84) u114 114),Z1051,Z1051⟩,⟨Z1836,Z6426,Z1836,Z1836⟩,⟨(R u117 Z2752 117),Z7050,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,(R Z4184 u84 84),Z334,Z334⟩,⟨Z1193,(R (R (R Z5321 u50 50) u90 90) u114 114),Z1193,Z1193⟩,⟨(R u7 Z1996 7),Z6729,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7163 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z605,Z4443,Z605,Z605⟩,⟨(R (R Z1469 u30 30) u61 61),Z5522,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2235 107),(R Z6825 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,Z7365,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z782 16),(R Z4939 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u1 Z1666 1),(R (R Z5855 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u16 Z2463 16),(R Z6913 u108 108),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3593,(R Z7614 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨Z885,Z4977,Z885,Z885⟩,⟨Z1749,(R Z6062 u28 28),Z1749,Z1749⟩,⟨Z2623,Z6957,Z2623,Z2623⟩⟩,⟨⟨Z247,Z3882,Z7810,Z247⟩,⟨Z1103,(R Z5152 u84 84),Z1103,Z1103⟩,⟨Z1871,(R Z6538 u28 28),Z1871,Z1871⟩,⟨(R u56 Z2831 56),(R Z7091 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4254 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R (R Z5367 u50 50) u90 90) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z6753,Z2057,Z2057⟩,⟨Z3104,(R Z7217 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R u126 Z1542 126),Z5601,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6854,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3449,Z7504,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7728 u108 108),(R u1 Z37 1)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨(R Z1790 u43 43),(R Z6154 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2655,(R Z6988 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z293,Z4068,(R Z7843 u108 108),Z293⟩,⟨Z1125,(R (R Z5229 u50 50) u114 114),Z1125,Z1125⟩,⟨Z1928,Z6650,Z1928,Z1928⟩,⟨(R (R u56 Z2899 56) u64 64),Z7112,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4306 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1369,Z5424,Z1369,Z1369⟩,⟨(R u57 Z2100 57),Z6774,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z7266,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z703,Z4666,Z703,Z703⟩,⟨Z1582,Z5670,Z1582,Z1582⟩,⟨(R Z2346 u125 125),(R Z6874 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3506,Z7533,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7753 u28 28),(R u65 Z70 65)⟩,⟨Z982,(R Z5068 u84 84),Z982,Z982⟩,⟨Z1824,(R Z6362 u28 28),Z1824,Z1824⟩,⟨(R u56 Z2683 56),Z7024,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4138 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),Z5290,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1974,Z6715,Z1974,Z1974⟩,⟨(R u121 Z2953 121),Z7143,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4379,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1390,Z5486,Z1390,Z1390⟩,⟨Z2171,Z6809,Z2171,Z2171⟩,⟨Z3326,(R Z7333 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R Z4911 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1639,(R (R Z5762 u50 50) u114 114),Z1639,Z1639⟩,⟨(R Z2423 u43 43),Z6894,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z180,Z3860,(R Z7783 u108 108),Z180⟩,⟨(R u117 Z1058 117),(R Z5108 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1845,Z6446,Z1845,Z1845⟩,⟨(R u117 Z2761 117),(R Z7058 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4195,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1202 56),(R Z5329 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2012 71),Z6735,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z7167 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z4464,Z621,Z621⟩,⟨(R Z1473 u61 61),Z5535,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6833,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3376,(R Z7379 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z823 1),(R Z4944 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2488,(R Z6922 u28 28),Z2488,Z2488⟩,⟨Z3608,(R Z7628 u108 108),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7637,(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4952,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6927,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3866,(R Z7791 u108 108),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R Z5125 u84 84),Z1077,Z1077⟩,⟨Z1854,(R Z6494 u28 28),Z1854,Z1854⟩,⟨(R (R u117 Z2770 117) u125 125),Z7063,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4212,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5340 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7182,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z629,(R (R Z4490 u50 50) u114 114),Z629,Z629⟩,⟨Z1487,Z5559,Z1487,Z1487⟩,⟨(R u12 Z2255 12),(R Z6841 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3385,Z7390,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7699,(R u65 Z26 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z4985 u50 50) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1760,Z6098,Z1760,Z1760⟩,⟨Z2640,(R Z6967 u108 108),Z2640,Z2640⟩⟩,⟨⟨Z270,Z3907,(R Z7823 u108 108),Z270⟩,⟨Z1109,(R (R (R Z5172 u50 50) u84 84) u114 114),Z1109,Z1109⟩,⟨Z1899,Z6582,Z1899,Z1899⟩,⟨(R u117 Z2864 117),(R Z7097 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4271 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u90 90),(R Z5380 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2071,Z6758,Z2071,Z2071⟩,⟨(R Z3120 u108 108),(R Z7234 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4584,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u63 Z1557 63),Z5615,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2323,Z6860,Z2323,Z2323⟩,⟨Z3470,Z7514,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7739 u28 28),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),Z5040,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1796 107),Z6182,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2660,(R (R Z6997 u28 28) u108 108),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z4082,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),Z5248,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1948 u46 46),(R Z6674 u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2936 57),Z7123,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4339,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1375,Z5433,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6795,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7280,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4686 u50 50) u114 114),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1600,(R (R Z5696 u50 50) u114 114),Z1600,Z1600⟩,⟨(R u126 Z2384 126),(R Z6880 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,(R Z7561 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3787,(R (R Z7763 u28 28) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5078 u84 84) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1829,Z6394,Z1829,Z1829⟩,⟨(R (R Z2713 u114 114) u120 120),Z7040,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5313 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),(R Z6721 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z7153,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4399 u50 50) u114 114),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5509,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2187,Z6816,Z2187,Z2187⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z764 12) 16),(R Z4921 u90 90),(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1654,(R (R Z5777 u50 50) u114 114),Z1654,Z1654⟩,⟨(R u107 Z2434 107),Z6899,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3570,(R Z7594 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3619,(R (R Z7648 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4964,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1713,Z6010,Z1713,Z1713⟩,⟨(R u121 Z2547 121),Z6931,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,Z7800,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1086,(R Z5136 u84 84),Z1086,Z1086⟩,⟨Z1863,Z6509,Z1863,Z1863⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7084,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5346 u50 50) u90 90) u114 114),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u56 Z2036 56),(R Z6744 u108 108),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7204,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z641,Z4515,Z641,Z641⟩,⟨(R Z1497 u125 125),Z5567,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2259,(R Z6846 u28 28),Z2259,Z2259⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7714 u108 108),(R u65 Z30 65)⟩,⟨Z921,Z5002,Z921,Z921⟩,⟨(R Z1764 u114 114),Z6126,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2645,Z6976,Z2645,Z2645⟩⟩,⟨⟨Z286,(R Z4058 u90 90),(R Z7828 u108 108),Z286⟩,⟨Z1115,(R Z5198 u90 90),Z1115,Z1115⟩,⟨(R u117 Z1905 117),Z6610,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 Z2882 56),Z7101,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4282 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2079 u120 120),Z6762,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3201 126),(R Z7251 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z687,(R (R Z4628 u50 50) u114 114),Z687,Z687⟩,⟨(R u63 Z1566 63),Z5636,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2332,(R Z6865 u108 108),Z2332,Z2332⟩,⟨Z3489,(R Z7518 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R Z7743 u28 28),(R u65 Z63 65)⟩,⟨Z969,(R Z5058 u84 84),Z969,Z969⟩,⟨Z1814,Z6214,Z1814,Z1814⟩,⟨Z2664,(R Z7005 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4099 u50 50) u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R (R Z5262 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1956,(R Z6690 u108 108),Z1956,Z1956⟩,⟨(R u57 Z2945 57),(R Z7131 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4346 u50 50) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1379,Z5441,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6799,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),(R Z7287 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),Z5715,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2391 126),Z6887,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,Z7572,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,Z7769,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1047 u53 53),(R Z5091 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1833,(R Z6410 u28 28),Z1833,Z1833⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7046,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4168 u50 50) u84 84) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5317 u90 90),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z6725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7160,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u16 (R u12 Z564 12) 16),Z4427,(R u16 (R u12 Z564 12) 16),(R u16 (R u12 Z564 12) 16)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5516,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2230 107),Z6820,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3353,(R Z7357 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z774 16),Z4935,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1658 u80 80),(R (R Z5826 u50 50) u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2454,Z6905,Z2454,Z2454⟩,⟨Z3579,Z7603,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z7674 u108 108),(R u1 Z18 1)⟩,⟨Z875,Z4971,Z875,Z875⟩,⟨Z1739,Z6030,Z1739,Z1739⟩,⟨Z2613,Z6950,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3879,Z7806,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5149 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1868 u108 108),Z6526,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2818 126),Z7088,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4231 u50 50) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1244 57),(R (R (R Z5357 u50 50) u90 90) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u56 Z2047 56),Z6750,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7213,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z649,(R (R Z4531 u50 50) u114 114),Z649,Z649⟩,⟨(R u126 Z1535 126),Z5588,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,Z6850,Z2295,Z2295⟩,⟨Z3445,Z7501,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z7721,(R u65 Z34 65)⟩,⟨Z940,Z5014,Z940,Z940⟩,⟨(R Z1787 u43 43),Z6142,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2649,(R Z6982 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z290,Z4065,(R Z7838 u108 108),Z290⟩,⟨Z1121,(R (R Z5216 u50 50) u114 114),Z1121,Z1121⟩,⟨Z1924,Z6634,Z1924,Z1924⟩,⟨(R u56 Z2890 56),Z7105,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z446,(R (R (R Z4291 u50 50) u90 90) u114 114),Z446,Z446⟩,⟨(R Z1364 u28 28),Z5418,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z6771,Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z7259,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4650 u50 50) u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1574,Z5661,Z1574,Z1574⟩,⟨(R Z2342 u125 125),Z6871,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3501,(R Z7525 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7749 u28 28),(R u65 Z67 65)⟩,⟨Z976,(R Z5063 u84 84),Z976,Z976⟩,⟨Z1821,Z6286,Z1821,Z1821⟩,⟨(R u56 Z2672 56),Z7016,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4124 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,Z6710,Z1963,Z1963⟩,⟨(R u121 Z2949 121),(R Z7135 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4371,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1387,(R (R Z5467 u50 50) u114 114),Z1387,Z1387⟩,⟨(R Z2159 u46 46),Z6806,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3319,(R Z7316 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),(R Z4907 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5736,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2404 63),(R Z6891 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3547,(R Z7584 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3854,Z7776,(R u12 Z158 12)⟩,⟨(R u117 Z1053 117),(R Z5097 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1837,Z6430,Z1837,Z1837⟩,⟨(R u117 Z2755 117),Z7054,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4190 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u56 Z1195 56),(R Z5322 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z7164,Z3018,Z3018⟩⟩,⟨⟨Z609,(R (R Z4447 u50 50) u114 114),Z609,Z609⟩,⟨(R (R Z1470 u30 30) u61 61),Z5525,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6829 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3372,Z7372,Z3372,Z3372⟩⟩,⟨⟨Z811,(R Z4940 u90 90),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u16 Z2472 16),Z6918,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3594,(R Z7619 u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨(R Z887 u50 50),Z4980,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1751,Z6074,Z1751,Z1751⟩,⟨Z2632,Z6959,Z2632,Z2632⟩⟩,⟨⟨Z263,Z3883,(R Z7812 u108 108),Z263⟩,⟨Z1105,(R Z5155 u84 84),Z1105,Z1105⟩,⟨Z1893,(R Z6542 u28 28),Z1893,Z1893⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7092,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4255 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5371 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6754 u28 28),Z2058,Z2058⟩,⟨Z3106,Z7221,Z3106,Z3106⟩⟩,⟨⟨(R u16 Z653 16),Z4558,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u126 Z1546 126),(R (R Z5602 u50 50) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6856,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,Z7506,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R Z7734 u28 28),(R u1 Z38 1)⟩,⟨Z954,(R (R Z5030 u50 50) u114 114),Z954,Z954⟩,⟨(R Z1791 u43 43),Z6158,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2656,Z6990,Z2656,Z2656⟩⟩,⟨⟨Z294,Z4071,(R Z7844 u108 108),Z294⟩,⟨Z1126,Z5240,Z1126,Z1126⟩,⟨Z1931,Z6654,Z1931,Z1931⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7114 u108 108),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z459,Z4315,Z459,Z459⟩,⟨Z1370,(R (R Z5425 u50 50) u114 114),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6775 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),Z7273,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z704 u80 80),Z4668,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1584,(R (R Z5681 u50 50) u114 114),Z1584,Z1584⟩,⟨(R Z2347 u125 125),Z6875,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3510,Z7537,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,(R Z7754 u28 28),(R u65 Z71 65)⟩,⟨Z983,(R Z5071 u84 84),Z983,Z983⟩,⟨Z1825,Z6370,Z1825,Z1825⟩,⟨(R u56 Z2684 56),Z7026,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5292 u50 50) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1975,Z6717,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7145,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z548 12),Z4383,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1391,(R (R Z5488 u50 50) u114 114),Z1391,Z1391⟩,⟨Z2180,Z6811,Z2180,Z2180⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R Z4914 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1641,(R (R Z5768 u50 50) u114 114),Z1641,Z1641⟩,⟨(R u107 Z2428 107),Z6895,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7784,(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1064 117),(R (R (R Z5109 u50 50) u84 84) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1847,Z6450,Z1847,Z1847⟩,⟨(R u117 Z2764 117),Z7059,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4196,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1203,(R Z5330 u90 90),Z1203,Z1203⟩,⟨(R u71 Z2013 71),Z6736,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7168 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z623,Z4471,Z623,Z623⟩,⟨Z1479,(R (R Z5536 u50 50) u114 114),Z1479,Z1479⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6835 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3378,Z7383,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z828 1),(R Z4945 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u108 108),Z6923,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3609,(R Z7629 u108 108),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z7638,(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4956,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5998,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u80 80) u108 108),(R Z6928 u108 108),(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3868,(R Z7792 u108 108),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,(R Z5131 u84 84),Z1079,Z1079⟩,⟨Z1856,Z6498,Z1856,Z1856⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7064 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4215,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5341 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),Z6741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),(R Z7184 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z631,(R (R Z4491 u50 50) u114 114),Z631,Z631⟩,⟨Z1490,(R (R Z5560 u50 50) u114 114),Z1490,Z1490⟩,⟨Z2256,(R Z6842 u28 28),Z2256,Z2256⟩,⟨Z3386,Z7391,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,Z7703,(R u65 Z27 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z4989,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1761 u114 114),Z6102,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2642,Z6969,Z2642,Z2642⟩⟩,⟨⟨Z271,(R Z4052 u84 84),Z7824,Z271⟩,⟨Z1110,(R Z5176 u84 84),Z1110,Z1110⟩,⟨(R u117 Z1900 117),(R Z6586 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7098,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4274 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5391 u50 50) u90 90) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2074,Z6759,Z2074,Z2074⟩,⟨(R Z3121 u108 108),Z7241,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z683,Z4621,Z683,Z683⟩,⟨(R u63 Z1560 63),(R (R Z5626 u50 50) u114 114),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2325,Z6861,Z2325,Z2325⟩,⟨Z3472,Z7515,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7740 u28 28),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5042 u50 50) u114 114),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1799 107),Z6190,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2661,(R Z6998 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z307 7),Z4084,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1135 7),(R (R Z5252 u50 50) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,Z6678,Z1951,Z1951⟩,⟨(R u57 Z2937 57),(R Z7124 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4340,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1376,Z5436,Z1376,Z1376⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7281,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4687 u50 50) u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R Z1601 u127 127),Z5700,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 Z2386 126),Z6881,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,(R Z7562 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R (R Z7764 u28 28) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),Z1023,Z1023⟩,⟨Z1830,Z6398,Z1830,Z1830⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7041,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4163 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z5314 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z6722,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),(R Z7154 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R (R Z4400 u50 50) u114 114),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5511,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2188 u108 108),Z6817,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3341,Z7348,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4925,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨(R Z1655 u80 80),(R (R Z5817 u50 50) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2438 107),Z6900,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3572,(R Z7595 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7649 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4966,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1717,(R Z6014 u108 108),Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z6946,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3876,Z7801,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5138 u84 84),Z1088,Z1088⟩,⟨(R Z1865 u108 108),Z6510,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 Z2792 62),(R Z7085 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5347 u90 90),Z1235,Z1235⟩,⟨Z2041,Z6745,Z2041,Z2041⟩,⟨Z3071,(R Z7205 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z644,Z4523,Z644,Z644⟩,⟨(R Z1498 u125 125),Z5570,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u12 Z2260 12),(R Z6847 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3427,Z7495,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z7715,(R u65 Z31 65)⟩,⟨Z922,(R (R Z5006 u50 50) u114 114),Z922,Z922⟩,⟨Z1765,(R Z6130 u28 28),Z1765,Z1765⟩,⟨Z2646,Z6977,Z2646,Z2646⟩⟩,⟨⟨Z287,(R Z4059 u90 90),(R Z7833 u108 108),Z287⟩,⟨Z1116,(R Z5200 u90 90),Z1116,Z1116⟩,⟨(R u117 Z1911 117),(R Z6614 u108 108),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 Z2884 56),Z7102,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z436,(R Z4283 u90 90),Z436,Z436⟩,⟨Z1341,(R Z5401 u90 90),Z1341,Z1341⟩,⟨(R Z2080 u120 120),Z6765,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7252 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z695,Z4642,Z695,Z695⟩,⟨(R u63 Z1569 63),(R (R Z5638 u50 50) u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2334,Z6867,Z2334,Z2334⟩,⟨Z3495,Z7520,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R (R Z7744 u28 28) u108 108),(R u65 Z64 65)⟩,⟨Z971,(R Z5059 u84 84),Z971,Z971⟩,⟨Z1818,Z6226,Z1818,Z1818⟩,⟨Z2665,Z7007,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4100 u50 50) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z5269,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R Z6694 u108 108),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z7132 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R (R Z4347 u50 50) u114 114),Z493,Z493⟩,⟨Z1381,(R (R Z5448 u50 50) u114 114),Z1381,Z1381⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨(R u126 Z3306 126),(R Z7288 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4904 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),(R (R Z5726 u50 50) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2393 126),Z6888,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3533,(R Z7578 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,Z7770,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1048 u53 53),(R Z5092 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1834,Z6418,Z1834,Z1834⟩,⟨(R u117 Z2746 117),Z7047,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4172 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R Z5319 u90 90),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z6726,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7161,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z599,Z4431,Z599,Z599⟩,⟨Z1447,Z5519,Z1447,Z1447⟩,⟨(R u107 Z2233 107),Z6822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,(R (R Z7358 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u12 Z775 12) 16),(R Z4937 u90 90),(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨Z1659,(R (R Z5838 u50 50) u114 114),Z1659,Z1659⟩,⟨Z2459,Z6906,Z2459,Z2459⟩,⟨Z3589,Z7607,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R Z7688 u28 28),(R u65 Z19 65)⟩,⟨Z876,Z4972,Z876,Z876⟩,⟨Z1740,Z6050,Z1740,Z1740⟩,⟨Z2619,Z6953,Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R Z7808 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1100 u30 30),(R Z5150 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1869 u108 108),Z6530,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2825,Z7089,Z2825,Z2825⟩⟩,⟨⟨Z387,(R (R Z4232 u50 50) u114 114),Z387,Z387⟩,⟨(R u57 Z1245 57),(R Z5358 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2048,Z6751,Z2048,Z2048⟩,⟨(R (R Z3097 u28 28) u64 64),Z7215,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z650,(R (R Z4532 u50 50) u114 114),Z650,Z650⟩,⟨(R u126 Z1536 126),(R (R Z5592 u50 50) u114 114),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,Z6851,Z2310,Z2310⟩,⟨Z3446,(R Z7502 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7723 u108 108),Z35⟩,⟨Z941,(R (R Z5015 u50 50) u114 114),Z941,Z941⟩,⟨Z1788,Z6145,Z1788,Z1788⟩,⟨Z2651,Z6983,Z2651,Z2651⟩⟩,⟨⟨Z291,Z4066,(R Z7839 u108 108),Z291⟩,⟨Z1123,Z5220,Z1123,Z1123⟩,⟨Z1925,(R Z6638 u108 108),Z1925,Z1925⟩,⟨(R u56 Z2891 56),Z7107,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z4292 u50 50) u90 90) u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1365 u28 28),Z5419,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2089 57),Z6772,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7261 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4651 u50 50) u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1580,Z5665,Z1580,Z1580⟩,⟨(R Z2344 u125 125),Z6872,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,(R (R Z7527 u28 28) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R (R Z7750 u28 28) u108 108),(R u65 Z68 65)⟩,⟨Z977,(R Z5066 u84 84),Z977,Z977⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,⟨(R u56 Z2673 56),Z7022,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4127 u84 84) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5285,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1966,Z6713,Z1966,Z1966⟩,⟨(R u121 Z2951 121),(R Z7136 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4372,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1388,Z5471,Z1388,Z1388⟩,⟨(R Z2161 u46 46),Z6807,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z745 71),(R Z4908 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R (R Z5738 u50 50) u114 114),Z1634,Z1634⟩,⟨(R u63 Z2409 63),Z6892,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3548,Z7586,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3858,(R Z7778 u108 108),(R u12 Z161 12)⟩,⟨Z1054,(R Z5102 u84 84),Z1054,Z1054⟩,⟨Z1838,(R Z6434 u108 108),Z1838,Z1838⟩,⟨(R u117 Z2757 117),Z7055,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4191 u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u56 Z1197 56),(R Z5325 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),Z6732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7165,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z615,(R (R Z4448 u50 50) u114 114),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5526 u50 50) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6830,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3373,Z7375,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R Z4941 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5958,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6919,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3595,(R Z7623 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R (R Z7693 u28 28) u108 108),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4981,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1753,Z6082,Z1753,Z1753⟩,⟨Z2634,Z6960,Z2634,Z2634⟩⟩,⟨⟨Z267,Z3884,(R Z7813 u108 108),Z267⟩,⟨Z1106,(R (R (R Z5166 u50 50) u84 84) u114 114),Z1106,Z1106⟩,⟨(R Z1894 u53 53),(R Z6550 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7093,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4256 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5374 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,Z6755,Z2061,Z2061⟩,⟨Z3115,(R Z7223 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4567 u50 50) u114 114),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1547 u90 90),Z5606,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6857,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3456,Z7507,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R Z7735 u28 28),(R u1 Z39 1)⟩,⟨Z956,Z5034,Z956,Z956⟩,⟨Z1792,Z6162,Z1792,Z1792⟩,⟨Z2657,(R Z6993 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z295,Z4072,Z7846,Z295⟩,⟨Z1127,(R (R Z5241 u50 50) u114 114),Z1127,Z1127⟩,⟨Z1934,(R Z6658 u108 108),Z1934,Z1934⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z7118 u28 28),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z473,Z4316,Z473,Z473⟩,⟨Z1372,Z5426,Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z6777,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7274 u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z705,(R (R Z4674 u50 50) u114 114),Z705,Z705⟩,⟨Z1585,(R (R Z5687 u50 50) u114 114),Z1585,Z1585⟩,⟨(R u126 Z2377 126),Z6876,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3512,Z7541,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z87,Z3763,(R (R Z7755 u28 28) u108 108),Z87⟩,⟨Z986,(R (R Z5074 u84 84) u90 90),Z986,Z986⟩,⟨Z1826,Z6374,Z1826,Z1826⟩,⟨(R u56 Z2685 56),(R Z7031 u108 108),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4151 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1976,Z6718,Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z7146,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z550 12),Z4391,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨(R Z2183 u108 108),Z6812,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3333,Z7338,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1643,Z5769,Z1643,Z1643⟩,⟨Z2429,Z6896,Z2429,Z2429⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3862,Z7785,(R Z189 u76 76)⟩,⟨(R u117 Z1067 117),(R Z5117 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1848,Z6470,Z1848,Z1848⟩,⟨(R (R u117 Z2766 117) u125 125),Z7060,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4203,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R Z5333 u90 90),Z1210,Z1210⟩,⟨(R u71 Z2016 71),Z6737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7169 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z625,Z4485,Z625,Z625⟩,⟨Z1481,Z5544,Z1481,Z1481⟩,⟨(R u107 Z2241 107),Z6837,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3380,(R Z7384 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4946 u50 50) u90 90) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5982,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6924,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3610,(R Z7633 u28 28),Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35538 ok35538)
