import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s29574 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506533) (lf 90117) (lf 90117)) (node (lf 1826975) (lf 116560715481146) (lf 1826975) (lf 1826975)) (node (lf 97926090784102505085681668) (lf 828753600028393480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643271) (lf 7231889373497756303386) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 13490069641) (lf 1138728) (lf 13490069641) (lf 13490069641)) (node (lf 22542605918217) (lf 8634031095177303195712) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 7453160222693544607756) (lf 129206509478091) (lf 129206509478091)) (node (lf 811059) (lf 7453277329477995986980) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 792723702222815268) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 6272568606372032331796) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 909828291610361904) (lf 3178761) (lf 3178761))) (node (node (lf 101165808402568) (lf 94564711235624) (lf 101165808402568) (lf 101165808402568)) (node (lf 846779546229620890) (lf 6124949611188743929864) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 6493992586751244533782) (lf 15101304989) (lf 15101304989)) (lf 3359031))) (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 112163608428616) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 7453277314084833198088) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8191246166121964421146) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 819749699509993516) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 134702523547656) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301387) (lf 6272613637970259607564) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 6494019617145101828134) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 109960491728968) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 134701315194918) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308436063486509076) (lf 693635712381304852) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326223) (lf 1071971072335527984) (lf 3326223) (lf 3326223))) (node (node (lf 8043492070650799079562) (lf 1116994970222805032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1499311) (lf 7453151213295266594824) (lf 1499311) (lf 1499311)) (node (lf 15101321375) (lf 7231889371298733047830) (lf 15101321375) (lf 15101321375)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 14227898452) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 891787498916200456) (lf 48933166964805) (lf 48933166964805)) (node (lf 1062978719843958954) (lf 1044926383752790048) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980976582794) (lf 12886007872) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351106279510458380) (lf 1103490769752735756) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 936839991353720844) (lf 1695823) (lf 1695823)) (node (lf 2105533) (lf 101166210547750) (lf 2105533) (lf 2105533))) (node (node (lf 10537312403) (lf 123152013983755) (lf 10537312403) (lf 10537312403)) (node (lf 837769598262853778) (lf 134703463465030) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332425) (lf 828753600833699860) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 8191246189211708604484) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1117021358502264872) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559281) (lf 5903651732698609958920) (lf 17248559281) (lf 17248559281)) (node (lf 123710025113761) (lf 936859783234404374) (lf 123710025113761) (lf 123710025113761)) (lf 3375437))) (node (node (node (lf 73735) (lf 774704900767711243) (lf 73735) (lf 73735)) (node (lf 94569074278532) (lf 128658296356966) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035209) (lf 6272559594774731063308) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943823) (lf 6272640672762163413028) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433739) (lf 819211) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1103469879971020826) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 882782498684698636) (lf 16040845519) (lf 16040845519)) (node (lf 17249018081) (lf 114360350081062) (lf 17249018081) (lf 17249018081))) (node (node (lf 1499287) (lf 119857237147676) (lf 1499287) (lf 1499287)) (node (lf 136902151184567) (lf 134705745281094) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 8191246162823429537812) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162411) (lf 130855843250264) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 8634031084182186917932) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 7305631303900850290696) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 6493992588950267789338) (lf 15504007363) (lf 15504007363)) (lf 3440987)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 126456320278586) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111478853827) (lf 936839991085285384) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 7231916395095520575514) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 123154362794024) (lf 221195) (lf 221195)) (node (lf 1333091880732508168) (lf 9150539933640156676168) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 8043708269824413548682) (lf 6051225687487578062860) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 909828290805055524) (lf 2007251) (lf 2007251))) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 1103490771363348516) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 936831195797438484) (lf 14295916739) (lf 14295916739)) (node (lf 3293449) (lf 7453367408067613327408) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 13422362664) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559197) (lf 7453115184498247565320) (lf 12953559197) (lf 12953559197)) (node (lf 8265136760400524181660) (lf 936838892513165334) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 13422592072) (lf 12953329809) (lf 12953329809)) (node (lf 12027736542807803314182) (lf 8781442887394336833544) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630363545429098538) (lf 1044946174559731738) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000834017453136398098442) (lf 954857684640038923) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 1103492968507588616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871693) (lf 7453205258689818394636) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583256) (lf 828759099599880230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 981901276059746388) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1103490771766001706) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098995421161226388) (lf 6272613642368306118676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277077) (lf 1071964475802632260) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 918844280247222312) (lf 1286173) (lf 1286173)) (node (lf 21475369008) (lf 8781316786604770230280) (lf 21475369008) (lf 21475369008)) (node (lf 14967070879) (lf 1044928582104989718) (lf 14967070879) (lf 14967070879)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 123159932829786) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665412) (lf 8191264170624869285896) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 15906480301) (lf 7305793446681575456800) (lf 15906480301) (lf 15906480301))) (node (node (lf 647185) (lf 13422362635) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 675621315817947156) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (node (lf 1941725) (lf 7305793449980110340134) (lf 1941725) (lf 1941725))) (node (node (lf 117108525670533) (lf 126453166162020) (lf 117108525670533) (lf 117108525670533)) (node (lf 1396146124410372118) (lf 16443375800) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1549291054346960968) (lf 7453250299084138692628) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3244321) (lf 127557309071428) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 112161729380396) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 6493947543058389352456) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564942032) (lf 1071971070590697494) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375445))) (node (node (node (lf 1122439) (lf 819740903416971292) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 918834386253217846) (lf 56628540153895) (lf 56628540153895)) (node (lf 1044949476249747592) (lf 7305577262904345001996) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3014766) (lf 7453232293481722200100) (lf 3014766) (lf 3014766))) (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 134704134307866) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 8191246158425383026700) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 1044957170481479718) (lf 3187075) (lf 3187075))) (node (node (lf 12416376981) (lf 128653330300956) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 16443375704) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 114359142121492) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 2080595991) (lf 105565330604086) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 6272631650169745866760) (lf 13624729795) (lf 13624729795)) (node (lf 1053968771877191842) (lf 738675007189975066) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 112163071557696) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111478853765) (lf 7305676339897124077576) (lf 117111478853765) (lf 117111478853765)) (node (lf 1044962122311188646) (lf 792718202718519322) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1269899) (lf 126452897726504) (lf 1269899) (lf 1269899)) (node (lf 58826892337187) (lf 1117009263874310228) (lf 58826892337187) (lf 58826892337187)) (node (lf 8634058124478159274122) (lf 828747003226963980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 7453367401470543560740) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1116994971498381370) (lf 14027071633) (lf 14027071633)) (node (lf 3288703017) (lf 1103478676869480486) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 6125012668180596998164) (lf 1728659) (lf 1728659)) (node (lf 3244301) (lf 936857585955946544) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 15033172008) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581243) (lf 5534689829625983565832) (lf 1581243) (lf 1581243)) (node (lf 1576312652513886238) (lf 7231871356900223533078) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 119860458373196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512067) (lf 101164197281800) (lf 13490512067) (lf 13490512067)) (node (lf 130307900137643) (lf 6125057710773940551712) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 1053936880133685292) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 666609718516678668) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 828752500785184780) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956185273) (lf 936845490656772134) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7748434236364146507923) (lf 116557561495636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 134702523875376) (lf 3959873587) (lf 3959873587)) (node (lf 14967005335) (lf 7453205263087864905748) (lf 14967005335) (lf 14967005335)) (node (lf 3277079) (lf 111063023157322) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 112156897542184) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926222913568) (lf 6493929528659879837704) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 936845489583030294) (lf 53332690018337) (lf 53332690018337)) (lf 3260743))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 127557308579848) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 7453376406470775062560) (lf 7449960527) (lf 7449960527))) (node (node (lf 647215) (lf 14227767307) (lf 647215) (lf 647215)) (node (lf 130304007577765) (lf 1103478675661520916) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 936845488911941644) (lf 14027448519) (lf 14027448519)) (node (lf 17248936159) (lf 7453376409769309945894) (lf 17248936159) (lf 17248936159))) (node (node (lf 10256632915856606773254) (lf 10469310492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12416639155) (lf 1103490773510832196) (lf 12416639155) (lf 12416639155)) (node (lf 52232909840411) (lf 936845489448812564) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 114362497564742) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 11543543852) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 936833394015420424) (lf 1597507) (lf 1597507)) (node (lf 1153045214564843680) (lf 6272613645666841002010) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490133))) (node (node (node (lf 1122313) (lf 954848888546885643) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952419553286) (lf 1008906378800791606) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 8191020978444014092300) (lf 58829979623499) (lf 58829979623499)) (node (lf 974965) (lf 8781397866791225835556) (lf 974965) (lf 974965))) (node (node (lf 7600842271574581133446) (lf 16644104312) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1103478676466827296) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322191048) (lf 1044946173620207628) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 1044931881982099498) (lf 3260675) (lf 3260675))) (node (node (lf 10805747849) (lf 918820092602056732) (lf 10805747849) (lf 10805747849)) (node (lf 172627285327898) (lf 16443572312) (lf 172627285327898) (lf 172627285327898)) (node (lf 990912328639266970) (lf 6125012669280108625942) (lf 990912328639266970) (lf 990912328639266970)) (lf 3440941)) (node (node (lf 10805829783) (lf 119858981978166) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 7305649318299359805448) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245796859940) (lf 7231871359099246788634) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3162479) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 12885721152) (lf 15100813471) (lf 15100813471)) (node (lf 918844288368394372) (lf 8781415865796572561416) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16644907238) (lf 101165405241370) (lf 16644907238) (lf 16644907238))) (node (node (lf 24740957921293) (lf 136348770959400) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532267570048622602) (lf 1103464381204840456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 182524098199564) (lf 936833394283855884) (lf 182524098199564) (lf 182524098199564)) (node (lf 958565) (lf 909817290588504100) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1008911878707740736) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 1103490771497566246) (lf 4362477609) (lf 4362477609)) (node (lf 48933972369429) (lf 7231817312605183361044) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211535) (lf 8191264192615101841456) (lf 3211535) (lf 3211535))) (node (node (lf 102814874558611) (lf 16643981352) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550856863) (lf 6124985639985762959368) (lf 12550856863) (lf 12550856863)) (node (lf 15101321435) (lf 747680007421476886) (lf 15101321435) (lf 15101321435)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3375481) (lf 1409359877) (lf 1409359877)) (node (lf 3422855203) (lf 128656551526476) (lf 3422855203) (lf 3422855203)) (node (lf 15503777987) (lf 936856483759947784) (lf 15503777987) (lf 15503777987)) (node (lf 129207851638955) (lf 1044925284241145888) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 12214951990) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1103466580496564236) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 6494001588452941152268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3113076) (lf 882806693175001126) (lf 3113076) (lf 3113076))) (node (node (lf 1243008891726479364) (lf 1008926172627337306) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282388643) (lf 134704134488112) (lf 12282388643) (lf 12282388643)) (node (lf 14899888278) (lf 7453223277486374420500) (lf 14899888278) (lf 14899888278)) (node (lf 3195163) (lf 13960151128) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305586188) (lf 1053962166686400552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953526449) (lf 936831194992132104) (lf 12953526449) (lf 12953526449)) (node (lf 193520556769312) (lf 7453367393773962166294) (lf 193520556769312) (lf 193520556769312)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969221) (lf 136354475212896) (lf 55528088969221) (lf 55528088969221)) (node (lf 128106595147913) (lf 5682263784414951669772) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503516619794991923246) (lf 1044946174962384928) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 14630871130) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1103472078725873686) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 114361558466572) (lf 14966972619) (lf 14966972619)) (node (lf 17181819102) (lf 909818390100131878) (lf 17181819102) (lf 17181819102))) (node (node (lf 10256632915856606773254) (lf 102265050841116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 134705745264708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224209946) (lf 7453367392674450538516) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 999910174259609674) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939732) (lf 819749696892747820) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033746499) (lf 8781343808202534502408) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 7453205266386399789082) (lf 7181475939) (lf 7181475939)) (lf 3277145))) (node (node (node (lf 79791760605864921497911300) (lf 1116978478823964700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 9150503897146556252218) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 6124994649384040972300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 936842191987621924) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 864791193073483830) (lf 3288473613) (lf 3288473613)) (node (lf 1450159) (lf 134704134357024) (lf 1450159) (lf 1450159)) (node (lf 1008921229322158224) (lf 127552744783884) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3449251) (lf 936859784576581674) (lf 3449251) (lf 3449251))) (node (node (lf 828750302433935496) (lf 1035913683048103964) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107355) (lf 5534653800828964536328) (lf 12685107355) (lf 12685107355)) (node (lf 14832853197) (lf 936833394954944534) (lf 14832853197) (lf 14832853197)) (lf 3178801)) (node (node (lf 1302683) (lf 128655075131446) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 1044925282630533128) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1044926383350136858) (lf 61029808136231) (lf 61029808136231)) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3539301) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 7231871349203642138632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 7453250302382673575962) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 900799099506311300) (lf 105562444922920) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663433) (lf 1116998268758032448) (lf 26940786663433) (lf 26940786663433)) (node (lf 129206375243971) (lf 936831195260567564) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 936845490522554404) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 1008906381418037302) (lf 10805715085) (lf 10805715085)) (node (lf 1433767) (lf 1103478676735262756) (lf 1433767) (lf 1433767)) (node (lf 6107586627) (lf 6493929535256949604372) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 127555698294832) (lf 3211529) (lf 3211529))) (node (node (lf 101165808386184) (lf 12214255656) (lf 101165808386184) (lf 101165808386184)) (node (lf 12685107373) (lf 6272523563778688778248) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 7231862349700968775702) (lf 14832804045) (lf 14832804045)) (lf 3408183))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 116561655005256) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630151028807) (lf 936845488643506184) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030076801067) (lf 936859783502839834) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 80999653353768227677749252) (lf 900814488306286603) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1103489669972656136) (lf 129204227498147) (lf 129204227498147)) (node (lf 130306155323595) (lf 828750301761896460) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 954875280517398604) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 134705745018918) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1044919785877618708) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 999895880608448560) (lf 3178773) (lf 3178773))) (node (node (lf 8043618172539944263818) (lf 981890277923356712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1499295) (lf 936830095480487944) (lf 1499295) (lf 1499295)) (node (lf 14967070927) (lf 7453250300183650320406) (lf 14967070927) (lf 14967070927)) (lf 3457347))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1044943974328483848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 7453250305681208459296) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 12885426187) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351104630041640972) (lf 909804098395127820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5302214727) (lf 1044926382410612748) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 999900283486847014) (lf 2007277) (lf 2007277))) (node (node (lf 14295408787) (lf 1053965467436007520) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 111063023394890) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 7453232284685629177876) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522845) (lf 1044943978355015748) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186389) (lf 100067101294636) (lf 103914386186389) (lf 103914386186389)) (node (lf 17248559265) (lf 6051225685288554807304) (lf 17248559265) (lf 17248559265)) (node (lf 141302345490593) (lf 909809594007109654) (lf 141302345490593) (lf 141302345490593)) (lf 3440973))) (node (node (node (lf 188423) (lf 10470088732) (lf 188423) (lf 188423)) (node (lf 11074289796) (lf 136354877866086) (lf 11074289796) (lf 11074289796)) (node (lf 1044949476249747652) (lf 6493920523659648335884) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943791) (lf 6494001601647080685604) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695883) (lf 1138788) (lf 1695883) (lf 1695883)) (node (lf 8707709974640019669132) (lf 765696606900404250) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858317001) (lf 8191237151226128269324) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018049) (lf 1071971071664439334) (lf 17249018049) (lf 17249018049))) (node (node (lf 12282159251) (lf 123155772080156) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 114362766237770) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 936859783100186644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195179) (lf 127558248693854) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 8634058105779951190060) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 7453205256490795139080) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 828752501724708890) (lf 15504007331) (lf 15504007331)) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3539303) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 128655343566906) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 747672310840082440) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7305703371390492999706) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 123151745089547) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1053952271081832520) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 6125012663782550487052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007219) (lf 101166076330020) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1053942377691824182) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622121) (lf 134704134389796) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 1044917586854330388) (lf 14295916691) (lf 14295916691)) (node (lf 3326217) (lf 936856486444302384) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 13690830888) (lf 50031738724379) (lf 50031738724379)) (node (lf 12684992669) (lf 936825697433911304) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 1044925283570057238) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3539313) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 128656283091016) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106405347334) (lf 891813890416492552) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630361895557480490) (lf 8781559990880253329434) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136196747268) (lf 954857688331354156) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8633859947400709554314) (lf 134704134160392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 936836692818788364) (lf 121510062301381) (lf 121510062301381)) (node (lf 206716307161204) (lf 7231916401692590342182) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 981901276328181844) (lf 12013723795) (lf 12013723795)) (node (lf 105564995960976) (lf 909820591069544490) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002017000365523092) (lf 828750302298767380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 909835988728627270) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 954873077803057192) (lf 18143888236565) (lf 18143888236565)) (node (lf 21475368992) (lf 5682272789415183171592) (lf 21475368992) (lf 21475368992)) (node (lf 1827023) (lf 7231916392896497319958) (lf 1827023) (lf 1827023)) (lf 3162439))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 14630551642) (lf 12013887651) (lf 12013887651)) (node (lf 1477220814650114056) (lf 1044946173351772168) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130307833036972) (lf 7453367399271520305184) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 385031) (lf 13690830859) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 1103464382010146836) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7231916387398939181068) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 7453367402570055188518) (lf 1941693) (lf 1941693))) (node (node (lf 954848892909928580) (lf 1053968765970890854) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1396180759362289702) (lf 16443179096) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1549304248486494280) (lf 936842190913880084) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3277089) (lf 999906875724726340) (lf 3277089) (lf 3277089))) (node (node (lf 88521223348365) (lf 116559775957036) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 7231817306008113594376) (lf 141300197695649) (lf 141300197695649)) (node (lf 1013431976714698912) (lf 999881586957287446) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391829))) (node (node (node (lf 1237127) (lf 837755296490422283) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 9150503894947532996662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (node (lf 24696963120) (lf 936839992964333604) (lf 24696963120) (lf 24696963120))) (node (node (lf 1433759) (lf 15704342539) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 134705744920602) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 936859782563315724) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 7305703380186586021930) (lf 3195139) (lf 3195139))) (node (node (lf 10805764233) (lf 136349911810076) (lf 10805764233) (lf 10805764233)) (node (lf 32439015923739) (lf 134705074274398) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 127557308678164) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326251)) (node (node (lf 6375596059) (lf 109963377180726) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 6493992579054663139336) (lf 14161600707) (lf 14161600707)) (node (lf 1603345245797105732) (lf 6272640667264605274138) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277151)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 10625756967207516209168) (lf 116561118134336) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 117111747289221) (lf 7453250292487068925960) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071983720075411622) (lf 1044931880908357658) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1400971) (lf 126453166161960) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 1053962166686482522) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 7231817308207136849932) (lf 1679437) (lf 1679437)) (node (lf 134155586912434) (lf 936856485638996004) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14027202705) (lf 900825487650652224) (lf 14027202705) (lf 14027202705)) (node (lf 35737416605713) (lf 101166210785318) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 6272586620770541846548) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 891809489148756016) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897410068490) (lf 819240) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581239) (lf 5682263782215928414216) (lf 1581239) (lf 1581239)) (node (lf 1576312652513787934) (lf 7305658333195195957270) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 123158993305676) (lf 1335331) (lf 1335331)) (node (lf 13893181639) (lf 127555697967112) (lf 13893181639) (lf 13893181639)) (node (lf 131407411962059) (lf 6272631663363885400096) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 12214255623) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 1103463281961631756) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 7453223273088327909388) (lf 130306155323533) (lf 130306155323533)) (node (lf 140754200461544) (lf 792724799788285990) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1220629) (lf 1053958870366240852) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 1103489672657010736) (lf 3959840803) (lf 3959840803)) (node (lf 14161600663) (lf 936836693355659284) (lf 14161600663) (lf 14161600663)) (node (lf 3293463) (lf 999910180299456586) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635348) (lf 1117004865827602472) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953559225) (lf 7231799291609604079624) (lf 12953559225) (lf 12953559225)) (node (lf 193520556818520) (lf 1044931880639922198) (lf 193520556818520) (lf 193520556818520)) (lf 3293511))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 55528088969251) (lf 15033204832) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514274869385) (lf 1071971069651173384) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960495) (lf 936857584882204704) (lf 7449960495) (lf 7449960495))) (node (node (lf 81605370723245044590002182) (lf 14228217940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 134702523645972) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 792710506137124876) (lf 14966989007) (lf 14966989007)) (node (lf 2105583) (lf 936857585284857894) (lf 2105583) (lf 2105583))) (node (node (lf 1252017190627065862) (lf 85768618180636) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12416639143) (lf 1103492972534120516) (lf 12416639143) (lf 12416639143)) (node (lf 50033349713947) (lf 1044931880505704468) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211559) (lf 127557309087814) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 126455380754476) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 693629115311538184) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214430625952) (lf 828750302701420570) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 954848892238331932) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 8486511180285328752694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1044916486805815308) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 6494019616045590200356) (lf 958563) (lf 958563))) (node (node (lf 1187857) (lf 16643981323) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 134702523744288) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 8781559983183671934988) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 909828291207708714) (lf 3318163) (lf 3318163))) (node (node (lf 12416458901) (lf 9150503880653881835548) (lf 12416458901) (lf 12416458901)) (node (lf 1414162721943142426) (lf 134706147213400) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 6272586621870053474326) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457325)) (node (node (lf 1319071) (lf 123157516910646) (lf 1319071) (lf 1319071)) (node (lf 8338874188302428700867) (lf 7453223270889304653832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 7453232287984164061210) (lf 1892455) (lf 1892455)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 126456722931776) (lf 123708011454623) (lf 123708011454623)) (node (lf 954873085387358340) (lf 828759097586614280) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638249672) (lf 7453367395972985421850) (lf 15638249672) (lf 15638249672))) (node (node (lf 42334217707533) (lf 11543830572) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884532267569981440010) (lf 1103466580228128776) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 693631314334793740) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958549) (lf 1044946175230820388) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 1812111379) (lf 1812111379)) (node (lf 3288670225) (lf 909818392046288934) (lf 3288670225) (lf 3288670225)) (node (lf 48933972254741) (lf 7305604288900155785236) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 1044946176036126768) (lf 3244303) (lf 3244303))) (node (node (lf 120407060603027) (lf 100062269456424) (lf 120407060603027) (lf 120407060603027)) (node (lf 1532087) (lf 6272559592575707807752) (lf 1532087) (lf 1532087)) (node (lf 1843423) (lf 1044926383081701398) (lf 1843423) (lf 1843423)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 3408249) (lf 2483101701) (lf 2483101701)) (node (lf 2886000675) (lf 136353133035596) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 1044942874816839688) (lf 15503843527) (lf 15503843527)) (node (lf 1071986469458690250) (lf 6494001599448057430048) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6346382602072256233604) (lf 12483354682) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 1103469879031496716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 828753600296828940) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105589) (lf 891813892429758502) (lf 2105589) (lf 2105589))) (node (node (lf 10182981046450943836164) (lf 119856096378970) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388627) (lf 134701986283568) (lf 12282388627) (lf 12282388627)) (node (lf 14094483606) (lf 936838892378947604) (lf 14094483606) (lf 14094483606)) (node (lf 3244315) (lf 15570960568) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1117012562409111592) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526433) (lf 675614716802023432) (lf 12953526433) (lf 12953526433)) (node (lf 123710025212113) (lf 936856484699471894) (lf 123710025212113) (lf 123710025212113)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 85771235328007) (lf 13221666949) (lf 13221666949)) (node (lf 10773096719422698307588) (lf 15435874404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035269) (lf 5903624713299868942348) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943847) (lf 8781559994178788212768) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433745) (lf 15033491552) (lf 1433745) (lf 1433745)) (node (lf 6936768500368374268044) (lf 909809595953266710) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 101164465717260) (lf 16040714443) (lf 16040714443)) (node (lf 2105593) (lf 8191264187117543702566) (lf 2105593) (lf 2105593))) (node (node (lf 12282159251) (lf 105563585773596) (lf 12282159251) (lf 12282159251)) (node (lf 12282290327) (lf 1103512763743715396) (lf 12282290327) (lf 12282290327)) (node (lf 1558295504352788506) (lf 882786896731209748) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 127556905533514) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 9150404810258172526636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5570617411) (lf 6051252706886319079432) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 936836693758312474) (lf 7181492323) (lf 7181492323)) (lf 3342681))) (node (node (node (lf 9740205152082650513412) (lf 94567328481320) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1035927981531652230) (lf 8265096210403906191418) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385855918090) (lf 6272568601973985820684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974931) (lf 828759099465662500) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 900819990360948790) (lf 2214731785) (lf 2214731785)) (node (lf 16040468655) (lf 134705744969760) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 5682272796012252938260) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3482023) (lf 909820589123387434) (lf 3482023) (lf 3482023))) (node (node (lf 87970997764232) (lf 1116978477548732444) (lf 87970997764232) (lf 87970997764232)) (node (lf 12550824107) (lf 5682227753418909384712) (lf 12550824107) (lf 12550824107)) (node (lf 14832853149) (lf 8781343815899115896854) (lf 14832853149) (lf 14832853149)) (lf 3211569)) (node (node (lf 14966579355) (lf 136351656640566) (lf 14966579355) (lf 14966579355)) (node (lf 55530505183301) (lf 8781388844198808289288) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 8781397861293667696666) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3359079) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 123157785346106) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926681115941660810297348) (lf 7305658325498614562824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 936842191316533274) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1138699) (lf 112159514787880) (lf 1138699) (lf 1138699)) (node (lf 26940786647049) (lf 9150639008433912496192) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314784459) (lf 1044917586317459468) (lf 129207314784459) (lf 129207314784459)) (node (lf 13651122103079349665842) (lf 792723700276658212) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456909) (lf 100064618643510) (lf 11879456909) (lf 11879456909)) (node (lf 16040452263) (lf 134702523777060) (lf 16040452263) (lf 16040452263)) (node (lf 1745107) (lf 7231799298206673846292) (lf 1745107) (lf 1745107)) (node (lf 3227913) (lf 1071957878195994672) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 12482723880) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 6493884492663606050824) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 7305649325995941199894) (lf 14832803997) (lf 14832803997)) (lf 3424567))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 119860189937736) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027628456416746422278) (lf 792708307113869320) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 909811793030365210) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 918828891312324652) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 1103490769484300296) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 7231844329804901122060) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 7453250308979743342630) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 981896878281670732) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 792727000757698602) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269653364932) (lf 8781343814799604269076) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195157) (lf 909834889216999492) (lf 3195157) (lf 3195157))) (node (node (lf 8043618171440365453450) (lf 105559827677224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864793395251757214) (lf 8191020976244990836744) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1827035) (lf 936842191048097814) (lf 1827035) (lf 1827035)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 128657088397396) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 936859782294880264) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726093) (lf 7453277327278972731424) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 12886040640) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 134704134193164) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989323) (lf 6494019602851450667020) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 127555698212902) (lf 2007261) (lf 2007261))) (node (node (lf 14295474325) (lf 1117015861950873696) (lf 14295474325) (lf 14295474325)) (node (lf 30239992635415) (lf 134703731900490) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 936839991890591764) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 1044946177378304068) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 105564659515436) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115557171361) (lf 6125012661583527231496) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890896033) (lf 1044946174291296278) (lf 123709890896033) (lf 123709890896033)) (lf 3457357))) (node (node (node (lf 319495) (lf 10469212171) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 136355146301546) (lf 94569074278532) (lf 94569074278532)) (node (lf 936859236700815496) (lf 828743704692031500) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911055) (lf 828753601907441700) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488437388) (lf 909811794976522266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573325) (lf 7453376395475658784780) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 999890383050309670) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805764245) (lf 10469802012) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 134704134701130) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 909808494495481876) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 2214846487) (lf 1116987273641754668) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 936836692550352904) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 7305649328194964455450) (lf 15772442819) (lf 15772442819)) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 136351925076026) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747322053) (lf 1044926382142177288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999238) (lf 7453277323980437848090) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 614411) (lf 9060515880) (lf 614411) (lf 614411)) (node (lf 32438747504683) (lf 9150593979034708475980) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226456714) (lf 6272586616372495335436) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859795) (lf 127555698196516) (lf 1859795) (lf 1859795))) (node (node (lf 14026940553) (lf 1116992772475125814) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605737) (lf 134701180977188) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 8781325800401094754324) (lf 1794259) (lf 1794259)) (node (lf 3178765) (lf 882802289893998640) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 14227767336) (lf 50031738740763) (lf 50031738740763)) (node (lf 864795044787617948) (lf 1044912088490803208) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690034767) (lf 6494001593950499291158) (lf 53332690034767) (lf 53332690034767)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 136352864600136) (lf 15101075617) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 909828288926007304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407546245323) (lf 127557308727322) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293082253) (lf 981879286095626284) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695816810634) (lf 134699301928968) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323589) (lf 6272631652368769122316) (lf 130306155323589) (lf 130306155323589)) (node (lf 1693419988264583256) (lf 7305703377987562766374) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 1008922873824018516) (lf 12013756563) (lf 12013756563)) (node (lf 105564995944592) (lf 1103492970789290026) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653250196) (lf 7231844334202947633172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211543) (lf 114362498351174) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 109957874253864) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 6051207670890045292552) (lf 175926222913568) (lf 175926222913568)) (node (lf 1826975) (lf 7305703369191469744150) (lf 1826975) (lf 1826975)) (lf 3211591))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 126458467762266) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188648968) (lf 8781559980984648679432) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1957999) (lf 882793493800976416) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 13691347020) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 1103472078591655956) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 7305703363693911605260) (lf 7449862223) (lf 7449862223)) (node (lf 1810621) (lf 882796792335859750) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 1237015) (lf 1237015)) (node (lf 1396180759362289686) (lf 16443572408) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1549304248956297288) (lf 8781415872393642328084) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195173) (lf 127556502880324) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638221) (lf 119858310889516) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197630113) (lf 7305604282303086018568) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564941984) (lf 1044957169407737878) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424597))) (node (node (node (lf 1368199) (lf 864776894657298443) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 954863183272247350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 50033081294923) (lf 936830095748923404) (lf 50033081294923) (lf 50033081294923)) (node (lf 24696963120) (lf 747687704002871332) (lf 24696963120) (lf 24696963120))) (node (node (lf 1695903) (lf 15704612970) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1103472079396962336) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 909804096448970764) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 7453277332776530870314) (lf 3227907) (lf 3227907))) (node (node (lf 12416458903) (lf 819740900799725596) (lf 12416458903) (lf 12416458903)) (node (lf 172627285393450) (lf 16443572432) (lf 172627285393450) (lf 172627285393450)) (node (lf 999920078253867162) (lf 1071971070456479764) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375405)) (node (node (lf 6375596055) (lf 112162400469046) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 828752500516749320) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245797105700) (lf 6494001596149522546714) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829789) (lf 119859653066816) (lf 10805829789) (lf 10805829789)) (node (lf 954875284611965122) (lf 936842190108573704) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136904835915977) (lf 8781442897289941483546) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 128652189450280) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1117015860944076896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 7305604284502109274124) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 936857585150640164) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252833928) (lf 918839886428602432) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477613) (lf 134702523793446) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 6493947549655459119124) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 936859784979234864) (lf 3293453) (lf 3293453))) (node (node (lf 102815008792731) (lf 15435874344) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581231) (lf 5903624711100845686792) (lf 1581231) (lf 1581231)) (node (lf 1576312102422429726) (lf 7453232285785140805654) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3375425))) (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 13691027532) (lf 2617548835) (lf 2617548835)) (node (lf 15503794375) (lf 7305793433487435923464) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962027) (lf 6493992592248802672672) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 12214919222) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131661) (lf 675616917771436044) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 936838891842076684) (lf 130305886822541) (lf 130305886822541)) (node (lf 140754200461496) (lf 1044931881713664038) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 46731190509587) (lf 1117009264881107028) (lf 46731190509587) (lf 46731190509587)) (node (lf 3959840787) (lf 1103490772168654896) (lf 3959840787) (lf 3959840787)) (node (lf 14966907031) (lf 6125057704176870785044) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 127556906319946) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635340) (lf 116554944118824) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559217) (lf 7305586267904576503816) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457315872) (lf 8781442895090918227990) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342663))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 24741763391493) (lf 126458870415456) (lf 24741763391493) (lf 24741763391493)) (node (lf 128107132035271) (lf 127552476348424) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927759) (lf 936859783905493024) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187979) (lf 14630838362) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1103489670777962516) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8781442889593360089100) (lf 16040730831) (lf 16040730831)) (node (lf 2105567) (lf 891803991590617126) (lf 2105567) (lf 2105567))) (node (node (lf 1252030384766599174) (lf 94568469331996) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12416639127) (lf 134704134651972) (lf 12416639127) (lf 12416639127)) (node (lf 1558297154224275530) (lf 909828289731313684) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 127556637098054) (lf 3227943) (lf 3227943))) (node (node (lf 6936696433977169445004) (lf 128654404042796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5033730115) (lf 8191047997842755108872) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7231844337501482516506) (lf 1859683) (lf 1859683)) (lf 3178841))) (node (node (node (lf 9740061023700435124228) (lf 981870486713761803) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800901554310) (lf 1035927976699265078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979607107) (lf 8781316788803793485836) (lf 58829979607107) (lf 58829979607107)) (node (lf 958547) (lf 7305676355290286866468) (lf 958547) (lf 958547))) (node (node (lf 1140957193) (lf 16644137080) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1103489671583268896) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 127557308612620) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3350935) (lf 127555698245674) (lf 3350935) (lf 3350935))) (node (node (lf 12416360585) (lf 9150539909450900865052) (lf 12416360585) (lf 12416360585)) (node (lf 1414162721943142426) (lf 134706148212846) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 6493947550754970746902) (lf 15101305051) (lf 15101305051)) (lf 3506477)) (node (node (lf 14966595743) (lf 12214632502) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 936838891573641224) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 936839992293244954) (lf 61029808365607) (lf 61029808365607)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 128655746220096) (lf 10805813393) (lf 10805813393)) (node (lf 954875284410613892) (lf 7231916385199915925512) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355080093896) (lf 8191237158922709663770) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 24740957888517) (lf 11543085067) (lf 24740957888517) (lf 24740957888517)) (node (lf 102816082665643) (lf 1103472077786349576) (lf 102816082665643) (lf 102816082665643)) (node (lf 182524098150412) (lf 8781343810401557757964) (lf 182524098150412) (lf 182524098150412)) (node (lf 2040053) (lf 114360215863332) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 1053947875249963072) (lf 1812127763) (lf 1812127763)) (node (lf 91880723694654925561987088) (lf 1103492970520854566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308436063486623812) (lf 7453178241490100633620) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260687) (lf 8781560002974881234992) (lf 3260687) (lf 3260687))) (node (node (lf 120409073885339) (lf 1035927976698888232) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532079) (lf 6493920521460625080328) (lf 1532079) (lf 1532079)) (node (lf 15101321375) (lf 8781397859094644441110) (lf 15101321375) (lf 15101321375)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 119860995244116) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 7453376393276635529224) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690218) (lf 828753601639006240) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7526974222789667537028) (lf 12482723851) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 1103472078054785036) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854107422429315212) (lf 7305658327697637818380) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 909828290939273254) (lf 2105581) (lf 2105581))) (node (node (lf 1243039678052057092) (lf 1053962168901124186) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12550824099) (lf 134705745100848) (lf 12550824099) (lf 12550824099)) (node (lf 14899789974) (lf 8781388850795878055956) (lf 14899789974) (lf 14899789974)) (node (lf 3277083) (lf 130857454469230) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 126450683117608) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248559289) (lf 1044917586049024008) (lf 17248559289) (lf 17248559289)) (node (lf 123710025212065) (lf 8781532967083465801750) (lf 123710025212065) (lf 123710025212065)) (lf 3244363))) (node (node (node (lf 13221798021) (lf 100064886702087) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 15704342628) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455598217) (lf 6051198665889813790732) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411994831) (lf 114359947427872) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 15033524320) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 134705744887830) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 7305793435686459179020) (lf 14966972615) (lf 14966972615)) (node (lf 2105569) (lf 1044946175365038118) (lf 2105569) (lf 2105569))) (node (node (lf 1237139) (lf 109961632350236) (lf 1237139) (lf 1237139)) (node (lf 828762948696850582) (lf 134704134668358) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765570287405265141786) (lf 7453376399873705295892) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3424553) (lf 122059750096984) (lf 3424553) (lf 3424553))) (node (node (lf 8117414155484147122316) (lf 9150422824656682041388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570650179) (lf 6125039683181291503624) (lf 5570650179) (lf 5570650179)) (node (lf 6913024067) (lf 6125057707475405668378) (lf 6913024067) (lf 6913024067)) (lf 3359067))) (node (node (node (lf 9740205152083120300038) (lf 1105960) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8486322024707295297670) (lf 7822320312737077985344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 6493929530858903093260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 7231916400593078714404) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 918834388870463542) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 1103473179177041956) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 6051207677487115059220) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 1044946175633473578) (lf 3547567) (lf 3547567))) (node (node (lf 101165808402580) (lf 11543085096) (lf 101165808402580) (lf 101165808402580)) (node (lf 12550824091) (lf 5903588682303826657288) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 7453205264187376533526) (lf 15101305045) (lf 15101305045)) (lf 3244337)) (node (node (lf 1302679) (lf 105565599039546) (lf 1302679) (lf 1302679)) (node (lf 55531042054213) (lf 6272640657369000624136) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 6494019610548032061466) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 12483067962) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342723) (lf 7453232278088559411208) (lf 112713432342723) (lf 112713432342723)) (node (lf 128108608413863) (lf 765696604954247194) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 106507) (lf 119856096297000) (lf 106507) (lf 106507)) (node (lf 1333091880732508196) (lf 8633995070778330677320) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129206509461699) (lf 8781325796003048243212) (lf 129206509461699) (lf 129206509461699)) (node (lf 2007267) (lf 1044931881579446308) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 100064887078966) (lf 14026940557) (lf 14026940557)) (node (lf 1958063) (lf 1103489671851704356) (lf 1958063) (lf 1958063)) (node (lf 14698586323) (lf 7453160227091591118868) (lf 14698586323) (lf 14698586323)) (node (lf 3260681) (lf 7305793455477668479024) (lf 3260681) (lf 3260681))) (node (node (lf 32437673631771) (lf 12885426216) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559213) (lf 7305541231908302716936) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 7453223278585886048278) (lf 14832738461) (lf 14832738461)) (lf 3522871))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1044931879700398088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 8191264180520473935898) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017446539126980612) (lf 954857688062918700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167055019) (lf 909801899371872264) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 7305631306099873546252) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 936842192121839654) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 112159514984524) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1103489672254357546) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364884) (lf 6051252713483388846100) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227925) (lf 114362364133444) (lf 3227925) (lf 3227925))) (node (node (lf 8043618172539877081226) (lf 1053947873035026472) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 1044916486537379848) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 765694405930991638) (lf 14967070927) (lf 14967070927)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 909801897425715208) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 909828290536620064) (lf 15906726061) (lf 15906726061))) (node (node (lf 385041) (lf 13422878792) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 134705744805900) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 828755799320117260) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 1071957877524906022) (lf 2007229) (lf 2007229))) (node (node (lf 14295408773) (lf 126452897726564) (lf 14295408773) (lf 14295408773)) (node (lf 65424633159703) (lf 13960151157) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769417) (lf 1044926382947483668) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 114362363347012) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 109962706092076) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 6272586614173472079880) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345375905) (lf 114359276339222) (lf 141302345375905) (lf 141302345375905)) (lf 3490125))) (node (node (node (lf 581639) (lf 10470121500) (lf 581639) (lf 581639)) (node (lf 11544076420) (lf 837769592960401462) (lf 11544076420) (lf 11544076420)) (node (lf 1044945627757707400) (lf 7231790286609372577804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1076488969238724782) (lf 7305658340891777351716) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 15435874315) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 114359545012250) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 936857583540027404) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 1071947978161979430) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 126454307012636) (lf 10134659209) (lf 10134659209)) (node (lf 136352328261814) (lf 134705745313866) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 1044946174157078548) (lf 122610245001371) (lf 122610245001371)) (lf 3260715)) (node (node (lf 6375612447) (lf 102266795671606) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 1044923083607244808) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 7453223280784909303834) (lf 15772442787) (lf 15772442787)) (lf 3162463)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 10625756967207516225564) (lf 109964048269376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 112713432342661) (lf 6494019600652427411464) (lf 112713432342661) (lf 112713432342661)) (node (lf 1071984270166999206) (lf 936845489851465754) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155211) (lf 9328951336) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 1053954470105088076) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058123378647646346) (lf 6493947545257412608012) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1859763) (lf 7305793448880598712356) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 954865384644313146) (lf 11879587985) (lf 11879587985)) (node (lf 26941055115281) (lf 134705745002532) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728707) (lf 6051225691885624573972) (lf 1728707) (lf 1728707)) (node (lf 3195149) (lf 7453376415266868084784) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 14630469672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953542839) (lf 8781280757807751200776) (lf 12953542839) (lf 12953542839)) (node (lf 12913153249393756454942) (lf 828753600967917590) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506491))) (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 116561923440716) (lf 123708011454609) (lf 123708011454609)) (node (lf 113812943986883) (lf 114361558433800) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407546245291) (lf 1071971070859132954) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 134705744773128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724033677) (lf 6493992581253686394892) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307144792) (lf 7453277330577507614758) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161240211) (lf 116554944118795) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 134705745051690) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 7305631310497920057364) (lf 14967005383) (lf 14967005383)) (node (lf 3227927) (lf 114362766786634) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 954875276826345512) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 6272568599774962565128) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 7453277321781414592534) (lf 1843297) (lf 1843297)) (lf 3227975))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 128657491050586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455614661) (lf 114358336815112) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960551) (lf 8191237162221244547104) (lf 7449960551) (lf 7449960551))) (node (node (lf 647199) (lf 14228185172) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 1103473178103300116) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 7453277316283856453644) (lf 14027448523) (lf 14027448523)) (node (lf 1153055660864929980) (lf 8781532975879558823974) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 30238650327059) (lf 774704900767809564) (lf 30238650327059) (lf 30238650327059)) (node (lf 1396180759362191382) (lf 134706147819630) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1794139) (lf 7453277320681902964756) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 1044946177512521798) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682637) (lf 123156845821996) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602263833815416992) (lf 7453178234893030866952) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005126304) (lf 6051252716781923729434) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473749))) (node (node (node (lf 1630343) (lf 954848891969896476) (lf 1630343) (lf 1630343)) (node (lf 88859811120682653817520134) (lf 8486457137089800208438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50032947060803) (lf 666609716570521612) (lf 50032947060803) (lf 50032947060803)) (node (lf 3014704) (lf 1044926384021225508) (lf 3014704) (lf 3014704))) (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 1103473178908606496) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 8191264172823892541452) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 936845490925207594) (lf 3252619) (lf 3252619))) (node (node (lf 12416376969) (lf 7822257242551085383708) (lf 12416376969) (lf 12416376969)) (node (lf 172627285393434) (lf 134706148016238) (lf 172627285393434) (lf 172627285393434)) (node (lf 999920078253801626) (lf 999880487445659668) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391789)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 7231862342004387381256) (lf 14161633475) (lf 14161633475)) (node (lf 13134604253569890156580) (lf 828753601236353050) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 123158187999296) (lf 123705863954589) (lf 123705863954589)) (node (lf 7822338331541218279556) (lf 1044928581165465608) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136355080093896) (lf 909828290133966874) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155085) (lf 136348502523944) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1103463281693196296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 182524098199620) (lf 7453178237092054122508) (lf 182524098199620) (lf 182524098199620)) (node (lf 991349) (lf 936859784173928484) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 954868683179196480) (lf 1204243) (lf 1204243)) (node (lf 3288702993) (lf 1103489671985922086) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 828747003763834900) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 909823887658270768) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 15704342568) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581215) (lf 6051198663690790535176) (lf 1581215) (lf 1581215)) (node (lf 15101321435) (lf 936839992024809494) (lf 15101321435) (lf 15101321435)) (lf 3408193))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 126457528238156) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 7453367386077380771848) (lf 13893165251) (lf 13893165251)) (node (lf 131407411765419) (lf 7453223284083444187168) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 693631316280950796) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1044925282898968588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905574121656) (lf 8781442903887011250214) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 46731190509573) (lf 1117009265149542484) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550856883) (lf 1103492971191943216) (lf 12550856883) (lf 12550856883)) (node (lf 14899888326) (lf 6493992585651732906004) (lf 14899888326) (lf 14899888326)) (node (lf 3162395) (lf 1071967774337515594) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 1053958868151468072) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559201) (lf 7453160220494521352200) (lf 12953559201) (lf 12953559201)) (node (lf 193520556818464) (lf 909828289865531414) (lf 193520556818464) (lf 193520556818464)) (lf 3408201))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 128657893703776) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614601) (lf 5534689831825006821388) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927727) (lf 8191264183819008819232) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187975) (lf 14630469643) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 134705744871444) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 909828289194442764) (lf 13893198023) (lf 13893198023)) (node (lf 1958111) (lf 936859784308146214) (lf 1958111) (lf 1958111))) (node (node (lf 1252030385236402182) (lf 100066027552796) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 101717107859607) (lf 134703328460868) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 7305793440084505690132) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 127557309120586) (lf 3260711) (lf 3260711))) (node (node (lf 8117288054694580748428) (lf 136350985551916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5570601027) (lf 1044919785072312328) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 7305631313796454940698) (lf 6913040483) (lf 6913040483)) (lf 3227993))) (node (node (node (lf 9740205138888510980100) (lf 1053928084040663068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 9150449853951027707962) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 5682272791614206427148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958515) (lf 7453250307880231714852) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 837769595577647158) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 909815093511405600) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 999876089399148556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3416479) (lf 7453367404769078444074) (lf 3416479) (lf 3416479))) (node (node (lf 12416458889) (lf 9150593952646429409308) (lf 12416458889) (lf 12416458889)) (node (lf 12685107379) (lf 5460866824533992112136) (lf 12685107379) (lf 12685107379)) (node (lf 14832853205) (lf 7453178242589612261398) (lf 14832853205) (lf 14832853205)) (lf 3522861)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 738665111585325064) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 747682206444732442) (lf 65428391780423) (lf 65428391780423)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 136352327729216) (lf 12953329821) (lf 12953329821)) (node (lf 954875284611965060) (lf 7305703361494888349704) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16644907208) (lf 8781532969282489057306) (lf 16644907208) (lf 16644907208))) (node (node (lf 42334217674757) (lf 11543863340) (lf 42334217674757) (lf 42334217674757)) (node (lf 129204361732267) (lf 792708309060026376) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082885) (lf 6051252709085342334988) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 999889283538681892) (lf 2007253) (lf 2007253))) (node (node (lf 5570256915) (lf 1116998270033264704) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 134704134406182) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486623764) (lf 936833394820726804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293455) (lf 114361021169712) (lf 3293455) (lf 3293455))) (node (node (lf 6862900449933387776138) (lf 954865381221548072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532063) (lf 7231790284410349322248) (lf 1532063) (lf 1532063)) (node (lf 15101321423) (lf 6494019608349008805910) (lf 15101321423) (lf 15101321423)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 936857583271591944) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 7453232291282698944544) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046280383705464964) (lf 12483387450) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 134702523580428) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898083468) (lf 7453232280287582666764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105565) (lf 114361558679590) (lf 2105565) (lf 2105565))) (node (node (lf 1243039678521843716) (lf 1117012563684425818) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12550824083) (lf 134703329247300) (lf 12550824083) (lf 12550824083)) (node (lf 122059885166742) (lf 6494001592850987663380) (lf 122059885166742) (lf 122059885166742)) (node (lf 3375389) (lf 936857587298123844) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638235) (lf 136347495727144) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953460897) (lf 8781325793804024987656) (lf 12953460897) (lf 12953460897)) (node (lf 141302345490641) (lf 936857584211116054) (lf 141302345490641) (lf 141302345490641)) (lf 3342667))) (node (node (node (lf 1105927) (lf 85771235426332) (lf 1105927) (lf 1105927)) (node (lf 11544076450) (lf 16643981412) (lf 11544076450) (lf 11544076450)) (node (lf 128106595131529) (lf 6124985642184786214924) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411994799) (lf 127557308776480) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302667) (lf 1106020) (lf 1302667) (lf 1302667)) (node (lf 8707655931444491223180) (lf 1071939182538899478) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 7453367388276404027404) (lf 16040714439) (lf 16040714439)) (node (lf 2105537) (lf 8781559997477323096102) (lf 2105537) (lf 2105537))) (node (node (lf 1302679) (lf 116558702215196) (lf 1302679) (lf 1302679)) (node (lf 12953526455) (lf 134703462678598) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 936857584076898324) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522857) (lf 15570960472) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615890572) (lf 864785693166534700) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97322144410151951708749891) (lf 6493974564656153624584) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772475619) (lf 6272631660065350516762) (lf 15772475619) (lf 15772475619)) (lf 3391835))) (node (node (node (lf 9731907717) (lf 327691) (lf 9731907717) (lf 9731907717)) (node (lf 26940786663461) (lf 9150503900445091135552) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 7305586270103599759372) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 7305703376888051138596) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 954863185889493046) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 1103475378200330276) (lf 1433771) (lf 1433771)) (node (lf 6107603027) (lf 6124994653782087483412) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 891813893100847152) (lf 3383707) (lf 3383707))) (node (node (lf 101165137297544) (lf 900814488306286632) (lf 101165137297544) (lf 101165137297544)) (node (lf 12550758555) (lf 6051162634893771505672) (lf 12550758555) (lf 12550758555)) (node (lf 15101305037) (lf 6125057705276382412822) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 14966579351) (lf 109963645616186) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 6494001586253917896712) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 828755800259641370) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p29574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41419550cb805e1072864c09103f642d2863c123006543160f880f0a187059c29d50c1847a098a38ec4350a75034e069871d103a1fac2c750bf80d2013c04150bd8aa620b285dc71d01a542e622c8082a16f044c26880f0a16b044c859c4d301e11bd637a80a6a1630bec1954729903a1ca2857c7ab0e0120ae41587a10f3e0ec2856c7390f5942ae7e48612a153124c27a508f87b2423a853c2ef1fe9429608990a0a1471eb43ddc8490f75428604982f501e1123604a848c8e2f01840698717108e1c0403c80051fed427e082909e89230254248509f80da0bdc078509d81ba03bc193509b8bea20b284cc037014d425e82487648e37034c38d904900f11c8639080d2a12b0ac4193415380c2054a849c1210295424606c80eb064d423e312847ca0bb1c5c0694ff79fee09b2417c84f105e1a123acc0a320ba1d62846c061050200ec03a508ba0921df2844c06100ee405e80b8700a05b12bc279500381f60a0c1758061205a1fb43ac826b001e0014801502d80c21c24399902ca10f01840ab508581b203ac1955083874e0ac41915081a03a0c8a83fc72f0e75403e00a80d3201e1baa3b4c7ed0ed140460499010a0fb03bc27c507b847e0b823dac7930f6941e61dc832a8deb1bd4069507780aa0b2c83ac23f04b91c6638c80d2a0e7041419150718352082a837d04b041541b611e9020a0d7018407a80a300ee41a682487109fdb01b47f6429581160a52833c30d07611e2e427878aa0cb1cbc3a45063903a1d9a830c10f0655417e3b4905d8fda1c5282dc0f30655416608282cf0645415e17b832aa087023c08282cf208541563e58798a0a70b3c193505185ee09d2802c6ab109b1ae441d884f1099206e40d86589fdb0bdc7f6483da00a1d923efc84f0fbd1e2618c83a88dff1bfc3c447cb907e20f238fc71f01a51de642787ca8ec31d843bc831c9fe3040c7f847258e4a2124381504f89aa03c2379c1010de51d8e14b80d3201e1d8a826c8470ec11d5641b8754a0971d24824c8370e093dfe03282831efd411e031815282b3018c0ac504590b21e227bfc03900e91c3e424870e905b1a1435c8f7f1059410e02a80baa083022c032823b20620a5c81fc753207b21243b1503b844e0f3a81cc065206140de0f181ad01a6029437ac717108e1c32379c08f009602ea374c7b501a61bd439040078ea21d6437486f30e021ecc00350358e36034a003c00700f11ebe41b87aea0671d643f687b2a06308ec136502f87b210b2816c07500060542815c04f1f5140a604a9027899e03c2377c6ef01a51cbe41b872e8ddf1cbc41b871a82b3034c38d86ef0e5e05623bfc6f30efd001e00384269fe3023c0e58ff0a04b211c395425584aa09644e8500980c64022811c0751fe7034c7f98700a0430c0c036835304e9407e40e873ca03b0e9c105501b82de14ea7ffcfff0ea140660f48150a02f1ba43958152a02b211c3a8473990921ce2809c09305fe404611f82ae8f57211c3d5500f90921c62806c7450419402e1d384c10416034c7f98744834702440d15009823a401e069871b200b1bbc39781528e631cc440e8756a007054403a90018e563ffe42387009ffb1d1c7fdc8490e49099e04982669f6702547d94ff98de61d62407c84f101d3fde3ac80d30de61c7a133c2ff0559097e12f801d04cd069e04881a69feb08ec13541a78252069a7f9c8470e2d3fc602980ba9fdf01b41818fed847a09d2412c66b0df71bec4124f9780a23e5a425c84b0d711e1e08583268dfb02440d3440d8d3e10342c185248d6b1bf43c342498d3e1ad2123c24704921a4a7e7c3890b0e3f3a7f5c69d0c2a1aca7f4c16106b906ce0c581b29fcf04441184fe18d7216dc7f0884c86c31a7437183610d693f963ce83aa8f2b3ed401946ff8dfe1e541d54fe38f2a1e0642c87809fc3213c3f84fdf8d3e14142c281450a4d3f761d58fdb8f2e1bde37b884d0d7120c641886848f9b20fc3e647dd8fba216439f4fd980b209823c7c7e30fee1e3a7ebc8590fb93f5611385d28df31be43c2834c9fa71a4c7e8c02d005e17a27e7c223015e076a7c4c6871f113f361c486ce9f970bfc15444fb8b6620f441f87f289e313c406e84fa9f370fa47cd4fc9812a135c1f484908ef3211c3bc4fc787060e027e2c6df070e1b3a7e1c7b11f8320743984fbf887a3ef630086929f77038c07480329f731a642f88fb78d721ff441f88509f6b090412186929f6713642484fb189c203c27d7c57f09753eb634685388fcf211c3f34fab81ae03941184fa980d211840414fa78d3a1ad27d2c5c11f47134c27c4fa181d608c27cfc0690216020a7cec06908be020a7cdc09509ae12222e3c5c70b8a1b3a2dfc5bf0b761b3a7c9c09507c63e4a7ccc4d100de113c1f0843c9f2313447c84f9780d2043422e80829f2b01a4268845708793e4e24f84cf09113e4622b84f89f1f1ae41d4884d109e1e5a7c6c6490d123e2e2c3838b0d9d3e261c48f878b0e1b3a7c2c4711f0715547c0c6b90fba3dfe42c884a8c5f18bc18082ac9efb09141544f7b8d2e1aac2f68f7990761fee42787fa857b0af47bbc6b90ee6209c4294f758d123dce324857f0d9d3dc6238855a9edf139c27780f09edb04bc0d04f6b8d2e151c35746ad8d2e1a8c3564f698a12142c0194f6786620db27b2c24505fa09f2354c6970d51) (ReplayFast.packedGroup 6 0x111c1de86b100ee0d9c3808343204a406288bc1270d251d463a88ebca22b028c00282968ea31d440ba90f2a2270da4888c3a7074943ce07f8cbf056a06b46a1811b007e028c388872702711d4604781010ea12c6e42a8e3f01fe43cc6038b1b197e0ad40d68037221f028c886ced10e212c6e58d8ebca2170ba4045831d0e6e1df40028ed1a09201d258dc0ff1636350c02981691b2a3b64882870100ea01f401e843f088a3b2c76b8ed1221312bc883c3e10831441608e9103a04a054a880c107095e02fa87fc3e1083543f611b803b21f70a5c84b80749637018407f81e316360ba404581ab023600e403a87010e061c1c86987f71ff61d2c0c8813b041a13fc7c1c58d1f0543ce42a8e3f21e632fc0d68ebd02ea075442f8751021a3b5a87cc64705c143de020823721eb028c82fd05f052d43ce71f808f02023af43a8c0ff03c60ba4045816f1b2a018c08e90f31cd242fc3a89006a1e70ba4159823721c3436414b47518ea208048708edaa083022c15982370e6d215642a8cbf056a03e48208c07006e3af40b681731b2a350c0f4811d035e028c38890df8e5e411a4f0d09700f121564f090df10aa350c75e90f31cd201541a18b1d06aa0d440bb8d95180e03f401c90191f821c1c03b843f1db2111c7658ed707ce12bc20c50f3850a3af40bb8c06a1bf278486f8ebc87cf0f9c1f28692a1df015416c84b5017d437e1a1835502e636546a18177180e03f401c909980ea400480c49e182062c748208c0721320a147348ebd1dba0eec0b990ef039a073c86f8ed91a86015416c80bf096a1914765852d0622146c4f050ef8776015408181f3017602f411882d905ae15fc86fc6cf219f1ac41b35099a1323af285cc6db1f4d42668208c0701fa42640b98d42a13305b484c8d94a16f0e9418390a78dba166c36c50998072046c0f4908f80ea41ae380905da04a411a820c1771d7940de0b78da2a05f125c3e38834a00705cc8784ff789f2075c27a4fbfa0a221663ab8fc12031215e819842690ab05cc75e483d83da20f239bc2e90e6d1d6604387588deb021c37a485380ca3fda428c0f7206d213e0378fbe800f019c0034849811a423a423c4c5205d20fe043906a906f0794867483180de42e2413c06f216d054e0f28152903f0794801481d810e426240cc2ef208101e6030807880eb018403a407b80c201ea03bc06100ed01f6030807c8bdf1a642f7418f8112063a135c06504d5029e04380a68157021c055429781160a5a0c8c0890321064e04481928853019c214442780ce109a051c087014511e60468478884b019c212442d80ce10b2215c067085509be032826e84e70194139426d80ca09b2138c06504e10556031815482af018c0ab415180c6054223bc08d08ed11ee046847a814b021c05240a9810e02a2290c69b0a41147e34d851e8537022c14d447d811a11f2355c6970d551abe34b86ae8a3b1a6c28e429981160a622f8c6990be117ae34c85ea8bdb1a642f64813907e20c2403c83f100d1e1641f87848ebb20fc3ae47fd907e1ff23b7c84f0edd1bb641b86ec8faf20dc3eb474f906e1d3a393c8370e4d1fde423905c8dcf211c37347b9908e20623d0c8470f711e7e3d0879e8f231e843c847778f421dda3afc7a10ebd1d0e3d087428feb1fdc3fa47e38fee1f8a3e8c7f70fa11f1e3fb87c68e831fdc3a043df904e0f7a406c8271025202641388088f8b209c3e247ff904e1ffa402c85910191fbe42c88048f271e4c3f747db8f261f6a3d4c7930f511fb63f6881e8fd720743f547d9903a1f623a5c81d0e951bae42486ea8f4f21243d3474d90921d3235cc8570d7120d642a86b89067214c35c47a390a21ae2342c8350d091bc6419868487bf1e8c1ef40158de20052376c6ed00291bae37580148dcf1b9c00a506f81f60184837505180ca429a80cc11d00c64062818c1e321dd40ae03690509f97024c7e54ff580ba3e727c8c10d1f213e960888fa48913025424440c3811e030a05fc08f017d09d6036827489170254245448f812a123a13ec06d04f909e6036827884ef01b413b427b80da09ea157c093055d0aa604982a88557024c15542ad81260ab27bec0931ef91ace34e86b28a4f1a7c293462f812618ba21ec06f087902f604780bc8177023c05d40c1811e0302296c69f0a5914a634f85288a4b1a7c292452b8d3e14aa041c06901051ade34e86b69edb02447b641a1812206820cfc091033d069604881a49f3f013c7cf4f7f821a40aa7b2c06d1ec93b7e36e86ce8ec30c1c827475180d2130407883071dbe132c86f47378ec20a5a1b5c28301fe078c11d808905d6019408d81ab00723dfc38088470dce1cdc3a8801521de06448188ff50bba140c1b586a5105941be83780748e0b1d9441b870521d143c65d081af171143be044811b0356063a876c5e5006543ae25784f48ee7209c3b950e981fa3dfa0ebc4b30b8d07560eb86cd03a9439e32482dca1cb43940d681ab18d5439665481af1a61438e32284b69ee71b941c38f72a1c3132486fced708ae3b4286ec1771de5436e0ba8d1ca1b3018c41e472b823a07a438088470e56054a831c11d202f07a407e8065202e3dfa39ed0630e79435e780828318591efe3c987bea1ab1c34869c8470e6d1d6617580f91fea0ad43ac50d1810e03e415c80410145433e08c8150a19b)) (q (ReplayFast.packedGroup 6 0x4746228e59200d3a4636a86ce9cb305a45db811d1552014c62682b1017602fc0e881d309661b3c36986d51cb1313611d82e921c126de4db8c498202041c62249b781fe08ec03282e901163a445d081ab02361d3c5f98055188a163414b82b1017602fc2c384af096640b44db4c3da08e41fc0c849b7986e2e84623852d0a3626da2c6c1e30eca1d9c81e872f203e1d2c38c8191041a163462486d7189a132c8238c3d0a6a2eda748c1e304760ba4025816f22320a5c15882b3017602fc0d4825f1a72361c74c811b1d2e12bc748911f808e146c09d905da0ba1c8a88cc1e30eca1cbc888911902361d3c8238d871efe371288cd0411a0d44460f18d630236411c6e050d78686444272ccc49099a31326b2c0470a36046c698c3d30e5304ec39480148e6f1d4416f828304fe1cdc5f18e371cb23dfc72a47378e6e09fc86b8e891e6a3dfc797473782e60a0c11d817702da2edc5d0811b05d21cdc57bc311052d1cde0f490d885bf1d4411d808b05be03f46988d6515ee32a415a8fdd0e6d442e03a803719ad43ee11d9015209a09ac14d834320c70da41d24d659a620b7c07e875104760ba46b2817319ae392e15a803721f51fae3f585929acb34c416f87511aca05b46ae82b518d6418c6404d5d84760ba440c82970be61d948248d5c9acb08ec1748cd71aaa0ad48749097052d34c66b282df0ea234c472390fd1c6e015407e82e902d235f40f4811d22320ac488581691afa02fc08e81e91caa12bc725803d211d4476835807ca23308ec870473d831e1cf414d4d319aca0b7c87e8e3700aa1d4411d82e91a62046c87480390e021c0c8268ffb052e0ac409c81a90176442e0838e549acb0b7c6b2875084cb3ed41324ff189be0f8421e4d6583e603f488c8055154e359488e8ff103960ac488583a702062d140eb8f2ea23b359488c8055020608ec1748d55023643a401c87010e0641347fd8297056202ec882c1a90271359688c8055020608ec174817302da35943a98ff9207a1c2414b90e9220a0ac405f84af1ac53596081823b05d240e42f98d5d0e021c0c8268ffb052e0ac405d81a91aca046c88dc0390271359681290cf1a0d357607e90e900fa44146b284451ac63e646ae5119a1fa3a2487e817302da34e48318d86a20b03f48748075007a356287ec0fd05d20acc87e47058e0a0acc69c811b21d200e4603c70316373fec09c470581fa08ec17490fd052e1c1469c4a81874a215618386d885bf0b7c07c885519522e2407c817719ad215616f80c50ea22a045f18e5510aa38dc7bf8e5890ab08ec17482b3052e1d94723872f02ea05bc69888551af92a06079875116362aa46228c0700aa2a9c88282b106263fc405d80bf039e12cc25786cf078630dc5d08c470a5a146c54086d30c7d44163a88b1b018a08ec17482970eca1cbc8828c2c83af02f40eb8230a20b05cc5d0811b2209301e11d9119180e2e8288cc2e917e60acc14b87650e5e031408d8c2d220b05b48238bb6a1e70da407783a4963705c418b8b1b0ea13b6e25980be9db31b4c79b4b1b84760ba414b87650e5e03140b581771aaa36dc42ac11b208d0b7e3a8823b05d2215458d8ca917c60ad414b87690e2a3b6c65490e505be34c258dc23b05d22c6c5c482b5052e1d943b4872f0e2a3b640b28bb7219f07a4820c11d208d3b665c490f105be2e8258dc17102ee05ac66b82b504760ba414b87650e5e2c6a16fc03f01450b6e16f86cb05b5215642a8ed917c63b6e0ba8e469db305c4603c173185921563a8885517c608ec603804b02022bdc04782e91db238dc82086f3017e161c0ec86cb1db6433c81e90e3052d3b6e76d90e3862a269c816c25d0486190276dc06904760194174808b10320a5c76d87692059410657b8ed91c6e08ec0808069011e0194174808b0562206414b903d0ed24104867c0650116078410087191cae132472a8e5108ae42fa820cedb205b1c7c0f48d7d02de391a76dc4c10caa03c41838e5a9db33f74820474f84760ba4159874f052d301e025810101160e9c39b82b10de602fc2c3838903b121563a88c0710aa30b2553c05502060b5c0e680ba90ab2e8408d8aa71552040c11d806505d2022c1dd885505620acc5f98055017602fc0d481cd039e05b45db8c471f7e0d1c1a28c45096612bc3678c370a5a1b4c023851b0c7e04ec5408723075640543738797207217741eb882e9c7f3f048234b1d8c8a1b3a42ac11b04760ba414b87650e5e05b442a8bb68e9f08ec3b2874f1639301e603817705621bcc10f82b30096040c05f81cf1d120c5479a8f7f1fea438c4d34c078ea208ec17482970eca1cbc0bb8d55023605ac42a8db6963b011412d4b1b9aaa36dc08d885583d2411a3a8c8551c7e2c6c3a88c071d7a03fc58e8cbf21e60ad40d6803702d2028c6ca87111cd3047488c4b1d8ea2301c76e82851cd203fc1748b1d1d970ac412f43bd877a433a58ecebd1cd22c7488d8d4302d2365476c81e3220a1c043a2820d0b5e16c476b8edb020e134c88e8077007a3b2c22d902ca23b041c21f844709e612bc765511b9cd22c7476c811b00aa078c88d904d052e08cc131511b80721c04391874500ee04ec2a0820c963b3af40d481ab1a8605a46ca811d1db22c7400282970eca44663978152963b3b5c02a8b1d020e02ec05e82d905ae12bc2588ecb0d9e) (ReplayFast.packedGroup 6 0xa0c0f180ff00ea1c0438190d31ff61ae43c88ac31a9205a46d1811d103e3d9c0c74ac3823604e24a7c2eb0476253c01b8e1a929f0a0c07f8ac306d631ac0b48c81023a43f4659894f007a337c678825f0562403440c845b19db17cc30d494fa0fe01d22c6c58d182640dc2c68c13129e09fc73b8efd1efe3be24a7c58d199206b4609820302ea35240ea8efb129e39dc67690bf021a3be2676c11d03c6396477c494f84a20ae416d894e8e9f05a4635458d84760bac3a7827f1b8a00d42c68e9719da00fc0ba8d631ace34c60868fa88b1b0194175823b04fe371400181e30b1a34c415a90e09cd3160c2934dc59c362e24698ccf119663dfc675474f8e9e371474b8d311cd13a5e5c48bb7007e05a45d04e6982ea358c01f8cec9b8b1d3c11d82eb1c362e24676c16f19011d3e11d82eb00ca1d3c2c68ced1a6305d408680351f5234c401f8d669a6331ac0238f9719bd163608e808901fe2e2415a81ad0b1a0a5a676c1751ac600fc675474f823a08ec044820305d6019470d8b8902ea43946e28c6b021a1d3c65990bf1f2e115c66f8ced19ca146c6984e1b81fe06b46dc4dc5847603fc10182eb21ca33ac6dcc2b521e91d4621182eb05be1d447018c971bb208ec15a80f9052e1d9482481771abb2f3c1418b53806e01d23a8c42305be1cdc6648e4302ee304c14180f90ea205b46d14751806e4362398c701096f409486744239be61d4475242df811e12dc16f8eaf1c1a3bb4610806504760bbc04487311c8a078c07d8f15020e108c1408e811e3635745a98daf00d607f40b48d4f023606ac60387f7098203c41838f1d099a132c78c85351e1d357602a803d1e1212bc22d8419189700c41314b53823a03ec0f190890112078c08e8af71d022d4c78b4c078e4604e25f9c79707512d4e22384451e123c3c59bc0552211108e08380fb03c60224177823b00ca023c21180750e021c0c8699015209a1fdc7fd905120720a6c26083310d4a2cdc6d7834d00d607f40b4878301e2353c3ef8307023606ac09d8f1d0dce064428084cd0aa92cde08e908e8847041c177823b00ca00d401e8f09095e02fc158829710321d9481e85f320921c647cc807d08463c3a596c2b121c126de7da82628e6338340448eed05de08ec0328b3703e6040c1dd816d02e636bc6a781e9023a00e478a89b705023a0478d8055154e075c0d4873d06d22bdc1de80ef09a213541d28f0f1e3a0d0c2fc90470e6209ca57bc45508b63c3c78483d3208e2aa67e08014936f07a478a811d05de08ec7df8343136e41ac03d49b7877607cc59b843f136e06a40e6873d21e60ef24dbcaa900ae26da554c103017a12bc4dbcf17088e3c22382c4d109e50ef60818ff685bf12dc16f8ea5165a380c60980fd0e0a352402981691b4607a408e81731c86207c1a18ef903a626dc73b8efd077a0b5c12f49b7a0d64232382ce03023600e43828e430356301c87447059c06046c0b690171b450b7e25b808b05d23a6c032823b05be041c382827f05062fcc5e78c4b00aa1cdc07f89b703a60c4414b8bcf02d22edc08e805515521d94397901906860ef416b80bb0352163216bc2d905ae1b3a0e9c10703a612c405e49b785d22f3c5d081ab023603fc045858d15ed1c1616f81071d3608ec17484b71e9e03fc3828ae5179e3a5c68e805302d235dc40f81e5068a371415880bf095e386c01e80750e0241346b2829a8e0b0b7c0838f4f1d3626dc382816900a6078c0838d5d1b8a0ac405d80bf035207440e984af09662d4c6dc803d062a41ba5a9c0ff103e0d0c8818b53077a1b3a6e2c0ff020e08ec03282e901160a5c3b2903d20921cbc38c807500fa1304001803d087e13d425781531b7135760b48053020e357415880bf095e371407f91031e89357611d82e9052e1d947348dc48e0b080c083870500aa357415880bb017e12c425981d90712438a816c20302f50b7e74d84b7205a0b7c7115105866235961b78b63a08a212a16fcd6502062d8c16f5103807a43663958074a0ff440c38050658062106216fc2df1bb1359674d84b71aca40b61418c449acb388c7a78b639d3626dc5b18169201a0ac412f8d64a01b08ec17482970eca39a46e04b6396c60dac6b14f4f9d3612dc16f8bcf1bb243f40b9816d1bce34746bb8d5d00aa00e4874811905621c0c05d8ffb22093a5e11d82e9007243a487e87010e06379c80a904d1ff601541359039052e0a6c35282b1066202ec1b781a90f1a04e43c281190699359687e8e969a7319148164705a1fa1c140d58d38896f040402584b71aca3abc7068eed00ca08ec04481771c8a05d46a78f170356046c7cb80831e12115c023851b1a623c3a6b2c4b7009604046b28e0302ee390c0f1817502de352477d8da30356046c72c80829def16c41069065208d396622e911f1ded35961748e9b047635940bb8dd902ea05bc68e8e591aee046414b81e521b1359674d823b00ca022c25b804b02021cdc7cb808302ea118422b8d671eb63d147a781ab1ac93a6e3a88df2896f3c5425b8ef89d331fdc80644b7896e388a72cc2b10566097c6f344b785d2012c08080710ea21cdc4db823b040609fc041817502de396414b82b1017602fc2c381d90d9612dc12f845f1d3539663b2872f2221312628d813a936f31243a88737136e05a407f81e300ca0ba40458175176e))) (q (q (ReplayFast.packedGroup 6 0x161c0ec83b506511d461dc82f920b50b4605482d10ea23bca3b4c4ff0aa91d4617c83b90e9e3be2281c235211a3ffc13542d19cee02a416882f90a06385c1dc8e230e9f044c195450385f2140c0f1874f1c8e043c70d474f8a06078c0f4874f05022d0c17c82ef04760ee43a88ca90ed23c3a3a8c3b90a06078c0f4874f05022d0c17c810f06460ac40b6823b05de32047578751035e341a5a1cceb1d123574723474f8a0607ac0f182ef19e21d3c7848ca91cae00dc03a8701202a40e436b8e5b0bf214d4728474f99e21d3c28181e105f20bbc1df8b4299e31d3c2818cf11dee023c0f581e31e12395c0358cb31ca933c60f181e105f20bbc846870121f60efc723474f8a0607a40f181e105f20bbc1dc90fb0e02423403a8037007233ac3a78c8099d70ee417c90591b0e05b471b450385de08ec2818ceb19ae33c40898f2e9e03114421e4cf185f20cac17c83bf1c8e06b484a875099d733c408983b905f233ac78081ad1e1f1d4415883249e03044c0878e54968743ec380910a8a070be47808f0f0e0e1d2c2818281219a0e9c1dc8e891c8e41c4821450385de3c3c380823b209a0a5c15887070e963c5c7238f1b1aaa2d0c2814f1b85f2041402980bb0352420278cc06b03fa03c278bcf0f0e020bbc11d904d052e0ac408282f907720c8a787c10505f2423486683b920a63a22780c3bf05f2433277bcd5d1d113bb603b8d7da0d202923b4d0e50ed232040d68d7c8ed305a43b48cd69d5f05cc6db4db98c8a19023b1cfe30751140e177823b0116019408d8039035601d4380870721a61b9c3a58191041a140c6dc42d19cee02a41688bcf02160be43b1832a988b39146ec47638772385a168c2d10216044c62242d185a21d8a677cbb7185a20660b48cef17420da414d8767203e40c40b68be28ec733c4616473da0063bf238aceed06450b4617c8763012e391438a81fd02de1cf40b381d505a2078c72342d185de2bdc034823b01160194744804f1c8e20643a2820b074e0c8c15882d1052e21dc81e80f109821c6240cd04d1e2d1cf60b787688e2b3914177823b1e121c543b4873d040236dc08e8e471e623bdc799473d9c8a08ec1778f090e2a1da457b80691d5e36dc00c802905f20bbc11d811d0e7a0da47448e4704ba0ac414b87650ece1cbc3a588189d5f3c2417c82ef0476022c03280f109821fdc38c8745207a0a6c14b836905623c3c191901d1af91da60d68e468e2b025c17c83b902ea0c8c87282b1052e1da438a80a3007e010c6ac8f971ac520f60d781711aa91d8e177823b1e0220f43b18ca903c6059c8728c6b02361cf41b48cd719df07f417c83b906aa0e923b1c1fd00d20be4177823b01160194047816f01e2130472381e30ec61c7c85d81a90ed21d2c1059083052d20f6177823b00ca3c247578c8119ae047417c83b906460ac414b87650e5e40641a1817521ca1cf441e83691b8a33ba757cf0919e23abc6db808f00d20be4177823b00ca047439e83691e1e0804799883d1e2f425414b4f0f85de022c03280f1098240d4397901906863c3c7234eaf99e23c24177823b1d5e0ac414b87650e5e41046db4f0f81e2402c1d2483d823a20f2784c1e303d235f2780c16b1e0206a477e81771b6d3bf60f983bf05f20bbc11d81e9023a1cf41b483a506863bf480c4f0183e60be40bb8db705de08ec03281e90ec6335a77ec72d064640f4776c2b1052d1d8e034808b011e1bcc07882b109821d8a76cc2fb06453b5e03590c49d5f06a437980bb17c6014c0d58ba09cef02a473b81131dad3a9624980a49cef39dc0544e9b821e13d274bc5c1046139de17c90791d79391617c8e1b877e0caa6e2c201074936e60308f830fed359e2c186ce9abb0efc17c905899e30ee466fc2f906550b4616886410486098a659c2f9040242d2626c20108452cae2ef8640929f141420648198416435c80c42df87a61092054c2df01523c023b0c1fd00d61d8239bc5f308791cae10680a50de31c3c3a340a985be02a4779458d802610921efc3df0de1108e1838fb086d71c9c38840a985be385c211823b05d60dac15a82970ed21c543b3874b01f2022c03282df0e6e078c0d68e1b041a1c7c3a880a9008616bc26084931e4a30b4797810d08ba13ca1b5c2df1c2e0b7c66b873708460b7c2c68c2d03c60dac3958db7129e07f414190fd1d12014c07f808b05d6019479781d3103202ec05f81a9095e3c9401e906f00ea0e9c38087070fee43ec3a584c1060e083479a8f370b5e132c27c84551e5520665a2823b01160bac03282b105ae0a5c40c903d0e32195476c472b8e56253e0838f2e8e570a0c08e836b00a6078c07f8c4d056202fc3958075007a3c942578f2e86d72d0c1b58d548b1b012c08082df01063cd42308f2e85bf0b7c2c68eaf1c1a3bb466782ef0476253c72281ad01ee2bdc7408b2b18423b2c3a84c07a1a60642595c175199e383472281ad1a9e00fc0f1811b180e40940b790471b5d2bde15b90f6929f3bb47068ccf02ee30844a781731a9d253e177823b00ca3c6c4a7816d1b5d253e0d7811b011207a401b80f521be1c4481a80a50982124c78a811115ee13d23a8c03701ea43d22c6c2df08460bac3a880ff0b1a380c64b823b056a0a5c3b290491aba0bac7018c970476436c07f81b1007e36e22c6c58d129e332401b81ad1656) (ReplayFast.packedGroup 6 0x10f42288d048d0b0d0c0b686910a7214ec26e806f031e20fc17f830305ce07cc1dd86d702ee352c85b85a50daa08c47ef868515b704b437e468583521a4429d832f15b607346bc868495b72de463d83dd18f11a160d486910a7614e426e868b039e1b3c3428da7175e35cc01c8adb02361c0c7fd813b0a36368456fc3e100ae12d420e46858d2214ec29c84dd065e358c01c83dd1ae236746cc811b15b61c0c34286210c4a3f246ca4adb8072320c03b84b3087e13ca342d03d1ff6422409d8d7f0a3643bc6c843dd8072018414190e904761c04381904d202a3fec81c86a5069a1e0c35a878b07ba0a6c09c811b06dd0f7604586210bb63f2456d862515be35ec342811b07ba1b9a56dcadb1aee370c342811b0a3204ea6b1c6910a7614e426e8d63177135e6348853b0a72137434580fd17722de40e786cf1ac712cc27984551779352e0b686910a721b5c6a5483f83e60eec36b868f074a0dec41f4d4b86f61a440b6853b00de14e426e868f073a20fa641d0e91b2d2ad61ea86eb0e0520fe1dd81f3040639540788c87156a31ec04a8643190218947ee891c85331e5c1d5418f8d2205b429c853b02e605dc1dd81f30686035406d80f30222040c08783a50b4a1b5c1b4837b06fa0cfc19e90df031e320c0378d09007e36945dc8dc71af20ba415a81af107e028c223870d1b7641341f090d7006601746c4418f831e31b40438d4b1a3e35b417482b503d2047482390070e5a131c81e8d63053218847e4418f8686063c08c8c9903d2411c7e08707171643a413a8cc0a12f18843128fc9192d063e1a19097031d401e0319006831f00fc08c8c1517a206bc0f482b5031e43540515097a1ba38bc70290e305da0ad411d90e9212e0a52871c2751be9438602e8262a1bf35446688db11c1e437608c81af21b707a486f873b031d436602e8032a1af08dc15b8294a18b1b7436c50958bc21a4a847c321070e192405882e0a1130ba411b82b3052d420e07780dd04ee0074041449b89ae126a377c1e50dde055a840c1f906fe0bfc1d2507f86fe3f2a196c105017d0c9619680db064941e62c380b903bd41c61e78cb30ba541ae2eb85eca0b715f429250558246067a829c699106941062838524a06f041c27b501d8dc63d9e1b28fa689370fa421e441f9ece126a20ac415003e107a80bc8330df619ba806c107017d402e3e88834a00715dc28385269fef1de43fd85eb0cfe14727f1c5070a553efe28285289f6320cc406862a9f5314142934f9d854a3f1a7c1c579090a15aa7a2c57b1e893d9e40287c09eb71fc42d94f4f82c214e27a2c19d0ad93cde3f08f338f9a147a798c83b0d511fce3f887f30ef23cae3e5851f0cf61aa2792c3f50bd53c7634b86f69e3719f43544f17840616e2789c5070ad53c3e0ce8f0d8a1a15b2784c3830d9d089682a83aa842f089410b80f09e0f05142934efd862a0b0277dc3070ccd3be636c8ef78c9a3bce37b8edb904219a2757c2a50c793a5e3a186b89cb702340458e5a9d1321343544e778112021c10381b49cb717643154e5989fe156a005c0650f661ebc7fc9035001609b272bc08d098e1fda72ac08f020603c2728c34100360972725c5871f9e0e24078808f03b5391e2bc85709c8b015c05e4e4380b2098a71bc1111d2d38a607a80fd19a1386e21390af00f1385e0fa8111216536de03188471f8605426c3c5df0c7535762c081de9aab00f422184271a9342bc03b4cf399e63c4c2238f0699e7110c2228f0c99e333cc2fc8ce499df012c05e4ceb8b46335e286856a995307dc094819e988b192425e45d18aca3db22e5c5d10d7e172a616c2f9064d204e05186f10419177608580511f39140687487031ff600e41a281190d3604f21a2c28305de08ec030808b007243a408c87010e061b9c80a904d1ff6414481c829b0d4a0d142ee836f027a1e34280881297c703f414182ef0476392a5a2c50d0aea165c2b54b43824607bc0dd819e965b0bbc11d90f4907b067c0d1812f0ad52066387903d22291d9e08983268e7b179c87643eb8bd21a4a1e6c5850d9d0b462cd85c8841f0fb41f58692815302a4168820f0e7a304c07d8e43079a3be239ec20f05a20314079873d1c8603dc6648ef90ece05d477947679c86380c6a4811b03563bcc025816f0106368c72c8efa8e7b083c86e43cd877e0be43a7420f85a2083c05480fb079a3954723871585f20ee43a743cd81e639121e0c1cf07820f1e1e683c70d9d0f060e685c706560cb407780b909ed0ca6268843c841f0b4407980a9041e2f3c1948c9701ee3112194ce23009603cc7d48e28841f0b440798e770152083c19483c1171203dc5f18c2d02d21cf45db43c182ea05c440c43b58a0a1492194c20f065230b40b48bb7023a0be41dc823b018a1c52194c16701e6031c0ba80c51e5e05d402981d30ea20ed417c823b1b6e047419443b5876a0f045a286ce8ea30b5476d420f8476031c079820f0ea243c45c480f717c63bf467747518ea21d9c40cccd701ee391a3b3c75102d603cc66b883d1dfa36da107c20f174230b406380c5023608ec17c83b910322edc38ad0df018e03cc3b2871486532cb4191420f811e0be411d80c5018e03cc034804b1c8a1d4472380831e5e32cc19484611e663554158832b03560a5c1d387670e96083c2d88f5a8653012c17c86f3017e)) (q (ReplayFast.packedGroup 6 0x37ec15a90e920d2028a2a9c0f5006e1a2c19786910686189457b85531bda378459685f59f6a0ac4728455381ea10840a782b51f3220642f9881a88e738bc6fa8e0f0c4a2f8a1ebc37703e61b5c26e806f0a021a3c63e8643012e162c0b98203044207742c3839d01e213dc7118e051c5e2b9c3128fe112850d1e3fa8834868b03d40308087068a0d1c388870d0e5e411c08c8d251a2634741788e56868f38dc0d480f5006e1374187843f089e029403b8701204a411c08c8d19092a34721a2cd1f1c463814717811905e2154a18bc0f5006e018404381f309ba01bc28083bb0dae1a3c0f4811d208e1cb47e087390e1e1c1c18980770a9e10fc63e830f062e0d141d2859b06d208c40d490da868b0b9c17c90bb1e2a131c7904317806e03d408e81e9208e3f043838075050a0a0c396870f062e43740d7836901460e9415a83031d4d0c5e6a2906d1a750c3e07a80371c6e170427981a91d49047e0f9869102da14ec29c84dd00de063c280834307761b5c0b981770d1e047c1a2808903d20474823872d207a1ce418b8e5507ae0b9c2938313061e0d1c394868501fa401c26384731a9a35b484485f51a791a1603781f309ba395417c86851aa11ca603781f309ba395417c90471f821c1c39a87db0e663fe43968ffb00721ca48748b890e6e3c7c4d38f0a8e6f07cc1eb868b15be1cdc5538e908e6f0f8403781f309ba395417c82e70a021a147418eef050201ec81c843f0e6d1ca601c806f03e6137472a82f906060b9c82387350fb61cb47fd86d70fda269c3948a9f0d0a3ac254fd0471f821c1c07e900700ea01dc2638285087e3b8c59b8e708e533aac3948ece934f00e428d8447027615240d485af04611fb67598ee70e5303f42a9c4c7200d0d1e187868f0d2205b429d834303e60eec29c86d709ba01bc0c78501068a047c0f4811d208e1cb439c83130a9e31f40b98177062e0f5c2938e5505f20c0c7e087071ff61a2c39490b70daa08c40d481cd0d9e2b7c88d8d4f1ab2350c07e803d050601d2187c34303e60eec348816d0a721b5c29d84dd00de063c280868f068a047c0f4811d208e1cb439c83130a9e31f4321817302ee0c5c1eb85271caa1ccc3f68ffb207a1cbc1878ba1188e0e740f983d70d1642dc36a8231035207343678adf15ca30da189c1f3032606441b481a9216e08c2187c06f03e6137472a82f906060b9c0f4808900c6140436b8177065e154c1878bff181e2a7c61483470c4a131c84d8658861f01bc0f984dd1caa0c0c173850107761b5c0bb8b83206a2e246048c1518a608ec3128297061e0c4c4d34b8989ba1a125c1c1f309ba01bc28086d7098e11cc6298c19211217d45fd4ae5808e3122280c09305fe03c218bc11d03d2411c3968739207a1cbc044806303e61b5c55b81a91fbe436c0c883690a9e0e94173830305f22b942808b8b171e2e045c1823b18fa2e2431284c7052e0c5c81a4c7d9f923e6c63cc6450c792e2e08e81e9208e1cb439c81910a9e3f04383808901fa401c5c5803d007231d463384c71f2631aa5c5c0fd00ee10fc7d24ae5a08e1cb47fd80631972318c6698cc5170a335401c823b02761bac28d83d119962b94714844f1f492b968238fc10e0e401c8468077098e32bc21f8cd1199e017424f8416956f07cc2cd82308a03411c7e08707171631b48748cc0868b047c1a183bb0d2205b429c818f0a7605cc0bb8501067a0d14417c30304e90d16280837706f607cc5bc86d700de13743948ab7068a0be44174ab78b2e08c42bd81dc8e5307cc03784dd073a3952392c4470a361522280c063068607cc5bc86d708421a2c19783a5216e0b9c18182f905fe169436a823103523f7c1a283d7039a1b3c56f85010e52053c6fe8ded1a2a38447048e0d011608ec08c80390e491ca60318b93179e2f1c5e98bc517960464046823b008e1c9628d83d50e5114062548f9a829f03f403185011a3234846928d131a3a344401e844707aa022c11d80770e02395c0a786e68a0303f408c80390e4a43a43818ffb0a02380409d851b1c0d140607e81190e4a43a4380803900c6022c11d850107be1b9c71583d51c3d1c9601c8df71be2188e223851b0e4a01da1efc08b0072046403186230c4a37cc5728e2521d20d1c11d87010e061b9c7fd813b0a3614641ef4345991a323c62c8b7b193a2adc645909706892de6096837d1593169437e482f868607cc36b868f074a03c42cd836906f60df404a82310c8606a4417883f8232047462c482f812a436c6468c9d107e325a08fc34303e60eec348816d0a721b5c0c7853b00de1374347811f105e321c63e82f9074a03c41bd809518f6190c640883f8c4a23b2417c18f0d2205b429d806f0a7213741dd81f31caa0be43428db08e4b1c9409d468583e638dc0e685c107ae1a2c74884b309ed17d60f983d70d16015455386d505ae1b3c259900c8b7b166c29c43d78b7a073c118411f868607cc1dd869102da14e436b818f0a7601bc26e817302ee1a2c197883f05ce0c0c17f868519fe315c6808b911a1a0a0c07e85f5046242dc2e185bd06ee0df43678cfb07ae047a2fac6d71a1a1374345832f037a07340e78cfb023e0f5c748411f80ea047c38143d7807600f467e90ef1a09047e045823b00ca2b2403a8701202a40e42f986a50bea0d346858783105e047c37583d107ae) (ReplayFast.packedGroup 6 0xa412e4671917226ac338836511e919c64d588bf123e22e42b989b510f2243449f833103160dbc3c886f90ce21ae237cc8bf123e22e44d589b510f2243419885730df224fa5e7c58b0aad2efe19582da96c71bec3344ae3812602441b98ae316c52ede1c3808f0032024c0148baf84c60b8a3ffc8330ffe17aa5d5c08f012602446468dd10362344a5d4c2e101c203541954ba1803200a41314b8b953e21a245cc91f117e053445c88690d460cc41a68b8b0d5520964128832917322e445f493d831624f245cc8b90ae6053434b86f70d721e0c3c8836f03162e6c4804573812a02442b94b9b8d460d325c8c5d90bd922e619888b8971f1bdc3c146f98316053437c4b8b8d6a211237cc36f0df21e325c4c0270032052a5c1c6970a8621cc5bcc18b1ac92cde2cd85cc965b13e425d4ab5812a02442868570927300dc03b90691039247e48f80df1fbe03840478091074a0e2410f893711b307540ed813311a715ec34b88d311ba2ad446c492b9256150c49c49439266150c4a14af791fe150c4814937811e02442c0822103b5247e06f80e115ee3f7c0478091165a080c10f816502da077435f8fa7126e247c34d8fdc965b023c04881d503b605a435f8fa711e92bde1c483a495cf06c40d58c9895bf0ac407080d5064d2ade37d8832956b150c27f8f330f452a9e805851c92231a5c74448f7922223dc54fc6a3135d26d63718fa6935f1a5c80249ab81be03841d245738a1a16942b949a79c3206bc66d492585fa091413b4923936a26bc1fd89aa923b0a4c425904506d92456125824d0d2522c611e8276915b40341c580bc88fb130c1ec842d214611f2455c11309ed1b9e03282350dcd22961f08f008647043c1e483229037131c1ec85f90859206604684c50fed1fb607e8e828f73041416480be8e6f07e41bf819e8e53043c342c1f301e119661e483248beb043c2f7c1f501e1154e26884f488e707cc17c83bf07490f7e27f855687bb17c47bc86aa831f01ac0c743af8bb217ba1a7c50101e202441c04349862a3e3a18bc3d9098611146a484248627190c3228488861f15343ed870a831f01bc29e414f89be1b6208fc111020631b2066c3490cfa0d3a054c55108ed027e312847881371a3c34881f3068605dc0b9816d0a7214ec26e806f031e1b5c5bc8501023e025c2d28c7d019a026c5e78b93178e2f6401f82f10c4a027c0a7830305f22f145e4823b01f20ad482f80a6813f1374249849517a20c5c5e5409b82ee05cc0b686910a7214ec0c7834303e60eec36b8b79023e169434784dd00de140463e80cd061e07a408e90470e5a40f439c83130136001401f8b9b17522e841788625075e027c14b409b83d20474823872d0e1e025c0f984dd00de14041a183bb0dae026c1ee8ba1182643c486e80ab06d20a4c1d2830301510f760f4811d208e1cb47fd8343075e06bc09c43af83d20474823872d0f7640f40438b9b17520bc431284c708f2401c00980f905362e741b4834585f20e9204dc1f309ba01bc280849301362e8424a8ba3173e0c5e2e0844f09e5026e08e81e9010e43740d78369074a0b9c18182f90136303c60980f908da401a04dd0470e5a1c3c81e80870136028c80382b508da308204dc09b01f230845ff847104760a5a187c1f309ba01bc28083bb176e2eec5c88bbf175e2eac01f811b035e0bc431284c717721704187831709261254279844f17650c5e05280ab01f20ac45d882f906450c3e388870d0e4e1ee409d86590a3617cc7cc8bb2819b0d0c0c7811f019a0c5c0f983bb0d2205b429c86d70a76137403785010d1e05cc5bc80970b4a31f4321858b068a0e94078859b06ee0cf411881dd1fbe1b242c383af06120b8418782b5115a22c445588a50d3613fc7c2430f846213746d18da5061e13cc21a827c875f07cc0c7869102da14e429d80cd00de137428083af1b3e1c546d243af83e6063c1dd869102da14e41a1853b16f2047c0b980970b4a033418b83450b3608c41d2837703ba161c7ef833d00de137407886d70a021a3c63e8643065e080c1ee83490f0a1e641d783df0c4a36bc8158d9487bf36d48158d9c875f0ebc48e43dd81ea00dc04383bb07ba0f7c68686251a0d0f7e11d86910a7614e426e811b07be36bc38a8dc087bf01843128db51b923a6c21f844f00ee2ad46de43dd923a24cc1ebc69b1f1d0d1607a80370d1e0d0c0f983bb0dae1374037850118fa05b40b9868b065e1a44173830305f20d146818db51b5e36346cf81af0c4a0e7457b8b2d0bea36021a2c3451c6e06a41878d071b460f746ca43459a1236946cb81af07b90c3e07a803703520c3c388904900ea01dc141843f1f4a365a187c0f5006e137405280a3092a0ad46d08da5089e0c3a18bc68f0d2205b429d81f3077614e436b84dd00de14045bc85a518fa35dc6bd8d730c4a2adc1eb83a506060be46b88be31ae9053e1dd81730d2205b429c81f316f2169429d806f09ba162c10183a501e2166c1bb823103ba3f7c2c38923122a249427f855707561e7c3f240cd868605cc348816d0a7214ec0c7811f062e1a3c0f983bb0dae1374037850116f2169463e8421065e0d1406680cf156e06a41eb83a506060be40a784731a3a38ac05483df1c19053e21084dd1bfa344c6f58e05029e43a422787030e1e0c3a239c0f5006e11cc2a98d251c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x98c610887d181e309e13f82811849308600b802304c6035c073832b00da01a46058e6d1d660a1443e4c0f80d22fdc74e8283181d30660378f510bf21b5c7b04c158632304e34c9016981f039c00b80230e9e098c7424bfd80de01ac282853a97f703a406b861509f12fa63a78f2297c709fc6134bd9871641e25d7c6db0d652eae07380d706552e2e2bd86ce97130a0c1408e7a9707004c2164b2b802e008c1314af790ba3d6a571c0e901ae13e256fc6c7175d2b261758852800f001c136424f8d1a1a441274ab58af6077a554c3d3088210924dac23513570bcc13649a78b0a14924a6c42701a209b24a5cfbb087924fe26f843c9277177c32149378c0e22c2499c4a707c61222498c11b035e0642495c2ed01f240d22b2c5650df9249e1c88ac89243091c13a491f870a3e1a0c9c55103250fc628783f10d2524762b38f9a921b0bbc139490b8af211fc67549098202020a481c2250d5d24062e4818f1edd173e11784ed0b9d23fe1c581db1aba23f609186fc91431b7442f8b3702ca228247dc833101a189a47bc06b00d208b40bd48df91be095c43e48d990761fec2f547dd8fba06d244fc5050d2522661fe88958bb217aa449c5810b9d223e33e86aa90d307cc280485d8a820ff47fb48378d3212747dc86f7057220b6410866e893b20cc3e2849c8ae7193c2ed86268ae30e2c32480b905c111d600d90ca88df015c0614335812a024c595425d98023ae42218eba826b09744da861902690cce7518ebd0c4a3b1a09ac099070e097404a808f01260cd409a83330c8e190444782e105c618fc2ea830904a21934335840d0bd90cce44980e301c22254333864f1e7904d64848099070e097407180e1012a024c09a8ef51e6a1aac41d87fb0666199c4a586251e790cce04a808f0126191c320894905c6175412885ec826b0384014827501320e1c12e80e3066604d42378666826b03840148275066604d479e446f826a023c0498647120e0b84171830904a219ac835840d8ffa208a09ac09501261934327813512150cd6070802904ea09744a6890d11320cce1348ec4826b191c31f4099813204d447b428f8d2e213204cc099026a23d209bc5d70d3220b209ac6e304ba3e9a04ec095012215ec2b7409984ba19c404a889f081a15cc54f8869120615c448f88ff10ba1a5c0478085012602440c584ff0d72212c3a18fd7100a39642ab809911fa02842378c8d18ee06dc0da828f026e04d45548836813313140c5885d011e021404980910afe21dc485829308ea32346b98ae3013202740f68681066a0ccc31486eb0ca61c622b8c5711202062c04a808f0032024c0488dff19220a4c05082b7121623f469c8de2914314142de487989d2174a43bc095011e00ac00c8645127d1aa63e8851c8ae7221c46e440d811e024420686a910ee0e242b94877881a2e2a354c6a90b5e21da439c58709751aa635486a30d2e22844394877811e02441c4821f11b11aa62d78697011e024443483890d522bdc47f88350fa2087c0ed81d50af604cc4d546a98712023c04885738b0a21e2206c89f0d2e09743388093012224dc2b988ff0d7215c43a1890103161414354840d1c0e0a4c485440d8a0a1a7c04780930122326c70380a1056a0adc47e8e111bd2160c2068645078e3e7c0c046a98a8e23ec20688fd014206dc0da8133040605f22b9c1a90b5e1a5c19886f710761aa43568573170624aa354c67104ba227c49b88770d2e1aa43d187fd012a024c28285390dae190c31f85d50d923c9429248778d2e1ae43c88331035224742b889a710ee0dba48ec91d12651aa63518697011e024437b883b0d52151c49889210ae2141449d840d0316249c0508c90934f0cc448e493784ba150c0478091134e24da4a1cd2b1a2e06b4632493d8aea2fea469c6971143150c744436586621a8c0c5893c84bb0d9447a825d11a62a7c450493f897a12ec274841a8fe71fcc2da48d3877222e6047809317420b6a12ec25d117d221e1c4808f01222f62442c6a30d55217e2be8fa88df3349c0d68c5c84bb0d9447a808f0126024446986f91172097442f83bb17562e242b88583110e22140c580a11919097601482b10032097449f80e1005209d404980911bbe39841dc89431ce524fe070802904ea0ac406a8093156a24fc5fe8285064e3a8249fc093077224fa55ac17702ea2eac433494385062fa40bb8ab49173038415880d5064e1be41b288f500520ac400c8943117124f649e836e9287234c14986c9012a024c4a1863f0cb626bc484c6a30d4224224a1c697121621dc35185770aea250c744493f850209fc60746f986ca23d4469893f0df12ad60498e7317c60c4442f493f956a26bc351893f10d11be6158801900521be456f88b99826097445c46f981c20ac406a808f0126024464686f91bbe0ae41938dfc9827023c04882b70566323a5fdc095012216642b74bab81262eac5fd81ad035e34a25fdcbab011e024c63081ab19412f8e0478093195a06b4719493d8f1a1f2c3554877927a21da5ecc581044e076a49bc6970a8620d43d187d11e55234e1c4808f0122087c49b81d503b604cc0a288d2968b11c42aa451f89fe147a4d5c51f09fe24022b8c095012215dc2b8493f8316240248fcb45120122e60478093012232246ef82b51bc115c6283857090f3087c0ed46f98032) (ReplayFast.packedGroup 6 0x1a4487817a926b1b742e9492981fe401a487c069179a313a168c6dd05a123961d885b90fea1e72453c0e901ae43aa0bccc43179a05e21e5c1e5077b046482340bb83da411a02fc0bb00de017c1e5843f19a22e1c571405f879602ec27d8133087e03a406b806f004a005c487892900be3c442e1806f077a333407a806d1d5a124c4538703211a2cac73f48a781ea01bc01c80210e1e02940538b2b035206bc73f8e0b056e229a02fc43f125230841e584fb017601bc02f88e5077a31f414182eb21d21c0480a8b2b1d2a08d4676826c91cb01bc21f80e901ae005c4728f53126a13cc45685c69823009400b849f1f260986801841680bf098407e890f007210fc037805f18fa43a4381870f1656339c01280171822124c20c405f826603a406b8025002e017c2e1c4f310be105a02fc05f1656170a02fc49f092603f401c80750e021c0c3878b2b195a0bac6088fa500bd30460378023014a029c0d78cff05620ad46f2907f1ce9017e037805f19d233940f6881884c303f401c806f087e01b403580170046364c1418dbf00ea1c0c38783bd18fe32bc24980a705620ae41308d84877b308407480d7002e0ef425788ac981f0ae40514929879602ec0378bcd12512f8618a83b0979b303c5c3c5c1031d24d621f806f1ea6222466749299ea2111c79f490f87922eaa472cf53095e333a0e6c1cd0d9d229e39b8eea82f313ec099806b00d205e2437c59909f1170e653806f11ca12c61408e7e87972ed427d40bb80de01a427d8c2b01763102191c1b101ee029205dc0bb0a2e01bc034851b190230d205dc06900de01ac09980e5004224d41918b8701762f340d081bd02f502ee034806f026624d41918b87154a10fc06b8017114e02f405d8bb510de12c4324806f00d614f462389290316243c1c186cf0796170c7d544b180de01a42588c3e90df311c4374bb580d201ac099817a914f01a4037806b176a04640f490470e5a3fec1918b87026606a409d8047008a30d45f888a702f5245e2c28fa8914f035c877806900de2a940738025002e073c0e686cf0796416460f8fa9122e105c05c88a6864701a4037806b176a04641918bcd03d241746864323807e01a4037806b176a046407380e50042068437e81a902761c8c39390250e22411c06281e506fe028c5f08c1105620ad41918c1e926b01bc03590030a7a165c43e892d925a151c49a4d0d807e06bc09d4d098276341e393873a9937009400b857d193534160d8872a9a0700fc07b836a9a03160c2964cff8572029a67ec79f075133ee3f587b084d708d41354ceb8d2214fa27dc4fb19ab162c0c74cd381fa0a0c17587f7200e1c040018074878b1b9436783c50b99310e0378c4319a33cb42228f38999f3d0c2238f549997110c2228f4c998b11147af4cc18476214a65ecc2116ad32e61779038995f03a406b84f4911303a406b88888a070bcc1408502922f0c5448b4cad994e03f4037806d1cce32f401d82b9221a2072653c309050623925f4cbe91eb9326e2bf8416988701a4617477b8e9a1dea61dcc43088230ea64cc441183d2b2613f8ac8991f141482d44fb89f6321e2cd818e9843009400b869f0835222625684f489f72ff427d887d128a10fc07480d700d224b42a28c2109f621f44a2892d0a8a222421f8bfb088610fc07480d709f23d1a641c43f0c3d2e962c183b4911313ec5d280e901ae10fc27c806f00da01a40118ed3187e390c4448e9498fb01bc0368ed2974b2e940378c7d1abd320621f8bfa98fb01bc5d28d6118fa303a5d2cba509f610fc6408ae319062cac69d4c8380da3514444c281111132065d284451ade35a463ec06900d6314e2e0817a974b01a45d28c53087e2b8c5d14c5380d601a40bd85c1174531263d887af1f8240d4004904689f716bc27d4c2189f2313a27dc4fb087e03a406b84f918413036346853a97c72f8c6064c2190fa01a46298c4e90a3022442844fb9892111427d8c2098ef175c2f54c2198921114610843f10fa03a406b806d004613e47708e431d3a0a0444b4c49887e21f46248c538a8e15045fe8934989303a406b806f09f23d42610c43f01d2035c61084f91ad5311e2c18fa8984310fc43e861e89f713ec3574c0f887e2b8a5fdc025002e106a1b5c1b106d52f065e08dd7035e329a5e0c1b103563252242c4850c752e5632480b9097d1ba6374842c97270f6423b4b7d83d240225bdcb7b172a2ddc0d68b9296f72dec5be81af17812dee0d881ab16f50dae052836b02752c0600980051c35251e38087ab0849246e1b190b892330c641d849139fb60ec2482c3d31aa92396037806d00d2301446fce67050a3ab243ed0b9203a0d8c607887d17fa233a44dc06f00d614ea43ec6db10fa1acc47280e701ae01bc035832b11360c6448c8541122614ec30a88df1235226e07480d700de01b40358eb109f2226c29d48df8be6039c06b832b0c36226c18c88c09137005c01182630a2e03a406b806d00423ac4731845b09ee237c755851b1a7e052c7c6889a91cb005c011826301ce035c19588e505020a0c5808e8317f6241447c8f8f123523e67db906a91cb035c073832b00d2005c011826311ca2fac5fa8bfb11f209a418c891a91f30c6447c48e580d209fc6118bfb11c924164828269128d239645a826911c9303e80e80e701ae01a400b80230656)) (q (ReplayFast.packedGroup 6 0x382e7c083de9c1313fc7b8481d8b4a2072703cfc90a6d380618683a89937326c5168a590a82291a64dce011936151c5114e01944e151451f4b2d811e025406a80e3165937ee04880291b6d37d62468df189b2136c6df4ded8d2e329a0ccc3851bca00cc0cc8db69bcb0cf419f80329bc7024404781dc9acb359425e42ab85ea0aaa09dc13b1ffa08326efc84b1fae3dc26ebc3e30915372e4a784f89b3f05146cf4dc98b0a0ed26e3c1850ab536166c280f09b8715046cc4dc18aee41026dfc6db0db136f628285368b6b081c2da4dbb8bc61a4a295c1c10a5536de1c082ff055536c612b8d6c9b5f016c20c4da78e823f926d2c6a9112920061fe88990d531aa44004da387de14da6d0cfb71129367e10f81de950f0ffc1fe8a869b3b1a6c7c04d9989fe36226cbc54314e1365600e902a86f30de460c4d938bae1a847bd49f78d4227da6c8c54314a9362634d8aa69b0b02bc10e81da9aff10d429b4d7b8d3240126bcc6a10d550b0e7bb82c29aef015405e4d75840e3f726b8c1070179148680585209adf0fa426b848a91f7193447d4d6d8bb217b67db85ec91f7176447d4d69899e13e26b2c491099e12fa6b1c0950a4a149c1f190c69ac300bc2484d5f8ffa22526aac6970d32297a6a8c2f5055d353e3ef8f5a9a9b04340414d4b805a1bf26a4c4eb01e1351634e86e10d9d350e28780329a7b0fd444a4d3b8dbe1b6269cc4db06020abc01884909a5714440194d2982c214f2692c15d0065348634685369a3b07dc68bc1290341345608884f89a2720ec3574d1189b634361f884909a0b175c3ff4cff80660cfc67bc5110d2533be7fb883a8263058c288813099db007c1314ce9886a3082673c02301ce0aba672c32105c9335627485c8844b08943564cd18d2e1a6c5234ccf83de03c2463c05d05c91bbe03186ee804b00944634ccd8632405a665c26305c932b634c8cac998b11543098618997b036c06c82af005a067a657c1ef046132b62ec8fb0994f21343574c9b8a82150c5164c53840e0d1a47fc58111fd204e07b88128eb301943ac4ac981fe2b2247bc0f711ed2b7e3618ade9257021c4954b9581f6083259bc1ed1b6d24260878c528847023c21144fb8c8e13ea475c11b1a19232e0208cfe9193332c667419383d6064a44fc69f113d1ca617c8728917b1b7459b484989862122423c067108d22b60fd8888864700fc19148938b0e2e5243bc57f10ed20c608388ac903b15ec7874751820e1d4240bc10b1061205607a881c902317e4473456583f61592407c6e11f4d1f0602589088ba307ec2e841d380a6074a3b8c2fd1ef918ae3158771017d1dde20c85248ee3007400f82ab01de122a003c5f9000d1dbe2b68691070118ae06d80dd055600c42454499844e224a1bac23d04e90b067bb82c0857f0afc24c88cb0c920dd224cc8e1057e023404384990f82201472d88eb0c8e0dd644e831110fd0afe35e887f06ea23cc15f88eb0c8e1914653889d11c2232c3b882570ffa41ac2f8862b11cd0afe64d88170eee1dbc15f88e68edf326c40788210c9e19aa15fcc9b10221ff41ba88f30d7a0afc44e864911c2232c2ec85eb0c570fec7f588c8857f21fc043808b057d157612b88e086eb21fc044808d0116157440a8393116e1a8c355883b0ede1e2c65388eb0c561a041c883751179329e043808b0c8e227415fc8e104ae0afa40ac8110f960e4c318c6ab0d4622da2aec6bd0112023431888eb1936204440a880f0f961f8c41086ab0cd619ec32686d90b4a162c2ae88d69937396c470463190fe02340458647064a2274470825f04ae39cc3188e809903095c8354c7f85ee09ea63ec02d0036098a629c3c904610346068842a86270c4c31e435d8d220d72621d00100ed31061e984289857041c0604b0189b60c0431b8666800f2c04003490d84762432610c50d0b4a14da60cc5a51e19304602c814a981f15f42934bfb8226043c2e54be982160caa5e6cc51198a3d4a4d4c3ff07fa26a24d5c03713552eee2f8840d0cd515960978564884701a408084229773012c2308908976b04046774bb383f641525d5c69307ce2e1e2f1803295c7180c49f49ab81ea443a493c12f0ad21bf246fc1f906fe0bfc1aa8129074a1bf428689270a6d12c646f8283096123664a8895504ae259227dc2a505b905e635085d711b21aaa02fc5f913550096035843f09f6017c0bc8025088a371c571806b02f2017c27d8025088a01a46e3813319aa314c6e5402580d601a40998bbb08822ee45d98025031e01ac034813318a52cae2c381de959306c460749458b0614aa496c1bd017924a60de81a0921f13fc28e48f7807e3412453c23515910d1e1a385b89113159c0d046e78d1214fa1e2c1e5125105e627d811900be04cc036890f088a24b40bc8ee111ee2eac78f90e905060bac3809025202a2cac74e823504da02ec60c8f5c82f324b427d890f023233542cd843f00be11142218cbd02f213ec0998f4b1822229c4448c9b078a017c27d8039088a039c0368ee519ee3d645f4808707b243a438086e716563a7a496c43f01d2035c27c890f00be110c222843f1e8e2ff45fd490f80be13ec0998069121e11044a28c39190e009621f8025002e24b45fe8416928b13ec4878133176a2e1c21f80e901ae13cc496cc4710fa24b42a085451289243e27d813300d6) (ReplayFast.packedGroup 6 0x46c0f18190855b111c24a8eec85530ab4154824d0c753c8e2d881e717293c8609488ac8c4700e43114f1f87860edc3674f1587a6110428d84009e23041c26784a5017a007c2444f0f81fa01e2785c5df1d5d3c1e07a803721313c062218f489deb16147e64eef8f160dba775c06f00d614342d2853e86970cc41a54eaf8c8e3aba66ac57f19a92b2601f8ac8972302e45c84ee78b0a3c1a24cc6e5093134e631b8d388847080421144fb870613ea465c0f91195215636d88549ccf15d4733419b8af6066a772c6e10331075e08381d68783041c1e04c4980c631221b5c03f06d5215e2fc885700bd3b8e3ab87071db701d4002826c8a431a6c2904ecf8d321bda758c321063e03c2450c57d11413ab62cd85ca9d571b7485388bd072e0e5426a86cd01e2044c1e7441780b6105a753c111209d11fe23f856a9d4b0e5c1ca80f099cb02b46724ea1811e025425e4e9f9192315274dc101017d3a4633881809c8f036410e8e469d131ce43814e818712089c6ae45078a0e142c37e4e758b0a05146f14e73824e0772738c1ef0df9399e2cb8f0c9cc314145d54e5b8122024c1c04d4b9a960aa2723c6fd03b5145604a8e468337066c28a42f585ea0bec31e4e5785260db2711c0d91c4539460fc86fc9c8f0f8c0194d2582f601ac6924e3785fe0aba6fdcdfb13ad38ce31282969c5f0fbc2444e2b9fd20c0c13b4e1f89ba10f20cbc1970ad934f66e4869297db04640f29006971334f45f68b891cc9386e100853c9bf728341498a649b930ce46e44dc380ae44020adc15b02f52e1e2868b869a7b370c69e4dc9867600ca279c4d309e5334e0328cd29b870a1413f8c009b6f30cc78182831d893616288833b0d2508560ef81dd042a1bf26a4c1611e9e14f4287843c90e702e44394d3d9d522e2460d4ca786820f9a5ddc125222d2e462c38c44970f15ec2b543f38a1e0fca095c693025614ea47fc0ad03b5085e10b80f1015a23fa28ac5150ad92bde50f831913312a4e2ce85ca95230e2c056832105c12a3e289848a9517160411088bc950f19348534a7188e223ee34c88fb214d28d627f8f370aad13b63708f6689cb13b427280f0944b2a7c53849e58b0a149a4e4c3f508cd26fe34985e18bc22e1a05acfdf01690b0602e8264816b0b0452980b5058229042d4c5431bd902d616080b515220e4405a89e50d362a0c7c7830d137d0b061c885a90582273a442c88513e50b0616085a98b5227242a18699194d27563f19052939302d44eb80b507221a644e3c349143d20ae2d586d88b5316a41cd89ef0d32383a3b7c14d0e39103620686ae8b5302d4523440d9ef22e4205ac40d016a294a206d01d016a0b044e7434799fa200a160c6991c3d06762a08af683330d8c7d340e9862a0b0205ad01d068e02d40ce80e9143227441a4869b0edd03a6074840d03323f7c4e5440d8d320d22074cfdf01d1067636d869d123e161c1c2819d144a28d43488e471e8a025425485a9073a076c43e821d01e10cfe415866e849f1034337419993aa27344e384ff139227420cac85d1db503a65078a1d142a2864509854107fa13fc6d240b5868e02d412f8325073a2ebc30a86db1f4e02442c3839b070a09ec0ca80e909c616ac21989e30a6e05a40b7816d11be143c12781df08ca015c0cc4195975e06540ce80910db61a7448f837d1a1a21f419f883701e212d422f821d0229288e2ed86a50c9e12e613485fc867f06540488587070a20dc511834e816b1b6c1a38587070a2ebc7d3881d14722a1c348833d067e14ec0378455086211447e484b9011e02d4019442f885e0fca543c587070a37ec6db838100460bfc1cf89e31b0928e60b4816d03b128d62c38a25070a37ec6db838100460bfc1cf8d84944b169c23f856e944702bc25c49e38b5610cc29e483789c635223e6c4330ccd0d1e80e83468a3b1f341ef43478a3a0d1c3b7cfdf148114761a3851d1fbe291228ec3470a3a1dbc1fd87c78d32368228ec837068e147440e8a248a3b1a6428e876f07f611c4817476f8d321e8c3fe8a2f1a7a372228ecfdf14450d1e41b869d0db60e143b78347151e2a2c1fc85411b322a1c54943478ede1a6c28e8a290a820d1c525451d9452147451a476f8d3a1b6c1c287c714722eec543869b0ede278a5ddcbbb1b631a6c3d187fd11312eee34d87a30ffa288444ac3ff112928e63e38a38950f15ec32586ce9473207450a47c78f8e2a1c6e18a2a8f8f28e434d88350f8e28841ff849788e2125a51cc54107fa36624e4c541100120de80e869d0db60e145d786150c961b3c2c2857b106e293c51e869b149627346d8898e906f20dc5228a131482272c52186990c9e26e241bc9c9147229744ea83ff106d272627f869b13922eec7158e1b13a138ae34d83ff1b412eee4c38a19138a286c1ff831104ae193c5dd49c993922842714c6991ad9388e07684f29c3f0d2450b49c98692272270dc9b91f0a19342c58dbe9a9f143c21883f293470c5418889a28aab353c2aa4e1989b21232335c3110cd5385628786929c23133c2464e019ff61eb24dcc31510491f363f087cd121d1dbe37b87971c0226e235bc3630d6d18ae18a866a868f1bdc3f8819d0af60e141a385b30406162c0ed876f0c5615ba3e7c4d909151f1642088090bf9147627f84710a820fe428e84970f8a1f3a707c6a32009))) (q (q (ReplayFast.packedGroup 6 0xb9408385008d2b1ad41a686950a86237e54f89f28d2b1a7434f8c9b027611a40998183069a02cc28d899915ea0a1434e836707722ce22d1c69d047a150c1eeca5f1332095c4eb423d9322294c12b89ce81670d3428d8133027605ec34e869f02c202cc12f8b0f160e08f464d845b161508f636286bb0ba6116c89740b3869a146c099813b02f601ac0c186c50d761a741b3910f0166174c2e684d303fe3ac429a86bb0d8a17340ff806b0d3e44448978b59161e0174625841a816704cc09d817b0d3a060c1a6851b0d3e326c35a80b3047a296452989f30d460f7211ec1a9026605ec887869d03060d9c28d806b0d8e1b0c3448543222e05740af8537047a2ae468b85a31d62237c170423d8d3a26640d4910d15ea1a54583904300aa098c599823d16b51a5634e89990352015c22d869515da410c1318af1047a0a0c577469583521a1c34e86950d8606ac5748b0b1ada22b483b864114c92bd6551845b155502ce28d869d0166258c2a1896a8167443c34e836702661b1436381df212e2f6405680b315e91ad6099813b02f60d3428d869d0d3e326c88d8af913e629643518a53084205344c8843514aa09a42eb85ff0d6a033257cc53515f12d6e1418b1695eb01ac3448537226a2c1c57a8aa316a241dc167826301f62c9c599823d088a0ba46268b1722622d6a89ac6c70d3e1b0c20e803104c60ee446f82dca2670a0400348798d8a1aec34e85d310f212bc30f8b58a2231aec36285cd0ba610fc8859111189a0b9c480830315f62abc5b08b2316ea2cf407d91318506001a1a6c133027605ec1a6869f02c227ba1a6c1330276060c0bd814d0d3a1a7c1a18367148e1a8c35588390f021a7c34e8a470d460d3419883911401202e34e86188d6b1ad4405500ba01601da579c0fb00ed2406343869d12020c0c662413b8276146c5798b591f2e2db2579c13b0a361a24897845908be406c59f436b8d3a1a7c64d413b8d3a1a2409d8af315f605bc29d84590c3d04ee09d836b02de2d345a48461225d0dae344853b0a7244c43e0912f158e2db456e80f7021a13cc08c849306d544c622c845716d944be34e861e95b3013c131823f04be1b1c36187c11f3e0b8255ec7ab0fa904ee36286bb0b5e174c897813b15f63dfc576413b821a44c485f87c101062c1455e803502de03dc0d8813b15b144be36286bb0ba616bc34e8045225e44c43e0861f169a2b1c0b780f7036204ec56e5131887e11842a48b4d0faa05bc81283cb15b944be34e8afb08c2187a896c257139544ae21a8618a25342bc7925127894a041c26784f49d4f1b1485382d1117a0c1c88a8ea6a24b089c2e649018d8a1aec626830712012dae11a82eb04d923de0f388f695f32dac57c51238b5e13da5b5c5b116d54486253841ca21b119c234910d223f12bc722511b889e11545ac51198e1e029288bc69d14bd167655784511545086610c859d0b993d2e88a889b0d123d2c07851158d1207d40f88538a223226c36286bb0b9a174c2ce8f6ea21f1a2c363910e91371a2444d510f9cb619c2886c107020211a2885c6c50d7613bc11585d29e2b011c78a460f8c1e184c21a861ea213191c2ef863c89731a9425c51038bbe440632d863ca1fb048c45650fb8d3e0e2c1e650f785fa184a798cff71e6143d61508fc69d2b2fd42228e94a0cb007483250f380a6030a6e9cdd31f5143c60188274849f093c2f850ef89c213646c350ed8cb6183a737c50d1c5d2f8e7378be317f139be737828305023a1a737ce6f050a3ad26e6c1e903d637323bdc0fd05d208dc01d82b3050a0c743bd825aa1d7018407e82e92175439636486cb03b5438e11e8e42a1bf409c142902aa1bb141486dc1610a75435634f85770d9d432e6598dbe827704640f2813aa18f078c40950b78d921b341704e9b80963a6a859c055201942c60b48fa8a13714147a7508b90be15f46e9c05b0a49328e8458dd31945426604983011d4d425e36386c503b1422e0d88ca2a0f306c40d58c8a800f132c00343c9879242c282fc301055d3c0e3528dd584d20d2a652ce8d1e0609fc7624ae18b9204442e64abb8d361bda55ccabb15c206c455c4abb835e06ac55d4c93992606bc0d58ca49927324c0d88dd49a3731a469781ad1a35328e65181ab1921374e0d78dd28de327d412b89c2842703dc0d883230de2084a813c03b204d417601d8076a0b70a0c77150598056106282bc0370145414e7da8e42a0830e240ed5039848a181413b50378a9e0682817c9151f9540ae845831ca04f0a1403a500b8e0e1f642a4500987b2130c2135005806e01da800c0d901da13d26ebc4cf1bad3ff62be85d29f6f006c7db4fe586620dba646c08b011232327ddc7390e8d3ede0178418994f00c40178ca685fb091417e82749f63042c82b4fab88ae020a7c3c00d0026214a7c0c5050a713df62ba85990ad93de6182827a9ecf15dc60c4eab845a166c75585ca9ec305840c04f5d89b212227adc58f03221ce43f44f598a2214ea703cfb31c0d3d5625290369e9b16945c34f4b9c2e134429b429d854e0a7405a4f4583de02440889026839b073c0e6401587aa012400a4f438382068238dc0610e353cf6123827890f7024c04782db10f53cde01c811b035603ec0c88e8900ed3cd60f683bc9e6713245544f2b821a01a410090b29e4b130c1ec84249ddb) (ReplayFast.packedGroup 6 0x31940b78c5703ca327a4bfc2b312fd0b1e163801f18e634c463642c79c3e0b1c41fd10b18bd0b1e6368535000631d45718c72800742b462d8c5703ca4484001406580ca31b20a9cc67114a31ca032cc7302a62ddc8568c5b205a317c55982c718c60bac07f8064858f118407680d901d60c9c3a784f91ee64002032c15316ee11841008c71058e019404481f918b10b1e2648cd318d101960a98b77205a317c03281e121763f047538c57058e07e441f42c783c2411a0a9c1f303fa07e462d8c57107e0b1c7e08152858f31cc1008c7103fa315c0fc883f03e6316c07d8c43058e31a46698c59011240b462f806503c21c1c8468c5d16fa42ea669c4cd098a31d48968c6a96fb40b462f80eb05de0bac89542c783f2316404481f318b603ec1008c7103fa315c41f902d18be078407584c90176334c5be8fc118c60bbc3838c61211a0b1c62e4c43887e116c633803d188602ea896c3e915c544ae6308c63058f0b1c3b35113922a0aba886c49f09e9437e07f80fd18b642b45bb502d83fa437c81681f318b5437e856817d06a608040758275221a057c29e4e1b83fa386a67dc7350f6a10aa377ccfb1e65003662486ef01160034630842d0be624927ffc3d508f13d1e18284df0ccd26d6107843c90df0c1c57184df005603c242cc85904e50c4e63a80ef01b6132c26684c718da31a46388c6b087210d44da85df10de0c4a4dac4351f92165c7d148579ffe01e23d9c2e90566437c88982948e9b181463945c398da096e22a8c728007043442b85c318d2134400187b30be63e547a38c72800701a43a987570e9a3f048238003107e024485f81f90a0231740788c6105f2096c63147b3936a42fc62e45c390ae043417985f909961ecc40d8e8d085a31ac63383d1099e127c02885c28f671ec43d98fc11ff2411c007826c90af10fc22b845d18d2319c1e984cb1d1a215c3d8800f1c7d448688b846118e5445e08690bf18ba09fc632871518c544560278c5d04fe44466318c650e2a31b2841c4590c0e420c21e501980320354639808308c231b2085c069021603c21adc34306b6406462b42719ffe09c2852c2eb05de318c8528c60a1b30f9c86c503985ce0ba417582ed18c2317c81c8c74a21f0ee4632510da21a00748878082a21b0374886910f88b231ca886c031087a442e3038c729e5713247958c70a15b05dc632509f899610aa6cacd950105425e1ba8c5ca0fb0d4c632507788a62bba660c08b198141a67bf8c72a0ab09fc1418c7318ba2ddc7bf8c6c9baf127c6eb4f2b898631ac63680951e5540ae2b38fc8a01f0e145954fc782de3e2e5bb8f6f888a31ba7a3c01f1a613a9e0b78c649d1b17e41e984cb0859096e11b82b304b5378e1678dc29b9f11445714ca38a4e3b9c82a4c4f9e8e110c62749439946250a5a5c15f02fd065e2bd819695a7059c5698b4a9adb007c21e4d5383ca055a6a3c05d083924e607a89389a4f014c0a54d1b80ae1a7c1f1912095a702cc5694d1781662dc268acaad1a1f02cc54b4ce7894a35ba662c69d06ce2d3264fd007189200442124c339d1a3b141408c32990707e47e34c4b90f21a4a5e0c1fb0abe068a5adcd53174e0a0c6a34af9825a067a57ac10b15df01440414ae9840e06ca56fc69712252afe047809321f10cd63238334957319247c5493b812a024c49d46f98df2343a0c4cc9f1b9e06bc6934187830e062480749099782346a480c0e101be02641d2489b835a0832423c5f30859064e42390ad032521e6018802f068120560a1815d02fd1bce17182e519ce428227dc2a5070613ec35ac2e30d2b041405e436b8b4a1b62164c2c90de50c7e834881485ef291c1ff8a3a83e30bf4307413b8d161b1c01480930032023c72d8adf013102ce44d81330d1207c418f80b302fe2d3422c853a81670c7c0f8813b016604cc34482f7222a14ec219836a8b4710cc29d42f785ee0c7c0f8869d0d1244ac29d434d81fa2ce217bc0b302ee0bdc0f8869d155e2b7459e8039023203f41a6431fa25e0c7a1b5c6c50d8e24246f18728863f02cc0f8813b063e2db21a6c0770e0240940aa834307760d9a18fc6890a7214ec26e8d1485ef07c409d80b30d1210fc29d853909ba0d3468a8b6c84df04640aa421d846a0a0413742138d3a187c5a641f1816605b45a6834d016605b45a480b302da2d3409d81f10a360dac22d8b3e83e302cc0f8822902da05ac55080390d3e05848878f4b0426097c582898d225a2902109c2e7074e0ac418f8b31060603f458a8077050640aa0f8c161221e02cc0b68213169202cc0b6816b169a2a841a682f7043a07c409d86870d3a3d2c07785a301ea03f455f8b3105f6427c66284f88b4706a4059816d02d62a8401c80770e063fec09f434d8d3a320a17bc0b3043a05b409d851b169a2d2459f8f4b08b641f2109c0b302da07c409d823102222d2209dc89b0426058409d42138d1216f209dd10f1d4d02ce09986c50d761a7434f813b030605ec035834d0a3602cc2d185af0b9a07fc0b08367221e0e9c29a82f7225e2bec5ac8415092621e41098ac685ef1b1435d85d3087e442c7b7911105ce0bdc48082fb15f62abc5b08b2316ea03ec89945a3826604ec0bd8161069a02cc2d1869d0d3e326c128851b026604ec0bd806b03061b1c361868906ce443c34a911b02be14dc2698eb105ba)) (q (ReplayFast.packedGroup 6 0x1c634806f00be31323adc00718d201bc03284cd098a31b463a8c6b060e40a23abc4cf0e410ece2fc83b2800f000c5bb8f6f0e3609d462f82eb00062ddc14190df000e0eca2afc55f034109d6181806d0e36000c5bb806518da40a4635875718d209d41428c5d20da31923abcc6d00da019426880f1005631cc3038455065109d60018b771ede1c6c86f8c7308fa31d4176800316ee09d4380807c8e371c6c631472188b6443238fc0031f151c6e8878cde84f30bf47f682e2843b44a403c400d843a00ec42b400398e631b4753846112fe000c631871b0a79000e006847d18ea3a9c230810d0106007c8418002801b40e486f847d18ea11847538c57215a316c4bf8c71099a07946348d31003a01446248c671d1a0f4c62f842d0be609e4006471b89a211843ab8d6d102d1c662238c6e84fb1c0482680db11623174079806506a609f47b282330f66318238bc445088e31a463384d11149000e0018c5e8b87180c30b447d8c9a0ece5588ef286b70f846e742c789ea15fc27c4275a09a019418182c718c2189413a8c690c0e24dc62e908918c609dc0148e3e858f131c163892485e7191c17242c78f5617cc30382c718d109d618183d90f564134263862504ea422462e8847116109d626387a107b221242a787ab18c6211c3128303204a4134005806518fe09dc119829b06d21bf41ad8c5883271bf462c415983ce2062085c11319a5017e0058029003200ac04a8c6b18e6130c634860308aa252a005cab3005e042c634805f18b204b4097800b0982132c26484c318ea31c463585671ee61242005c00b18ea2e0c38b400b970631c40ac805f18b200840058c63219231b2005c10b18d209d462f85f9170631c40ac819302ba315c1798021004e415400581e518b6385c636415984ea317c0858c6902b20c1c63a85f905f20bfc6318c6120aa32e4636875b0f6a206c7468c6b1f26319a0acc15900be31645c18c710ace31ac2a7827518be042c63485f908fa189417f8c6083270084013806501e603c42698c6c8017002c7c3842c80bf064c02f8c750042009c03282fb076603c42cac11318d90ece02f8e3318e9064e02f8c751c66318c86f815d18ae07a4179808900c61c6c39087930e3240f42e18c650686064c02f8c750dae31c438f8c6104ea317c11d815d18ae017c63a81e905e600bc0328ab30da616542a7855118d6124424486210c5a0a6c1b483a507661b3c2508c6c8e3f057462b805f18ea318c36b8c7121be07a4179808900c61c6c3908793005e16542a7855118d618dc248471b80be31d40858c6909921c5e36b8c708b87318c0c9827518be042c634815d18ae008401380650b86130479580f1023e2ddc40f8c5a8b87318c86f85c28327017c0acc30718e9017e13a8c5f02ba315c0f48089021631a417985f90996017c0ac8c630e3633045bb415985f2017e0858c6904ea317c2fc81170042009c032815900be03cc86f80f118da318c26984cf18ca31c463583b920c6064a02fc10b18d2132c13a8c5f0bf2057462b81e90112018c179871f0e423fe43da871718c6415402f471798ca0ee43a78c6c82b3042c63484cb04ea317c2fc815d18ae07a404482f3022e0d0c0ac810b18d2057462b81170042009c03280f301e231b426984cf18e22cdc6354275805a0c0c83e82748b87057462b808903d2045c1798158858f0f64216410b858e2ddc2e185f302160d0c0ae8c5705e600bc01080271566229c62f8c65107e03140f681e503d231c462d8c5909ba0eec096812f21021ca46308c6304760a0c13690150e021c5c03e483f914e317c1638b77107e170c2f982f3004e01946608d4d18c638fe4138c6c9a9b057462b82c716ee170c2f982f3022e437c1418e3f1dc5330617c82ff18c6318486f82831981229e88585c2858f170c21a815d058e144429c483f907e2ddc26085c30042009c03288a701e214041838312914f0434636483f907e170c639860718be0a0c888483f8192033c2e185f302ba315c1798117208e3f04771883e8b8700bc45385c308792e0e288815d0b1614e2085c10b114f1344636410b8036170c636810b1a9a2dda085c10b18c6437c01785c3087a17cc17988a71f82416c41f410b98da00bc2e1843d0042009c032810b0226209c66990a10625229e0ae8c57022e0552085c2f902ba315c1798117005e00840138065156603c408580f3021e2ddc62d81e502a205647e0808900021c1c62c8077025a04bc38b4279868609e238dd0df0bf2229c62e906918d9017e5c1805e8e2f10fc4278c7282a71c5c38d85f3007a054a7b9c6330d2538ce26a8c6c85e70bcc173802d04ea41f4179cc5f004231b41798c7500ca13548524d958c6a1a4a621c39306551fae1418f0e8eaf42b462d8461022625fc63881e700ca01a480c8cd318ea133404185dd18ce3dfc62e85f31b2a317c11a82f3188631a47c891150b5e09b43f587569887445c621805e9b2b044c2308fb11b2a0d7c6324cd385f6413a64fc0fd00ed310e8198e8c96fb0bc4719497f98de31cc034897f18c64064659497f9f2e3dfc08684d3058e31a4034806518ce0f4c2208b7d18d602540788c65207242b462d80ff061231740b78c5703ca310c2658c75060a0c0462f8c6105b609fc4bf4c43989210925bec2c718d2319c2209039215a316c07f808d0986) (ReplayFast.packedGroup 6 0xc64472463394a625941038a188c13143436686c70d8216941b58c1915f20e842b584db195218cc304853e98e30e0c1c386cd0d8216946388c1898e714342d28c668c1318243334c7183f22a02637c249216214ea636cfa918d72ff45594c699c8a0b6a633cf0d195214e257cc50d18321a4c0fc8af88d171a2c3489112829f16ac0a74c65825a0692559c143028e00ca44dc1e3113525162ef894490e70444559436190e60d82631c1e31e6d1d3601e874c98c307948434c5f811643aa1e4c111079131761c48ce49727130c5c9497f822625fa476c6e511d90c4e27783128c17182c7a34c5b82263b6262bc5df21d9313e07a9004987f133c7aa4c3983563bb22e7c57f0b9d206636e88188bdf072c2f7468583761a12609c08719192f7e282908a834f07dc0d34bdd820e447a5d5c69f1cc12e3e1f48da294cb0ce46dd45cf8dca173a530c25f04c608fc85b4a5d8206391252bc69714a1293e2278704926324c468388ea925b040c496479580b21e5244dc0f71135291615a90569457133c886455f83f214020e2c1fb024607142af4a1d943a313c2228441187128767a88f3f088e30fa505c30304f5278e1ff85431e61265e67786ae92d31a8448848e5840e239248fc5a50aee30846b78f1291d3229c124436191d202d214dc29b143a265c18c836091d3192448f43619826297214dc36114ca0a6c47447cd9afe14dc1ca87cc91d3315c4748a4506c229947ef89690d2e1b7c1b589e3149d0d865d58bdf14561b8c1b08feb13f2265c52e8a610d4a1a645c78a0a91d32eac4748a570a862f7262cc223079d31266248d3a98af0e4c4fc4bab975620ec1c989f9203a1ab45324c498c9a19a2505c3911baa282a61ec23f20bd2f7e4748a570a8e2f7680e8a6497b7051c208852897573b3c52e4b838dca16041c4907096f315fc76f48e98b3623a25bbc5811fa923a636e88e8966f175c424c8490cd12ac621a8dbc91db160489244b98bae12e2474c8ed11d22ac457085cd0b921b64559c4d500252ac62be8a450d363be24f1c39114160cc45bc49b18f3e0eaa4d6c013214d26a657084f50b9125fe26a84f892973a942d386611a750b160508f770589251632d8d870c86191c3b845e38bbe178c15749378b061492492c879041d248e610836b06b637022e9c5810ba5229e2828fa90a4a016c20c83e102d214ea452c69b202d21ce322891e90af10f431e4853863225f2424c823108f201c25c483f83ca083240dc6051ef120662cf88178cca1b621bac4d906e900162638004902b20544d88923102a0fe44d648159352248a3ebc5490faa1f5c3d58749084a033c064820c8f6713242d88425157a15223adc7ad0e06109406480768ea713142d8858e8e9b111c791904b15e51c8608d862281531314054471f83b6014c0ec40df81aa037c118471b824e350a123c4310a0a1a7c20884531b9220547f48247006506ce74b81b28e33048c0d0471780a635c2342c12303de06822f7c1030b2b014c05e45938c820b8c26d8932890b191424245918b22164c5ef82811c75164e142827f17b9164671a8bdb050638c22a2c37f0ac9130632382a507060b8a248ca4b131e27346408a4c88fb104c4a2447b8a0a3ea486e8525028e050c21c8dc9175510f6145836c879b1a5c66643b38536429a1d7c38b03b1086636086cd04310dd61f18490862708ac2e542c38a8a37b214dc64d0d2e3bca13ec16113c509d626784a5091909b604a84d90bdd096e0fd86fc8327179470a415981420b0a0a9c11d1879047e12883ae813f191c152864080fb0e1434f83cc80cb1a6c705405f8c9221ca009c3070d09001e0918f42800b0f5404f4003800e000c002817a80171acc1b34005823e0012003c0050b2a000c5bb8c63000e317c141801318d214cc637805f0e0231cc636800501e6035c06a800316ee002c559807d204e01d438b8c5d006a10e43ca405f98da1f9c0098c690a6a31c46378c63000e317c175800316ee001407980610222316c0f385b102b231ac2c98591099a096c2a78c750936196c7e4401398c6001c62f82eb00062ddc141805f0e021eac80a871f076609b4009842880bf000c5bb8c63000e317c141800501e631bc222807c800f001406d8ab302c2001c63485331241001e0b08c63000a03cc06d800316ee001c3809027212d001e0b08c63000a03cc06d800316ee1eac6328fc706ea3174813827d0be610ac265874d18e90016636847d000e31a40018b770e3609d462f828321be00142f98f9918ce00f402f8ed10f79017e260800718d2134400285f3087a0f441898c6b18ea0194037850118c2189402f90a908f100161898c6b18ea001c63484d100ca01bc26080050a023184312827518be08ec02f871b05d6000c5bb8283001632e43a9903d0f760a6c1b484f5092611ec2a7818d032500161898c6b011a001438d827518be0bac86f831318d602340018b7700be001c63484d10506054c63985f30e2e31ba002c05f0e3609d462f82eb00062ddc14190df00c2214c00290228983001c12d8c688627001c63484d100de000c5bb871b04ea317c14180650a0231846398455093617cc3908cb918ce405401e87010e321faa02fc00718d231b402f831318ea131c635825b09350c4e032800718d201bc02f8c75098e31ac81484c10a020c4a02fc75b18e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397c2d88f5e875b014420e43ab8a1a14e21b2c1d503be15ec728434b807203ec03a42999726428c79242258aca2ecc5e085268367162c7c2415581f2401a09bc2250c120e0c1c386cd0d8e1b040d9829902aa284c50a8a1b13fa13fc0cc89e906621a9409b8a1882ab1b0436386cd070608940d9829902aa18241b2834a85330a6435943658d820d940cc89831322263c4c2820703160eaa1b2c6c103320eb214cc1990a0a0ed46378299194e0d921d6c319075a2fcc3c58ecf076229244f9818b1fc90ec618c820707621e643c289f51e06296a1d6c319140a280410383b115761e5a1b2c4511c3d0d2e1c1838b12b208944b381b30d82254418c819912ae1d8c781432f942a256c0c589fc853314141a541b3870e05540d9860914a229641c5896b143e081c14c8383141a0e2c4b5818b0f160dbc33b86f6844b06cc0aa860907060e1c112832f14b2287c5288a0d040e062c1b28913075a19dc777879686cb0e1c57b434b849242c429c432f87060e1c19789fd130a3054503432f86ca08940c586c11fd605541c3832f144e283c10383ab033227aa197c365044a0554304838b07060e1c1978a19070e0e0c1c5860902aa0894360836503160cbc31983ab033227d2197c18b0d9a1b0428e832f0696112e34c8ccd13210cbe3598fa70d32285c2a08a130dee1ae43d190170a0a0ed463790b118321edc3c887fd07ea108419785f108961dec1b9451d8d82062c3668521142e155c50983fd0a3a162c36c864d0329155e34c8505076a31bc3598249216230641fa860718ca3ee46fb898704fe405a290c18b0d821b3436385210aae14147d48c6f0d6609248588c1920a6181c6328de91bee0a040ba8bd28aaf1a642ab8a3f09fe0ff4553455791ca14860c586c11322081c1d5819913050eae37f8fe486cb18241c38a1502aa18241128a4914960d2e34c8d74844b0e1c1c5895b12a230544b242198a0a149486e909b07c2387a0dcc5051f52437455983e10a4906ce10c869702aa18241c183870d9a1b1c1a581b3140a27f445d8a03117e081c1b28a010a0a3ea40a18525044a151c4ff840915661bdc35c87970e860ec40dc8795122a1482112c207075608943ce89e70fea426c2c585b486cb081c28c89b10fa506ce34b884b0c1205541a581b306ca292451f84ff03161a5c7eb90450aae3f942c589f3109a1d642fd8d288eb31a9c64d86ae8bf710d42fd4683824214e21b2c34b02aa18240d98a490316237446d86cd0a0a3ea40a18525028e0d9441d868319be2212341c8dd11b617842fdcd7914a90d963c587df1fca0dbc4f98683179e3d3a0d9c34b0c120e1c0d98a15040e1a5c7ee41b386960e1c10c83830d82062c0d982070bf60d94509854314690d9610c834b0366081c28286cd0a4a0fd41c388c511821a5c363836513d211ec50d8d0514310d961b2834a8bf7081c2c585b10f92284c282909b0a72057c54041b38d2e06ca28cc5430a3d0d2e0aa838b0d2e1b34363896310ce218c1a585470a8625744af8fa902860ed4204896515661bdc3c183f50a0a2f6c431886702f2259c532871d1756255c0a6832f17350d2e68986c70d9a0e1c1c582190706256430489610696218c43387790a3e257c23d896912cd0d2e4ad89510d4e255c1b386a30d5a20ec41c88450ef21e043cf851f06960ea44af827f0a0a3ea474583c9828e26da1aec65b1b0d086610c81550d4e0d7464d8dec84331d641ae81550c120e2c1c382190d2e1b046f687930f9628fc4b185190a36062c2fd8d7914aa10d45298d290d5636842c5867d0536155c3c783c88bf720ec420878b0fbe20242ab858b1a521b6421084350c9a29541b786a10d0217ea3e5c5431426257c103818b07561e5c3cc878b0f96223c1b747939492150c51e4759953e0e2c4ab835d13de0e1c0aa89e913e6081c2a189028b93372401985e7113d163e00c905886bb04cc1ae443d840e24621e4c65b087a44221aec6cd1f5108666f686cd070e0e0c1c589fd02aa04cc7d4821914f625bc103899f06322b7a10cc543140905560aa8383070e1b34360859b117a07cc540418f811e0b6a0aac8a1070618241c58219034605841a185af0d9a1b0436585c90b36429c16888bd07422b840c78f4f0a7a3eb484c84df10e6395481486410032199c30585f30c0610d41ae83c9010621640aa8bd71bf20a0c44041559b9a046c2c78155177a32146d48d9b00720a0c0d787588b1f1ccc39a8fc11ff21e4c383858f21d2243460b458f9dd2163c76e48599d6a384c6d98ef105de21622e4c59b070618241c582190346058436083870d9a1b2c2e48ae10b9a063c7a7853d1f5a134463a851102c20d0c85383a1135a140472a80190c82052c333860b000610d430180831a462e9c685832b16b63c1a646c61917c5008600b802100d23232672c7d1214d337e44f8cd31b91335670f8c0c99a70f8486e4c7198e21d22660cf9b1c5e14ea646c14b02fd31fe22a8ae28b1f1544262858e98eb1b04365902907d23e6c7e48cd5053e18f432f832898e31cbc8674b5381ea2d4a60cc505113e180429d4859847621623e8c2d110e622f23e4c51f03161f243e8904510863c6c1b74521812e0c2416d449d95761fc434d83f90a8214842dc81b109392f1e34d898c8c130e2c1c1860918e12be66fe8dd11bd635cc40f8bc691cb) (ReplayFast.packedGroup 6 0x147e3e082e483bb147c487813303b90b8e049808f05c531d60b7853c98433d346b78c2098df1f042ee82e498b305141c18e5b18b231aa632c38318b30cf4150838119061c62626c2e31aa20b92622c269143530964c3825713893066610849b15692dde46080e317ad142e2d6850a855b03d415649e38722278a354c5430d5121661c38858948b03d452246e58dca2dda073c1f901cd1e6604487988d170dec34541878112061a2c9c5930c79305e0309022855b010c1564c1583d63d6a3a9c1e70ea51bbe26486ee801b0a0400645078a0e328a27dc64709f530360888f4a802b023400a4bfd8cca25821a7c39f073a0d3a5f9c2270b023a04091904083bb0fd40ee43af828a16141d7432d859e0cb25f3c58b15612f862cd83bb0b952f4e4c885431319281e7f28a0693df27cc2a189ee89cf139c5e98bd6845b08b40c14bdf89ce13bc4b0477b89a613543bd4bd79df6429a5e9c4ef086a166c85387610a792f3e8579008978316b436c4bb394a6150c5204a758d461a8453a4bab81e23c642d6853893ef1a8c4fb4b4589fe2d125d3cd6f1bae119a539cd91148529be539854314dd08c611882dc973b040c1704b9b8c92148223dc69f08f52e0e0838d7696b716044604ae1820a165256fc66109112ad62d28cd6956716043728fcc954f036c07784f6951f388c7f342319aee0b8206ec0dd01da08c253dc3891b3d1c7e38f80bf20810aa6154863e94cb0e2455a4a498316377a51ac3a101e128b6247840f016e359249ec13705c514b66e9893c8817160c29685270a4a102c635452d8b06142446d8c6b082614b2177c2dd05de0b82115cbdf0832323a009c22b00251f4636e87d0944f10d486e49ad8a1e26b24d8c38b0172161c0ed465f844e221c4d888ec83bb161c0ee465d8cba197c0784a0f8d321ffa4f5c69f1de91f763ee855a9313262480e8a2d13d62622502c14f0a6d27ae4d786a3072627aa4c4ca0f14521a64666898888f714144d6421988f608623e8c7d10db127fe06d8fa08a1716ac07842158b0a400c293850b042927f666c8f2f092a3c9a4f1c3931202258240bc5ab102d168637e9040842f167c2d08395042d27262c288e8937f329c20c48978fa236fa3cec38b112d005e00b879c8fa3005c3e84783802e1e0a3c0c0170f01155e00b85568373005c0dc45c9802e17223cac0170f29157e00b855e9363005c5c1494b802e252a123c017048d11ee00b847a84db005c136471b802e1c6a2f0c0170bc126b600b89be90df005c43749a9802e40a24cfc01721b1042e00b810a8027005c009499d802e34f24b7c01719fd25a600b90ca92cb005c7584961802e3a924aec0171d55256e00b8f448a2b005c28a44e5802e139210bc017042d20de00b883692b3005c6f2493d802e358a434c01710d1243600b90a08beb005c2fa4501802e14021a7c017069d1ca600b87289207005c72a48ff802e392a478c0171899239600b8cb291bb005c85a40f1802e03c2019c0170065236e00b8f6891ab081c5f048cf8afe230600b8ce485a3429c2cd86dd05a213544d448bf8b323df4547856e907b20f42b740e5802e126408580e4917b19247e246a987fe278c33c867b0d5217aa45dc587015e391a0eec38b01722e440ee846b1b8d22d63229100912f192405c82e29123005c1cb8ea51d623162321c5df0cb6190a17ac2f520e522362ba888c911f1a4c39ec0170e79223600b893d0fa21ab243ec575117921ce2d283aa8f97196c78546ad8b324312315c62b1d9e2082314c65b0db10fbe32386ce87cb0a842c380b90c520f941f78c448c53005c1c2803306fe39ca28cc6d90c9a0db4340862882f3186c5d740e786fe068a00bcc8710fa005a072c6e5071240ea035c5b30cd201a62c5864d1a75005e7758c8701ca005c1af88db17fa23c446788b511aa150c356883b10861de43fa8519026601ac034887281cb2ff43e540d79a7e2e741408d3680df15dc7f1406d9c722f9c1408e40804b405438087ea8047153c24440218a9e064200bc02100de01a40728363004a223c00b8897111a224430c89c902f1005e011801700420394131888f06c6039c06b806d00d20cac646488f80de01b4035853d181a1b5c3094885871602e432482e490e73c5c0bd40e590e603923f9c0c500ed03961b38021804203943e5c7f3119d039607280d700d601a43e58181028a08c2010cbfd00411fce85c88f10fe6236c28b80208fe722142a1806f00d614f43e5858b02661fca442c20311090086035806900420602442c06b00d20602010c2210041220660e8c9918491f162eb87c490e7321c43e48678bbe196c3094863850a302a42cc22311fd213634c8d04907331447808f528fa71a84351899c8f9701a4035817e8d170bfc34546f9809a020a0c4c1890df11f263e481af035a34ca3e4c003035632aa3cec091199d06260c481b1035632223bdcd3b0749055e3bd81568f33021c0468c968ac7158c26c8e2e8f2733ec823478f8afa14b23c5c51b0f651e0e5598528880b146c02384048f031c742878d2a82a307940a8477b899633ea3b1c1751e751d6604f84db1d5d0bbe02a8262847708ec17782968dff30e4744834a8cef191c2f382a30c7918261c182a521f117ee06c80ed09f116d673c8cb5056a3a0a2abc5e50bce2aca290c69f1acd147666a8fac8763)) (q (ReplayFast.packedGroup 6 0x26321acc3f701020f944d783ff07f61a845098989143614145cc84350e3a0d6443344698a9e3e6a1fbc08117510f9634b8d7b0cf21ffa1ddcd050a86289c51743af92c608f467d89ce866b2ed472284648637290c68c899685ab1a7470a42598bbe22d2129c5e51875091e1c38890830f091c86e40e5803e28b204ec09307c902061c9818701020e441298259064211cc04e865b0cca141a04ec6df030e0e24040839104b211cc3538253013a0b541dc86d7072e04d40728a6e813b0ee419086d7072e02740858bfd0c323cea12cc253072202040c388b904b2196c332896118420fda12cc6a704a618647bc83bb04a61b5c0c380810d4e22e41c8825907ee258426a839709be18641d78c7508d220e212cc39504b2199c26d8f4c84a7061c040839104a6194423986df06360fdc1cb86d9066a1844283c391072e0e244b08091011e439437943358c8e0cd4877896486371b7c0c3838901020e44129865108e60b541dc83970d4e18645a6850714dd0b562c290fb05aa0c6c0ed45078b420b5455943bb994a33e21d7c5850776141c1d74651830e020412988b907220fdc325c9610c2316ac69d44998dbe20aa1fbc3890446317405686c921ca0c6e0ef81231ca109663238c5d176e252a040c18707ee0964040839707221b5c32985a106361262040c25907ee061c35386610cb6198c30c8f7913c619441dc808117c633e2040c22307220e5c1c48e9b02ea02040868a7b03be07541b28cef0d92352c017883c84b30fdc0c386df0d4e15ec12c864b17e21a2434383950dae15ac6b784db0916199c018882f0c221f3430f4259830e0fdc32686a70cb6198c12c87d30e3f1aac5b1884084b3186453283b904b10fde0c383f7214e194e325891100d51946353825919f10fde353818704a634ec1c88395072e16ac32883f719f119462ef89450c1e43c47ae43f7843e0e2430c8a0b04b20ee45f18e9b02de05d40ef81d519821b246a5863e84b3282c30c82590f0e329218dc107201a1c7c00d8e5084b3186468542538dbe0daa0c3c39314d20e44695869713360a6c54f89e713da255c4598ef3202e328c3e389af0d72194c328831b04b2094c1fb867d0f22061c1b7499b8722266c3538d2d0cee20bc4d78cf713ed01ae03589af0d4627ba42bc65b0bbe215a536c9af0d4629b46f64d2d872e0e1c323865b0cc204d430c8f7912c225945f1810105c934ae34b8e0f13e9266e1c9899b14d32a7c4c1499b933629a412b8ca294d31a5c70789c293370e4c34b89af0d4629a44cd896d13b21bc467dc3110589299e54f8a66990713ec3acc65b214d13ee53a89ae80df0a9427d8cfb1966006c00f806f0eb21a3c6418f9c8eb3027c3ac848890871abc42187f50b71348e704829a9947328c4d74d19946e0ffc5214d1387f62622685ca0b1865299610f8a0b194a2f8c74d817514c92fce43c83f097e30e245c5483780a620da508c5050f050cbe508832f1c122852258c4b1180a2fc253dc58514f51c7e113858107121c7a2d0c2270b022fcc2d047cd8a1a16943e6836a93d7205c4b049118dbe27aa1edc4c907b501ae34b89110dee1a8c03589f29a0b28cc2a38a2096a70e441a0431f863e2d4a095c511025533fe36682e499f713ec02b84c099f31f4c4d748378d6a165406d82ae8b270a8c2c944bf906e12fa67bc5df0cb6183a5dfc093011e03540708bbe8653119c194402b805200ac2f44cef882a1874643cc87131133961d18a34927f2a9c3a7423ba0a240fc11d483d893624fc31f4329931220f41948c031311337e7b68d1d0a7130162588c0504fe307a641cc8303410fae7da83ea99b3198c33080f080d71fc4410806a865b01541964a6f94de37b266bc9151c6d29be53789ae928b177c32d89450c1d2a5612b85ec937b17642ed89bc92f72a544bd820715052dde2728fae90ef15fc5bb88771181335642a866695bf2b7c3204ccf8a223f4a30bc4650c2d32d617f8c558c7a18fc2f284888e37315449c8cf88d0700cc38d8682996713ec02984c09957166c6a4497187f20ff44b84ca38cf217b2537c6a10d4629ba639c57718e532661c08719192f07e41c04c93895a192a604cc090b9912f66b484bc991b2a7c5364c879ebe3d242208f528d6b1ad416e45ed8d3217b2415c661105530ee2418db8985f10242188466984f0b6c17286472225302e107853a979b3fc45e64839882a20e22f0c5e10c25302626984f4907b20f474f4b7ba14e13545eb49ad8bbe26b2484c90916f6110c6498003181206b468c49ad99ee26b40194c099a5a110c6974b998bbe227a5cbcb9704fe2e62601cf5f1e92111c6284bf7805e106a2ccc5991e7126ee50e8988933b30142208c028e7b18f431f80950e7920e641c898890c7218c6138bf705063a12431ceb310c639b215bce6519760adc75148c998121114769477d98163b342218ed48eab03f4175831d0efa41243aa8eda917f00e401b8002907b232461d46ad888e111467982851d1d166661784451e5906764d984711375065617d866680d30654034819c8aeb0e8c2ba839b0b321ab441e84db091622fc017819e8dd342542f0899c87b7019c1ed86e893f32a7c4fc4ba987662ea2642ca9f190929b66cb8a6c97532a7c34b8ba9190e255c6ba89f2990f2a7c7ef8c8593de37b25d4ca9f13d1243e049808f1751) (ReplayFast.packedGroup 6 0x3af46f78205024624ac45684cd1d8503660898ea905da04346008061020e32ec01b8087022238f40798b1501b23aec2658ec1088a2bcc38087030e121eac3fb870f0efe079c0f181e51d8637bc6c784bd1cca434415c820517120c7225ec10d0222060c09480d50a6210941e8879481b3113c0898ea905da04346008107197600dc04381111c7a2c5406c85351b1e12f42638ebd093e3e4c2cb84f0897b07941f080f301aa305c1e28b89022e19fc25e40d9821a30040888e3d1d82044c75482ed00c2041c65d808701e6036476185b1099a079c74c80d3035206b42a78cdf1bdd215e6e28dbe90872b5c36743618d3a1b6c1b043af910a30f42b8437986f20eba420c309202d20f634d86b8907303ec74c47ff8dc2172c5d787ff106242e241bcbcd180520c60b6853c860b181418288b08fff2b8c7d3850f02da14e23fec5671eb9121634c84848f8b1a843e28d788fc3394c5f284451cb917e64648ee088570b7c2158f290bf23ae23e6c551182917562ea87cc8fa73a5474e47cd934a0c444ef47c9903233923c3cb7f170a09fc5c046f3917e01da373c1031aed09ae175827f04d51b2e6128a188977017402b8c4c8953344485542c3811e025425d42bd89520b0c15e46a99f3a1a3c04f45d98bb23dc43f087fd0bd519fe2978fb485b3015441890b305b216fa33dd06521c119e606d80d9074919967ef8c471c890df61be8ada8ca71ab432984411839198e00d8bf68cc30fc4244465d91b614a2329cc051cfd16a626a85a88ca313546df463386763f4a30bcebb09923b0a2eac319062a2602162c30d058916a666a8dbe8b431f246ed87c915ce347a2bacb9d046114ae26f83348a0f3ed41fb44e78c9e3bca260c69d0db62ae2098c33b026112f602e803289532adc335448787c214ea242c69b1481120e6c4867f141d12064c78257139911fe25e84f08887388470e844317a911ce35e86cb079d10be2438409085d10f673484190a5110362f2851c87ef245435a43e58cba31e21b5c093011e0b821acc50f0065063e049818e865f120c019432999b624e461843278b4e11fa0a0c58707122cac82081411ca109066b086fc829f161c25a852a829309f40a482410722053c10f831b8b0e192436f83911f123e3405c8bd92082048c72884850dae3e0a0a7c5870dbe19245db88bd01720c6c19083bf2082053c4b0431b8ae2404c442424184fa087c36f827d0292161c1c482410d9e0c9c1e7839112020e5c1ca8329029e278c057831b1655053e2d5890b029e069c373432987121b7c1e785871f9e23fc51c850b029e1b9a120c27d07121b7c19383cf07220e5c0a4858704822cac820831b82d2050443986fc8483052432286c304fa0e2436f839112020e5c1ca8587015e12d425984a913c6090418d81d8864f1b7c13e81490b0e0e241dc83290d9e0c9c0898b48864f0e541934329872209f40a48389185a3f3c1cb80af1656048c37e8113213a19141dc86df0b4a14341b58537032a180c79d431b8d4e142c40b814f0a6e143c29e81670c2e0ca2120cf4d102e394456d8cce842b089c3ca414984fa0e2404082530dbe0e4418d869f0b0a0b5c10a814904c6090c120889e8637094c0408251044e1b7c1ac831b0d4e27bc64d8d930d4629cc7bd8ce9102e17542ec84890536027c4a2431b8d5e20ec3fd808104a2103412986a705360cbc83582fd19ee0c6a1acc27d042e094a197c29b0be241ac32391031a31089e0188cec842f089c44388ed10fa0e4410b425384be020205bc64507060a9426080b70162094c0478959192e0d3c66c84810c7d09f65d48359065e09f44d786a3129e27cc4c485471bd90d66450832f872232141ac827d0c922edc197435986b232121ddc5df0cb6440c21a90f686b30264197c8cf04f90b0e326828b18f109f60d98251194506ce13e83bb03660204319832f1232264a13ec8a104fa06cc5d98dec84fb0d640408ba90366238c52082c31452429c273827d07c90d6604081b306b2294c3198bb310850d660d98c83214e166c3ac86dd135e19846a483130d4225241ac43e580263ab21ddc081036628621d7c13707190dce41b8c4c86b30e8c66c86d90b3e28d2197c6971fb506ce0d9832f07ee28cc4d78ded0d420eec51b432f91420cbc0d98a2f0b5228ca197c3f703660cbc4668a2f053636c4510859b04fa0c4c672432f83661a5c37b883b1af21d6451b41b383660e6c1fb41b386b20fdc14d81b3065e1a5c3e389af0d720fd41fd867b0d421d0c4c48dc106e62284513850686e7280c5048be71f090cbe34b87c7135e0ffc689867b0d4228044af8d1919d2292451e41b386b20a6c1fb8081065e284c34b87c7135e0fd41fd867b0d42262450d8dc1156206cc50a432f8536225435487f9142e3f5c2ba832e86b30fdc1ac83af06e6191c34b83e507ea0ffc1fd8989087a11cc4d786b90cfa1d0c3c888a110ae141a239c9af0d42289c504443d87ca1a5c4af86f70f2e20ec6bc8d190eb210f451f437386b20ebc23989850d2e0f944d786b907ea19f43a187911b822284283865b22120a2c1b989510316263a283cdc10d42259c52a8a4d1f7e04cc57443af86b2141c2d0869719461ae446c879f1142246410383ae8b43328c1f2825707fe272a283c3590d2e141c35c879f12a225f446a89908a0f2284239c3e507fe))) (q (q (ReplayFast.packedGroup 6 0x3b0c2a884c518290ab601b8cbb03a2001c58a8ebb055a12cc2df82b782ce14f2156c0cf1d720f4c7608067006e32ec0e58e3d038237bc0f1808903a2014c0d4800701b22c5405f82ad0ea20b3c3dc85bf1cca3a8c7618049046e3ccc3d686eb02ce1802156c5af01b23aa407f820d0e921ebc7998ec309a61cdc27a40cf806e32ec0e58e3d038237bc0f181a9000e036475f84af084a033c0e1cf971801033e75d85af01f608343a4874b2092033c732905d02a7111476040cf9b8612bc58a8de305960b647548ea30c2e317a01bcebf056e37bc0e182ad1c7a054c60080cf1d72001c76080910352036401b84251d76111462787030e0e1c3c3a58f231d86134c2af88e508573a8c5228ea8884b113c2a94037806e03d458a8493095a02942df87131d861d2c79142b7855a38f40a98c01006e03d404b80070b0206a42d780d9030a226c0ed87490e8e1b04824870f189e029421f84931812174a156c221000d054e75f80cf1d72036422e816702e222c2067c0cf01ea03dc33f8c00819f3b040d481531b1e033c44a81d79bde010c00385af088e22441568c4f09263afc75e8707099e1d2c44d8e3d0b8239bc73381bb9f3614da067c1531b1e0fd40d480070b5e2c540dd81c31c7a075c75d8441056e124c24a8ebf1d7a059c600874d189e3b0c38087070b7e159c3d5874b1c22083431680cf08550ade02188911129075e0dd8e3d02a6363c02181a9000e16bc0eb8493014a1c4c3a5820d03ce1b8a0ebc1bb1c7a024402181a9000e16bc06c81d7014a1c3438987a10e96083406781e71d86137448e855f11e23af41998ffe83af125475f84251d79054e003865f008606a415b87b10e26075c0528ebb1d7e124c24a8ebd1f36153c2128def03d2054a212c4d10352036448e81bb1d8638f43a688ad09e90ade0d480070b5e3f043a590cf107e37bc0dd8e3c83af0f4c22080430b5e3ccc21484251e4a3afc76185f3019e132c75e85c11d8e38f440982b118b63aa415a8b011d45001e0eb843f1d7e17ec75c8007056e06a443e8493094a32ec02186f91123313c07a8d7c90fb3afc4488006856f001c75f80d9056e12942ca42b79d7e075c15b86f98e6e3002298c4cb15510ade65d82b7024637bc0eb843f189e1c04812812110f90ade75f8007099e075c2988c11087e32ec62787030e1e036473284f7092624e446582b1056e3aa4848890c800f001c76046e38a6a3b0a003cec5000e059c6008ebd1d7e075c21f84551d761b8c75e81d71d7e115475d84c30bf63ae406c800702ce300401e8061011a10fc04786f90352072c0e08e3d1bde03ec579874d03c61c0476187f709a607fc45ac2e701e11be602985312126001e75e85fb1d723afc0eb843f01b2363c762845508c23b0475d8c01007a1be43ca8f2519761ec43da85951f821c2c24990cf15e60a646f78e3d0a9e07bc00348b3980201ec6278db71866410c65d46f98bf63ae401e81d7087e06a41568cbb0396070471e8def0e622bca371c795197517ee0eb8ebf08b63b12008c7ab204a109400890468bdf1164762447f80e2060220bc61f1d89075e29881d719363b020ebc1d701b23e8c75f41d78d4e03647d386bd0d7e1b0437181d7061f1be460041d79d863b0420b8eb901b22c5401e8447061e38f475f847f0bf6014c0e581d6861f16c41878af2882f22cc75d8ec1116a300420b8ebf095e127c65d88731d79105e4598ebb088a14c406c841707c63af44398f2519761ec42f78e450e9638f40d48f231d8613cc75f48b580b6036404148b380b614c487f48b195de0602298c5311d7d22560b38c0090fb433c6c745318a6213c443e88951d7a10fc75c83d50a2e0ed40e98cbb0086125420087a50f521eac3858f25189e3aec456c45718012256298889181b2224243ec53101b221f4448c4cf09ed21f643e845d180210fc29880d9149e3aec76085171d7a224476184d309ed22461ec87b310e638f42f78cba910b2af42a5487d89e214c606c85311d7613446e54531974a3b04257849f19763af429886f582ce21f2298c49f1d7a130c2578cbb110a019c2498ec51c7a363c0f280f701b2050c0a281811fea17747328ea90082232c15c87110dea1cbc17490cf0a623a8a444d0cf1bdd22167608ba5095e127c65d8ebd02e221f66008873888a1e561ec84c3128e313a39bc4611d8919fe0b88e3c86030c04751421597420852300c11d1b1d08160d882051a81036606c8ebe8a631cdc6f744bd888e111475c8ec506b63aea102c1a9035a37bc091888881b303645898ef281b33b0406c8eb902263aa4176810d180201840838cbb006e021c0888e3d01e6111c5798701040a3b0c26681e70fed08160798113021a041c65d81111c7a036475c8c01006e111c57982050e061c3c75484bd1bde06b452280a30e423a8c1588d4100b241d225ec7030e1e1c0406c8eb902263aa4176810d180201840838cbb006e021c0888e3d01e612f43fb81e51b1e04a429884951d7a159c79081a7035229142cbc37f1d4514c605380a5056a06a439b8ea2897b03cc089810d020e32ec0888e3d01b23ae410287030e1e035458a84cb098e3aec75e83e9123a40ac24984eb0646126c6a0852f18ae18045dd8794840b1c243bf87030e1e412475482ed180201845c48e651592232c86882b91a8212540d481ad063a) (ReplayFast.packedGroup 6 0x129404a856703f61ff413a802f003e179437e80bf19b23aba010cec1000e350406c8097010638f414a8ebf1d86133c0108def0ace07ec7c989a91d72146c07f8d8f0232340c2498cc081ff159c790814d034e0e146ae8aa68043020c71e82951d86001c6a081b11d7e3b0408d81e3024a07fc069872715ca047475c87471f261ce401040d38e9203fa041cec1012a001c6a08083180203d40698ebb088a313c0968def035e1c840b88ebf024e3ae2096c08318023b040698ebb088a313c38387d90e061e9c38087ab08d609f476180071a82159c75f8f931d72146c1e98aa91882152c20284cb0f89034e235808304fa3b0c067c0070a6a05fa041cec1000e350406c8b1501a60fa41568eb90a363afc22b8f95010608b40b58d8f025a37bc06788ea825b3f242ef809503de256c09683e5054e39c2096c49b012a00b400d812f025a14e44d6902a855b036483b40d3800e0ab475c80d31d7d0ab675d8ec1055a05ac6c780071a820a6475f82b59f4a3b0a156c7371d7d0a6679a8fc31e650a56235827d000e350401f8ec101b203dc0f381b10b621cac75f820d0926034c3a48eb90f5e3ccc75d8457010508b60038d411d820364041849f1d72146c24984d708d608b476183ab09f216bc13e816b11ee38f213ecc0101ea018a116c54f000e350429a85671b1e37bc0f489308107135c27a4075806e449a031cebd1d7e3b0460080d9099e018c27b80071a8200e406c8b1509261294250849f094632ec75c8447112206a40d881af1c7a37bc78f8cae80c73b040038d41180200e4031849309d2129424f8d0119763ae4223851b112224e40d8822d14fa0c5419f40638b5e3b040038d41180200e403180750e0e1f6404187251d71020e06c87571d89018e60080d904fa1d5c5158db71866113c1968ebb1976020c0318dee84fb16bc76080071a8200e475c84470a36402a130c0071a8200e426784d11d7a0c5c75d420587c609847cd4181894e03647228007122e129c1f180570839005e04380071a82036408c81ed200e0ef4173872d002e1c3c1918e3c82e3001c6a081af02361c0438190d30e1e06440038d41035e03640f58ec309b221a4394842a829b347480781a68297001c6a08119036200fc094c3cb16361cb208ec0071a8206ac08d8ec102522b9408e8c0081ff03644d480ff05f23aa207fc0071a82046c0f1873b0322153c06c89a9060e3b1c07f820d1d823e4c75c80071a82046c0928ae50b621c8c76187ab0a6a14c475d4129800e350475f812501f63c8c3908ec31d7214d47c98ebb0a9e111463141278a9e3e4a092c203000e05f2067c4b70e45020e26484cf0b5e02540038d4101b2025c01f80831c7a07bc00b8ec105ce033c06281ed1b1e0bfc39481291d463aa415a8125014606a40cf836902d6300422286f30e0241343d5858d052904967518ec1000e1c4438687af209a3ccc75c83e31f26375c24f90030c4242246a38e64819f3b040438007019e03d460086ef023b3ae4069c3e31f26127c80183ac819f1324033903501a61ebc2a78f331f263ae2041c0870992019c0038d4101b2079c07b81b11d320834173874913521cbc0fb83bd1b1d018e0038d410b5e06bc7608059800e350408d84c9182a153c7c98eb900873ccc7008ae4800f3afc021811d1d723b040038d8f02ce3004026c4471311010e0218ebb006f1154762400780863aec08e8eb9006e2c54026802f024a049c0918def00b2001c600803d1d7e018c39888b280c7134422a884e800f018c00381711d59018e026805900863aec22b898880b3049c092802f00863aec58a843f019d013608e8eb91d820364026843f088e0c3a026c14d023a00dc003805908fe30040268c8f0295016602c8def1d82001c2d790cf0e6a3f043ed87070a92145c03181711801018e01b8c4f1a4e32ea02cc06301063b0c0f681811d7e00dc5a1811d0d0a37040b88c0106d2153c0218ebb01b2134400b814b05ce001c2d7805300b232ec7328087189e03d438080d3209a133486b83011d8d0606041814d00863aec00380d90b9606040268faa810705340218ebb01b208140c0804d0bde020a102c0070b823afa0ebc03d15e5010e0038043023a323a021c043000e3afc274811d1d823ae4220898880873b0401b80d90b2a32ec0eb8ebd00861bd46c7404383ae3af426180d9006e165465d811d1d72125402183d31d82110400385af05be0a643d687b10a9e1e9c7e087d90806433c2a68def04fa048c38c83990349075e06c80370b2a32ec75f8421000e16bc0eb8d8f055a185c2e08e3d040a43f46f7420598e2226a0ebcebf1d82047475c8441006e001c0b38c01189e1c043d58f331d8617040ff8f211c7a08140eb42ad806e3b0408e8eb90882001c2d782df0f623f043ec90cf0a9a37bc0d981231821072e4398ec0823b3afc08e8ebb1d823e5c60084451d7e3e5c600803717ba32ec02d8c4f0e021c1c81287d90396145c0a58121024622246c741cb9d82001c2d78548823b001c75f844f101e105a067cebf1d8a13444274037800e00dc65d80cf0396160449a40cf819e3ae401b8cbb039638f40e08def03c6001c0d485af023a300401e80fb041a1d24824807703a3111c760411d806e32ec0e08def03a206a400380d9055a134422b81671b1e13d408e85af162a12942598ebd0b7e)) (q (ReplayFast.packedGroup 6 0x32ec0088c0104ba011c16f80438f621ed47e0870b0fe60ef2008c0071a8204640108ebd0986001471e804b176a24b40d48def1d8207a42208ae500221c8a00acebf09263aec0028e3d01b2005465d80431802117429e85c109e5010e01081cb1d7900566c78ebf00423af475d84c3000a38f40038d41162a2f740de8def03d200547548f97180200e407e8ec1088a01dc0088700802b2f7402b87510781001675f801500423af402c8eb9000a13140f3808d1d82003c60080611312110475d8f911d82016475c80211d7a001c6a08005008637bc04684c503ce00540078c01024a01542a78d1d034e3b141c2820317723572030c0211d7a023402c8eb9000a13140f38015001e30040038d410a360f5421f84570f663aea02ac0591d72001476080071a82146c2d880550faa018421f854880c33b0402a87d5000e35040108ebd000a016475c84c50a3616c41ea80d90ea615243f484410f763aec23b84d1215101560108ebd000a1f9c3a94043823606ac2a88ae51a0e30e200ac0150406001c0c1401580423af402c8eb907aa00140038d41002a10fc22b8ebb0f163b0200ac0551b1e00142c58021000e350400a811b1bde07dc06081a7170e32a200ac0551b1e01847548f9f1cca032c06380591d7200140f380211d7a001c6a080d900863a8c17882371d8e00543b0897f0e96024404785af20f20832021c0551b1e018475482e700b23ae400280071a82024c0fe88271d76018c0218ec080c7001c6a081a903620b2465d406181b20ba41768ea31d8e024c3b0405580b23ae40038d41000a0f2c0308c01029632ec3e080071a8204640108ebd098a10fc22b80551d7501867e087070e5e1d2406382e7000e350402c8eb9008e00140f380d900e201dc1a5825d087e134427c85af0106084202cc00503ce001c6a0805900c2363c1e5872f1f821d24383806305ce031c10583a71f2e300403a834a80c700140308d8f000e350408c8063087e008475e84c503ce023480383c501f63aa457a8c0080c301647cb8c01014637bc04881f700c23b02060c09101b20b9c07884d51d8e0bc42cb406181f601840108ebd000a13140f3808d01b216c413088b51071028e60080fb000e3504030805900423af400284c503ce02342a886ff1872407c86990bb0e8a0b9c1058083874e01d6185874f1d51018e7608059000a079c0038d410b62070c01c8af320962e5202cc0071a8206a40d88bdd1975001676180211d7a00142618ebb0a6a0492007c061088e03ec7f981d6800b080c0038183000e3504760800f1d72146c76180211d7a03640028ec7084623c465d8091092a340c08d8dee800b001c6a0800f1d72011c761820101b23afc26985011d46080c0108ebd05e200144728091011e37bc0ea89431976216c24a8850800b008475e8ea30c4a3ae406c8ea91d8a11847bf8e6521121dac3df90a90009003e75f81c31d86080406c8ebf09a614047518ec100423af404680071a8203ec0078445097a3aec763853505e22fb46c7400f81f6001c6a080391d86080406c8ebf09a614047518af30e061c3c0078cbb0362028c52282b11d520be43b3400f8e063fec380904d000e350401c820101b2134c2808ea300423af40478dc317ba23c415881a91d8e2df4007813880ab02ec39a87b505bd0086003802119760164025806300aa3ae425384530409015603a81a900c60fa426b80831bde015476181eb000e350408d802119763b04572872321a606442a780c1091101d60108cbb00b2012c06c807480c7008465d8059009603640318075818202f2031c0551d863b0475d80071a82020c6f7811b004232ec0d4804303023ae202cc0551d86020c6f7802119763b0423580d91802018c07e8ebf1d52133c2528075065a3aec22280d30352448c02c40d3800e35045ee81b31d72146c4428f3280ab008465d80550183129475f405589b2001c6a080831bde046c0108cbb1d82036408e8eb900aa030405f8e9b0352007c6008ae50e42122439180c50a9e301a02ac0071a82047475c804709b2020c6f7811b0112008465d8ec101b20ac4069801f0096015424487cf180239942a7862100c2111c6318e3d04da0b9c14f8ea3046e0a5c3b286ed07a63afc03a8eba81a7047475c84d9000e35040418def0236008465d8ec101b202f40d48ae50e46434c0698e3d039e049c246854f032203140f486231b1e05ac60040d3800e350476080831bde046c57287271d7e034c0ff8124824f0e2c58a86d507dd04760108181197503fe08d81ab1a1240c2041cebf004232ec23580d9162a133c25280831d8603fc2b0811d03522ed405e8c2b1802018c00f80fd01f6122c7548e3d0c8e0f1c16985c7195d047607f856901b2008465d80831d861294760811d032e07bc5da8bdd1c7a30043a68eb8823b03fc2b08007200603640108cbb01063b0c25284cf1d8211ac6a089a9023a2ed405e8c2b17ba35dc60080630036007c75c81b301fa067c245851b12ea3aa41c186471a8a22aa08ec0ff01b2008465d80831d8612942678ec1012a11ac0de819b1c7a04742458127180203ec031412780963a6c01983070ced04762d880071a820f441f183e91d723aec28d84410fad03fe06c80211976020c76184a5099e3b040038d411e2224cc7cd8489037a3ae475d83d11c7a146c22087b28107) (ReplayFast.packedGroup 6 0x7160b481c50a71070e016801b1fa225ba090c1210a3a2eea027c2e5009e29820dec4ad09e106060c08fb683771df44ce8447088a3b220d5c6991325035e06b8b97050a0a0c69a419d802e2f2413f8bc4833732d442b4197988e19ec7df419384fe2fba0c8c9d90292276a0c1ccf31101060601680270816198a0bfc08f08162ed20b8c85d105905ae1fa8d9882af0e2c1f7415587f6093a0a9cfa90d7e09220a6cdbd06b636fa010c2850041052e284842e827b177c20640d981da036209cc44703ad04d62bc8326825b07e41be41279d4212fa092c6470b25047622f8c6e8237143c605411987120d9207bc6df048d03d6450887681b303bc3bd40d385061d52068c6bf0431033e7d486bf0d65009601d802504d503260648a59019e237a064d01d0191033e1c980c8808b1de43ef80448177196c88187cb0175032e05b825111f10326529844b142d031e35383930019031654886c910b1030643c8192817f20ac2ef86290c86096488185a51cde12243618c4a81770a7c42b40ab870e0fba054caa709ee03b43bd40a58b3636fa051c6691de6208c339884681070bf47f782dc80ef36fc2d487fe80eb15f42e64071996e330c1408b8c80cf1bc44c1406391b208f410386ca80c32a143e38a8280ab02cc5864053845e086c1ca881901e1012e34f889f17760e4c5a9404784d20012022c4ff03b9010e73781ba804303f4844803b13c1003601c800d1946008201cc6cb008e0c54429400d9aaa097c19285d50096186430f85f3001a010c1b38343008a38d40b9816d02ee34dc6c08beb023200e421f826f1f821c1c03b80c501921fb43c984551cfd010e2ea825f064a39ec48986ca801b012c30f843f0c321754010825f064a0154030806306ce00345f5805300860d546c04043887e010c5794053807a39f422d8e82801b1b2c00682551325003621f8063040600341aa817a801b003407980f701f608246118b85047a014c27480be801b10fc03181690be6019c038800d176230a460f86051aa62ffc3998735046a3fe43da80d104e500362f98af3001a1c0481280750c0a354c6da40759aa63632038c5f30c06181c614800d1d6d019e21f806302d217cc0338bb103ca055c21a8c1e80cf05a421f85f315e60034380902500ce01d4038860718c2363203ac4cb1aa624146d5407195e61c04812807080cf409421f816908a2019c038cc611b59019e3d585f3213d018e2f9825f1cf6306c01d80fb15e6003438080050f5618143038f05213e3bfa030c25f06861a8c1b386ab1cf6211467e86ca80ab0c94025861f0baa118412f8e83008b1b2c2ea80448097175412f83251d0e011e36580459aaa3e3a021c701204a318201bc57f0b0206ca010cd55138e275a00bcbc31bba0a0c6f04015938226cc0ce864f083e189a008c3b11ec5001e1c98391026900160028011006e3afa002c0431802005475c81d1002a3ae400880051c7a008475e80071a8203647608fbf0a36005c2498495197601143828ebe808b124c407822115121b9c0d94017800e00546a08eb91d82146c021817f02ba2d2c0108ebd002e3b0c26283d5180200e40028e3d08021e943d487a10e1611dc0548c4f0a9e37bc4948cba802f010c0678010802b3afc00880d909a213d458a80d90022011465d84d100423af4762835b1d8e131c0028e3d000e350424984ab095a00546c785350a663b0c2b584f90b5e171c00b8def037e347200bc11b035e1f3200ac0d90022011465d84d100423af4762835b1d8e131c00b80151d85005e0218c0101ea001c6a0803903da005c1de8def0e5a06bc88c4045895e154a021cebf1f2e001471e804302d6363a021cec11d72004422b80071a82146c0238119000a38f409e8723204a3cd415a4011800a38f4008816b1d7630040a980071a8200e402181a900423af475d83d9000a38f43ca875b19763fec0de8ac31bdd010e75f80051c7a00440108ebd1d760f640038d4101b205ac60080391d8221cc2228cbb1e4a1d6c5ee87b10f4e3ae43ec8f150a36124c2a58d77036500460218011000e35046c7811900423af475d83d90986019c0028e3d011a012c39687bb0e1e2e4c23c854f0c42011476185511bde01540d481bd197600fc05280f901561bac75482b104660a441558ea280ab001471e81ef03da001c6a0811900423af4261808d03463b0414c8eb91d7e3b142ee8bdd01823aa40aa8cba808b1b5c75d80211d7a0f642618d8f00220154216804b0e5a1eec23c85db17263c9421f8043000e350408c8067011a03645898ec7066617dc85f8e65008a1bac11c8061217a37ba030c06700423af404680071a8204641ec80450dd608cc26187bb08f2188402cc37f1c6d012e0108ebd1d76363c00880551e4a10fc1ec84c30086001c6a0811900ce001471e808d01b22c541de826f0176433c0f083431d8637bc85f8e65008a012c23c87bd0dda08cc11b8ea30a8a420443482ff06fe41fc1df83b70786169c0d18c27059a0732025c0d9012223c40108b150c42012a02ac0071a8204640108ebd07b2130c06c8b150f5a1ec43dd8fc108f202ec86786211d8637bc04888f100970ccc2a2837f19ad010e6c78ebb00423af40038d41180200e402580431e49012e60081531d7500560028fa51c7900460038d411b1e008475e8ebb0986124c00a8eb9092a)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac69240618a0a1a7c66b40158096001c015869f127a00547df8c4700c1012e324804a808f001c01581370a0a1a7c36f8b9b19ae012c023893d07921a7c7df806180ba26fa023c1370dbe2e6c025804706422b843328fbe8097001c01585050d3e1b246e989bf0a49011e09b85050d3e0b747da82ee801741ec1724007929e04dc282869f1fbe002c1da8fbf1b821b240a1804b000e0dac0238a1118ca085409840478d9204dc218822705ca074c0ea8334800f01c421a84330096011c1908195000e192a023c50517b6253c7ef869500160ed4364802b026e09e404b8071086a10c47df8dc1009601b40a186bf0d3e2ea40238fa7042a071448780610261011e1b38a6313fa26cc0238a6a80e301c404bc94f0016323c455893f09aa134c69d40718a0a002c7df90c308c901b67088f9b1c320adc232404b801637044a7804b008300c4020404b80163efc09b850517b60ed403680970aae012a036c00b191e00ac09b8071014e024404a80e1157e01b43548be91d21029e0058dc1129e141405380410f05029e0058fbf0a0a10c4861800b191e253c2188fbf0aae052c1da81430a0a2f6c015869f08ca074c455860910f2223a038c00b1f7e050c1da86c90a0a2f6c7ef894f005604dc0ba81690e3a243c2ab807119661ad41518a11068230bc16a861880e3002c7df80158286141434f8214801714145ed8fdf129e00ac204801500e2029c35f857d0aee148c02080d51f02037c0058a5d01ba27fc2fa81f50c120e92005c17b02fa117c00540df80e200543238137121d03560ae8d1d0066145435486708083191c2f38040814f3ea40a1869f026e00541f784090a0a2f6c0538c6d0da619da053c6470056024404980950d521cf433886d11f0101c60538015081214145ed8fdf129e04dc2bb852300e2025e01480d080e301c411481ce80e3191c09b80970d6a0a8c019815d00e205ea053c0150c8e1a7c7e240978c8e098c1218041854602c200ac50517b61a7c4db8fdf129e247c20483f50a0a2f6c01581370d3e06cc0208433086a11442298baf14c6035405380df01b619e41908c271242025c5f18015137a270206fce4517560be417f82da81ab0e7c05381c303420182053cd551082063a020cfdf129e247c204850517b614ec0ae8d1d00820e44030802901bd0186019895921e9010628285370b5614ec70d8bdb1fbe253c01581370d3e335c33886b50d923ea48588165008219e41a28c6880832594239402b80560354020806121ba10e4282869f1f6a2e8463e899f1421018684d90dd09ba1a7c4da4041a1ba058401580d5004e141434f871d08620faa015c02712363f7c02081b321ba058c1f0850502c2056c38e80a70d3e03540158a63089e0fd409b8d55030e227c1af817302a21af47fe8061109a25ec7ee416380823f7c0b080d5026e141434f8fbf0a4a051c36482e30d6a046c48a8c6a82b7010484d90dd09ba058409b90651f6e163c1f081b918d600cc364805700a20b94394817a80830584282894f0c922e947348413008100ae0158692814f253c06a8027026e141434f8fa9014e3efc44f89e50d92104400d82e308f60542020c13705c60354282853b0a720f8470f85050d3e0104374413182620dca0a8c5e907d604c600e83f681f71afc0cc40d581f6141406a89a681f7035419d8339066e009c09b85050d3e2e947df8525042a1b241b940df84c62efa06ac0df06720cec06a8cd30065035607080d5188622e206fc339066e009c00f8019026e14146e986c909762842068c6c904c60b8a036ce7501bd009e0138339067603ec036809500660fa486e406d804e1a3c19c833b00da03ec32381370a0a1a7c31d8641012600cc068852307c20fbc368853681a3191c013868f0c82024c07d8339067600cc6a7869f01a2066403683f30872323c31d8131131213c42e18763106d04c632381310c82024c2054131812a0cba07dc14700db400c86e802700da1a3c282847d0c8e04dc7cd863b0c9a3efc02e805706b60b9406783091aaa2092058cadf0c7901b6013833b0672191c09b806d05c600cc6698027067204dc323806d05c61972053c4091f7d01b6013833904c5009e013889f0bce191c09b85050d3e05847df8fdf027a006c208826305c6223a013c89f028617942f38647026e141434f821505c631aa00dc1630a220104098853900360e6c112401b82c614440208f5908a201c41c9853908ea31f40b18131004e006c01681cb03f6056c35b800d026e1ca4036407188a63d62020c02f004e00b46358663005a006c13181631eb2114435b84530a22168c29c8027005a01040178c6b03ae0d7c0b9847506a6124c21f8163022e00b4100800d056204dc6c58e3917f201b40f280fb12720be48668071223901060168027005e31ac2888163022e006c1fa834304a2075c0ba836306be05cc7ac868309ba198c21f878108a211d424983530402010436b8039056204dc324806d05f24334078871b01e6029c49e8d850c6618e45bb8bd31331029e5918b750a061672036c64905ca0bbc05885008083124c1288be300da0be407880f3020a01c402080390562029c49c8711177a1cbc0a841d78676058c017801b005a009c6358f591c5610d420d419f9ca23d340cf41d5820211920e8c5d71529073e24c8960839710cc7ac83590a75) (ReplayFast.packedGroup 6 0x15f47fe878f181e2f747c985cd0ba21e62004c76d1fae022404680970cea156a000c8f300de027c00488d700021b6c15f807d0112023403888d0801300041c2806c8003016405b8001001236fc0608c130112022c61f8e04817b0e8c05e40c18c6e099a05ec08501e20d0c044808b182637fc4818101020a0d541a98af88013000402c80b70012304c6f8869d010a080405e85a51bea34347d980af146a21e205ec0b700b2000436b8009182637c4044808b0b4a0afc62a84a51c0900266f8869d0112021c3b882670c7218dc100902f0a02158c0578c8b193a14bc30988111929000605b80590d3a000413386371b7e15148174001816e03046f886db0d3a06a40048001010e022c05e856703f6069c12d8adb0482198463d81230b0e2c7400181bf0252328205ec85503f203fc1d240b78db6016434e80bd016e0164044808d0116380c13382ff01aa0afc15440d5811a02240458e0300b23f2c11f8de7049a1dc46f986db04ce02f434e86d70c5e389c0e682f51bb2383413f8e250b62222a060c6db0d3a02de0e381c9016d02f6043808d011633243cc8fcb03f200b40cf40598d3a0234043808b017a037402c80c101aa33243cc8dbf10aa3944096802d025e365415740d59be2030402c80dd017a035406f838b182603a406d8571210a03aa06dc0db182503ae37e802f024641845ec848881d303ac17d90f90481037e0608dbe81ab030402c80dd1a7236fa060c0dd017a030407681fb03ea07fc3cc89b11981030606e8059017a1a7404480870982035470c8f5d005e0fc4060825b06a2324206ac69d011a021c0458cc90f321bf456d8565005a1a4c06a86db1c6e0afc31a819903350356043808d0116332407784e109ba178c06f88e680b30d8405e8087011a03540458cc905420a9402c879881ab037407482a501a903a606e80bd01d2304a06ace1901a903a60968df101d103fe043808b06c6331a074c69d0cc1037e6788277197d03761c5806d8d3a1b6c03640bd87161a7436d806d0db602f405c838b0d3a0224046808b11c203742c290fb07de0b346fa8e0281bb234446b8089011a275472c40bd8db602f206dc1a71f361a74675853f0cc203b449340d5971e123a05ec1c907161a7405bc2bf0d9d029e4468df4813f02145ad4097810e022c07440719b3a3962037d01d11e501b615f8b8a80c31a9c006404b8af222f2019c97314fe081c546403187c236ba00fcfdf0d3e141409b803100c2012c0198c7300e2007c01580c1000e01b4090806e80e33ed42f3812480df03041a080d5027a1a4a036c01f0d3e00ac018804b0182001c282843c8067018400f869f005600c402580c10c8e001c32d893b1b0e177c33b80331776102c102812a80c300ac02580310d3e0304030865b127619dc50840618056001c018804b0d3e0304030889f003e191c09b8505174a3efc2838121068101862ef85e7142219c428e401f808e3554420801d00da007400c801e809700c432388a1000e141434f804b0b0602dc7da8b2d0815012e7ef869f0a0a00c40378fb5009615dc7b3852d1569012e01882a5000e04dc282804b0d7e149c2928c991b5e1a3c1f1809e80970a94323882b18aa0e7c36b8cdf00861aa2023c0310c8e00ac80e80bb000e05e2018c02b026e141434f8015203a1b6c5cd80310b5a012c36480470b0a04dc66b83a501b60d14118404780c2011c7df4061800e228409b80150db62e6c2788031175e248c4e4839d0a0a163c2d68fb703421a7c85c867b20ca012c2918989203a00ac36b83690d92145c490811d0c36018429d85f90fa617840b6803500ae007c3f0830900e20a045d180ff17a101c60d5901680c304dc29a8fbd02f60dec8308574809704dc5cd800711d1011e28280150db62ebc4918137000e2e6c4e490b902d214ec0a38c651c86141429286c9026e0b8c35a8a110d160fb416a4031975e42e4282814d0a7205a47df4015802a00ac7ef8ba90722011a00acfdf11ea00541c8802b00960c24018811306ce2d1c80b403180621414030815f00e2374c35f839d0a16281407840618a0a025a025c0150062012c282801f00c201c404bc539073a142a038c15f02ba00cc1ce850b01e210dc29b4061809601844508071012e029c00386c9037a3ea40b38114814f012c00a8031003e04dc6654097802a00c4025801f026e141429286c9199501c602580150062007c20580070a0a14ec8838505002a00c4025869f0a4a1e0c85b837b0235018600a83911142141406e89ff00e2043c03040718a163b5c29c406180960054018801f08160e444508007151e04dc34f81091312018401980710d9242dc172868b133e083c50e40718a0a3ea42928165090d007e09b8505003e374c50886c9118d012e00a808f006201b40038061009501b6047801f00ae2842030c02f03022842025c08f002a00c420580bd020e001c4c4817f0066012c1f084390c3a300a025c015011e00c40bf840b017a041c019804b0d92001c4c481370d3e28741f38523032e0dec35a404b800e26242828525114e0f842cc4031800e141400e802d00620cf421e8c5908f615dc60c4015826e141434f804b00c2005400e8fb50a0e439c1848d55202d00560158061002a023c00385050d3e05fc205806d1f7e1e0c38b8925137501b6047840b02fe1a7c653805714ba)) (q (ReplayFast.packedGroup 6 0xa0c17582710fd502662238b58812f00f401d8b068103049c040409181220e4c04b4091812e04ec048809906421aec4f54099812e1a7412f808d07ba0ee45824097813202a436186c70d3a0244343868905f21d3c86682790c1e025c36b8d7e81531a741b3869f04be2c1404fc03707b9026617c80910e9e1a2404b843521b5025e34e80958c3e2db2048c69d0c3202441dc8b4c8123022c8428cc50122042c5b640918d761b641d088dd16d9023634f803681171a1c3618093012a03840718641165e2d9c3338b750c4a0a6a03fc01f006d01f607c82b9063901ae18c8485202d014e32380ba806f0ecc01b8c84808316040ab40299f7640c2007c3970052094c007821f00fa003c0298029008202d42c3839302920e2403f806b03b21bf40978a6d029e2442035c00f028a014c1c9806a80ff076c47e81de80830e4c007838900fa1b7c0208587163a04ec0e782231f9e02bc5958123072222ea020c253005300a41c883950c8e01fc1c9800f00fa03640458041176e087c0788081011a390c056811881170c6c111808a8053003c03f8391043e0244040802907260264364809681330e5406c90111522258204bc00f011a01f437e807f00a60e4c42c80a88123003c03e8391043e26c447e8bd880ff01fc10f800e80ff0e4c0a4800f0dbe00a403f88170c2229d4326871e811b31f40404029871202440148019011e03440ed407f801e25944b080ad022a003c1c486df079e0e4403e814102ea01fc0408a6103bd014e0078217001e094c1cb90a7060e221c27286e4801f00dc00783910d4e1b7c046865b0bbe07c405f400f812e003c5bd8bd717c2038c4ae400f8722003c1c980970b3610d429e86710b362f7c02985ca812f0e4c0a4800f1bda025c646894f0a0a01dc0d940978292001c646400f801e0e4c046c14909f5003e1c983910292025c32d800f011a1b7c04c89f914ce1a5c419880d0d721e44149859b0a3102663538a9f0321025e853808c801f02341c990a7072205240078a9f120d003e32d808d10320e5436b89610b9e06cc808808d1032014c1c3800f12c2173c0d980970d92230204bc2e117063ab2046c989072605246f685471449022e3238bb712c101f62d286df00fa0e4c0a4862909f501f603e839302920e44471808b0af222f434481350ada34ec4b08321211e0ebc65e408b872605244fa86a3111a0324469891f148101f61c8839302921a5c04c807d0116061435c8791140e27d2045c57b0ada34ec2b7851309b6122c7e7896080fb01f428685790722319a044c061130d00de1478036810f166c042c7ff214d018662289e8806f0e4c01b802b00c100de357803707261a5c0648bd30a86013e6668a12806f021406381370726166c85386dd103205846948f4f086a14447ba82d10d9200dc2c0890f18221f240098bfb009d02160638085214e166c44683a302c203d46948f4f1f5a137c2878bd71956191c05883130a01021635586a114e61aba027c04f02f501f612f81b280ef1a7c7da82c11fb214a2007c32112c10006000800e80e300041ed406f80021fda036ccf3183d01a60f98a92809f1f040274059821625a2021c06d147a01a402c8069008605c406483fd068e226463b829b0eb22932034c06d008628f450a806909da0322036c0432172407450a898f0632007c192848104be0d1c2f881551d0a0fd451884471a0205d45f540598632263a021c043008f29444c78047079a2852023ca5114ae0e4c70789f08087010c023901d1429011e4c78319114a28f2021c01f139a262436d8feb203a268c2488347142900fe0f381b1135600fc8378315007e06c40f3906f06961c0c7fd83a90f3e20f409f402786220af2004ca3b12d602844eb4001808e00243cb83a9008e0c5400080091076016435586a111ce1abc02180270eb222bc2a185471152289c45140278002002441d80590d561a8447386af00861d640648543004d0166004883b0c620002013c043004e2342021c043053602340458cac8087010c0008047074e2ea435586af0d42239c02c806d000226247b5894080db000451389410a8624ba02cc001008e0e9c5d486ab0d42239c042888d074623042c0839b074220640d18037202602f2023c00100861aac00088c30d460e4c45b40439076002678e8001800201bc46140018086227443f855d061a021c04582bb00021dcc3cd906680030024186808701160aec3ba87411cee1db47eb88f300020224046820301921b8444688d71cb206dc02c88d08013010c000806f10c221b400488710d36025a004c06f000223cc00488750aee1b6c15f837921a90026037800110da010c0048860808723cc023804300da00040378089011a021c46b88c310ca032446884ff040e1f72021c06d010a022404680430afa1f442c580710fca156446b4071857e010c47986db0d3a15f4784806d000202243a1879100e23f9477288b680e30224043886b036a06dc10180588087022404680430e7e3f5c0388e5911a101c603688d6808701b446b800110ca23cc5d78ee50db601b4000806f010a02240468087036a080c03885590ab6162c27e8dbf10aa172c2e684d5175615fc29b85bd008619e427786031a3a1aa403b40719b3a234202cc13300b101b6000806f111a219446180c91cee081c6d34009810e022c0048efc80b3) (ReplayFast.packedGroup 6 0x2e8446740a7943a11944c4409780d242e45d781771efe3ab2034c069012e166c5fd409780d20be480e832a80d3063c03480971181027e31b80a680d3027c36486cd05ba16042bf818f015201a405585010b3e36fc29580848157063c04f80a902063ab2054c5810afe2ed42e281070e2e16ec6df876102f5027e0c788c0813306ec43184b10ca61ab42208192812f1b2467f4095911a0092002c00504c901060028040812700145f9404b800a012a048c0050155023600284a8811700144474083800a3ef2040c005163901f60028b7880f7001445e4079800a3b7a02dc0051e7901560028d0c809300144904047800a0b5a021c0051f6900f600286ce80770a74131879c80730014003850504c900de2bc80259496010c023402187fa2622002c021016600940028b7108c22da2010c02500420014344803708b2406a01bc021000a1b1436386bb0d8605d44214025800a024436386c3006e147c012403795b20012012c0050f8200140108175011a00dc01c802500a900e60488acd15a20ae400140378d3a275a010c213000a2d3422c80050d122b4c29d4005800a024459c80370042001401c8283163d00e60028aaa806f1a7434f803713310086002869d004218645b64021800a2aac02d8049004200e4002803b00790126002869d087e025201dc0490d3a00341d3825f0be62dbc5ae8b0b05da0a1401d80790e021c243d5877f201201f45b28d1b158900f602d85f3000a2db4302803d16b9016e002860716d900860028aab000a2d740028021009318145b64021807217cc00286870d3a183430f843f004200f6048834d16de02b45aa402181221b1c361802105ca346c5858b6500762f3c03c4039800a024459c40258d3a1a7c04f402180ba4302002c689000a134405b40058106001434e802116e22c3422a80a90c31008604b8083087e001404880250042012422d803d0072016c040808b0e0201ec58187eb15f901ee21f809100f22c44140807a811702443d590150116024c04c408b81222c0c57e8aff050632e202dc43f01161c043d5901500b610fc04880af01332cd45888b3307a60a0404c40af887e024e1428b6b0162310458b4039800a020c04b80250042012422d803d087e00e412290210102022c38087ab1682310459f408b81222bcc578807915d90206088886880730c0c22d843f01221b1c36182dd00721c04057843f15e60244362869d0d8601e457881f312060f74040800c80f30a14787403981221b1c36182dd08b610fc3d5805b00722c9c6208b2880b710fc5848c41160d00e63d5843f012200e459a8c41166500e621f869d050a03f417482b300f21c243bf831d074e00e2024c43f01222cf4587846716c20a1407e803b00f21c0438187ab204a4054387900916d62d9c5918dd701160122010c025012e020c21f8005012211542278b3d161e00f414280fd00f21c043819025202a1c3c5b58b2301162cbc01086210c16016c5ba862516cd022e1818b0f01222cf436386c3048a022c088810715f60b94563907f21a206b4575408b81263c642af8add219e2baa02dc09108aa2cf45d38ce70926232c5634025810610fc002805b089e00f404b8455161e024459e828501fa01e4381870f0be6022c05d8107016a2c8c012834312c2331205dcb0f01222cf4363869d0d860b94563800d07ba094c24988ca816b0c0c13d8c0d06a63d8202dc097010610fc00280910d8a1b1c35d86c301762cf4587846716c20a1407e803b016608744218b6700b602d205dc5f3101502de2698536812f1a74557861901061a2468a871d02d22a82041c0050d3a187c5578b0f16e2020c04b40b181222cd45b58b18815f024464f8b0280f710fc03d40a9887e17cc0488b71155a2cec5af845b00760a1407e8b5700f20f4c38087ab202a109c2658b730c0a2c8404cc2351299025e4c480910d3e111c2228b51166a1054257828509262b0415c831e81071b1436386bb0d86262404c80b100b602cc4214049965e1884010403d812e2a8c0248a9c800b02bc05b843f000a024436286c70d761b0c041845522362abc59e803d0152210c8718b230fd61c0438187090e1e1dfc0488b3d21c62c8c175828301fa02ec1d38ecb063902ee8128091167a05a456e90e3164605cc57d881f0686079434f9047219e045c5758c11038242040d48ac7148a2cba054c0b70106115468b4083816e02ec23380b70d3a1a2430c876f0d3a001430c825f18fa2e8404886c50d0e1b1c35d869f0d86020c8718e43182205cc309800b047e15c426a810709ee23c42e640838d3a001430c85f304be0ac405b843f01221b1c36180bd15aa2b2c568803d01520d9c1d380d301062b3a054c09115a20d0c1ab80a9159d02f634e80050c3217cc05b86890e3a097c1aa82b101221b1c34e86c306ce0e9c04180b31642034c59d40bb816e10fc002869d154a2a8c55783d30c322ab42f980bb153205a468740bb98fa097c04886c70d3e1b0c0598429152e1ec47218c111f82002c86781c1153502de8978989155e02645b840b58d3e0f8c24f841c800b00140578b3e81631a7c22790fe815f017404886c70d3e1b0c12f822704c61074257800a800b024434e8b31154200f45a6861f0c32115421f85f3168202bc00287eb0e021eac62040af81222cc407e8305169e02b626589048153))) (q (q (ReplayFast.packedGroup 6 0x161401280352136006c1009036803702d40528585005e284400d8180806b02942c1802b0b0a00d423790f31f7d00662c28018806b02942c28019005600ce05480a50b0600ac2c280250afa1b340148d55016e00d419b838f07020a2c0ac8032806b00fc0238cb106be00d41628086816f062c0048c88816b026407d80a592363ea40a183b521ba0f840a383f50132172414d87c7001d028e36f8bfd0db1028605a8028804f009c014409f80520da401340798046007c668406d809e01b404f83d68017002c03c409d8a0a374c3bb40938722003203cc04b1b31015602a8a87001e02ac054906b00261fe43f784b90726017202ac2170046006402a8cd0807f00fc050804680ab025480e857d00f601e2011c01905620054034802300da1e8c37b88070f2e024c04e80550c42212c82286dd012a18a40c580ab1fca1b64326878906de0dc411d86810cfa17f204ec019004601b42c580c10b360322049c019006e021414d8093002a01a442590451fae062c7f28e090149024e00c802300da1bdc3cb809500ab01540644023804620cc37d80ad189102460558a23002501161c9805d0dbe18a40558015012601a2011c037010a005403480190316011403c86c90afa013c048829b0726008c055839300ba00540348fe50f1a1e14049cf030025008e40c835d0126008a048c01500d238243f2879107263f9402e4079802a01a40c586df01220a6c007801f010a013c05184ff0bb1011600a80690032062c36f8037010a212c7eb801f008a013c0488d22806f0054034801900f201ec01b818b0726441402e407980f2006437b8797019201b402ac20700a901e6324857f00f1023e21f808e811b11244c4407d889a2622039c4451311017e0398988809715044c440458a9e162201dc54f034900962bb8024802b0e0c00a807d019200ec025801f00da013c0228019040e2aec3cb80559232004a022c81d00770e0c00a807d0c9202dc14d80990176013c0228c9b017a161c05c800f00be039401d889307ea101c1ba8e07011a02743fc811f127900ee2c3864901ca3f241c1807d09c613ac02a8691067a14dc01d850a80bf0e0c5c8805f080e103c27184eb12b20d3a05ec383002a01f406480bb19a20e4400c806d040e027c489408d900a3f5c012829b070611ac7e48e590ae634a429b8d21030a02ac3488381011a0a844174045808a006405d8cd10706005403e80c918a60e440364045804a02ec0278383002a01f406480b7008a05ac5c84045804a13fc14d800f100201143f880b909260ac42358fc90aaa16e42c582030a7a2f640b481670651005605b800f017a0054042829b004a028c24b8d5f0f8502f605f80bd0192021400f881d009e006424e8ce9131103061038fe0817f02dc14d8d5509ce02aa05ec085016e0a6c446802508e223ec00740bb802a02de3e5839b0156017405b864d017619cc424801281773bdc05bc7cb01560a9432383831d5e18fc0078d550d1a1a3c2f2838101961ff442686d907ea028c35f8524814b013c015805c804f009c055800f03a2004a013c0a50562177c6aa80130152009a05ac31100250296034829b014a0e4c02e83311cae41146aa884a814b01b418a82b1014a099c80b8325164902ce11e86cb1aea2362058c96d12a609a44bc40af88c6321a056c5a5004901fe05485ec80fb192403e403380663f7403f4079826e01e2007c00f14bd002600780088067003c01940ab801e298a054c00f07b902960078dfa8147003c17b409f801e2bda04cc00f11e9025e00788ee811f003c2a54087801e29da042c00f147501fe0078a7e80eb003c4bb406d801e287a034c00f1419017600789fa809f003c5234047801e29e201fc00f13b900d600789a08053003c4eb4019801e25aa009c999001f1a9c03f800f0019002e1fc89888007429c01f8989175e3b94009881b00064074192864d0032002c85c888d0dc216bc450859b151620c429e8e1b1502021466f816f02d20da46e1803510c612c406b8591088a1e1c0ce8029113500fe00c8013175e42e422d859b10623ab200cc013175e0d6c05240139dca1b840098feb00062a1c00c81ab1de5006680e80190cd620843fd803f14b6028c4fa403f8d32095c83589b9143500663348823100e270c4e884b913a5004e5d78013214e180c30d4013810e42e438a859b00322624772801300162ebc3708dbf00ea193440d8099006b2f1c7794019810e2624772801300162ebc85c901d000607cc08886590b8217146df88970c9a206c43781830132175443d862b1105004e85c8177175e3ab42308d31021a006446085bb0ca20b1a005c25f00071b8403480130006023c05480468007429c2cd805d0026135404b80692172407437088550b9a1c5436486cd0016243c721800309de3c640bd400380ba1b842e68013175e42e438a806914c200d42bf857d044e351c63f86c90d9a002c72190b7013e160444680e7060a025c80e82b1004a16bc4c481bb1212013c01f80031ab635646ab8873173d013e4c48485102a25c4027403f80da00fc7278443218e338a01fc03f1796154461b403f99e611141418e4d007e3382036ce4900da30d47a08cdd050600fa02ec01300d217042e28ba1112d004e0348ba100ba166c6df84df0026172a02ec097014e01a402e82270156228420e40ab80d2) (ReplayFast.packedGroup 5 0x1f8c04b83a70b1602b40328fe10ed206340c5820b08da0e4c3a2805d00de0cc4146836c802300146688007106a1f8c00786df052614642c58b450159003e002806c801b003414d80c9012a003c5388084801b032436e800d008201e2006c00d01921d6402a4007800e00260498068800f00540344005803e097c0048011174a127c25688a1000e160c596840b000a2e941fa8fa9001e1f1c14d85570c82092c44f40118012001c45084f080130024002801f0b06001c5d2818107ea14146e9800f0f8e0a6c32282c30816022c19e80268013002400280070c3d00260038009004a3ea41da8f5f00623d4c039876318a10026003800908d23d4c7af80af00e60f8c20c805118a100267ab8005010a3d7c7ef8011000a003c0038d1308e23d2414d83e11ea601cc6288bb5001204dc57a82f280133f7c7af80071ea601cc6288bb519ea001400440118022001c04e4011800e001400780111e92344c04240119fbe3d7c003822b000a148c7db84191ad6014402b8c5119ea01cc7a9801900ea00441018016802305ec29a8010802f003c34c8e5f002e38b42a88fe0803306c40d78e5f1c5a005e0f79036800f141400c8017000e0014054800d001e10d41ca804910ce38a414d4017800a001c055800f0bae001403f800e800b0064282901d000a3ea406781531f7e2794623802507ea005c00386150822114422d803908de016c29d815d02be05b481b801b0b42236200dc1891f720c942ea80b11cc5005e00280cf0c3600146238fbf1f6e3ea40a9867b004a1afc28289e510be407427880170a76057c0b7816d206e007c40b846f064a168408a88d90a0216d44aa4017800a033c2828083000a3efc28283e1087a015c0288c471f6e00648328341019e217c27881530cf6407400f814d064a14d41bd817b0136019c2da89c2800b051c2828ee7002e407400190b90db6007c5d7800502d205cc0ba83250c3614e429d8607010616b400e801b10c61644031802b007a148429184f11d2601345fa402b8d920ed4474808119262fd473582831d05006e80e801f0a0a2ebc00b861b01061b6c00e843b064a000c0d580b3003600c42918521096a02044be868b192616d200ec3770719006e00b801f203a0c940018505126e13c487981150a0216d44be4017a03a00642828517000e3b9c0a18325000642e436d8baf02d205cc0ba8feb0a7214ec50580ad0b5a114481b80170356261c1a4897c802f097c4318591011e1f543ec90250e0e018c00b90cf1b0604e45d64019814a1afc0cc802b001a006c016801d0a0a029401585830b0a030c0218025071e00ec0198018803700ac2828077014a)) (q (ReplayFast.packedGroup 4 0x2342d985b90cd219bc6d281e705da01c2007c00d002a0044007831100260c2409b8b370c9a193c0138bc1053616ac33b80310c8e0bba018c00d054a00cc2804023804625f40088993000a000c064898d00362f1c01c83ff131600c46ba89508073001400180c9131a00e40258017109a265201cc00509062632011c00500362f1c1a4400f8046003a015c2f90055002e010800a80130024030403780120222003c059000d00d6003800900a500ce004867880631304003402f80124212016c009184900ae0048be88053002436540279b7e001a012c0091189008e3588006803f0024509401d8012286a00dc009130d00660048a18802f18540034015801227a2009c009138900465d78006801f42e400340038006001a006c91b000d002e03e8ff70f6d002680e8007800a002c003809f0011002e036800700f633442c38036800f00440028cd10046013c04c8085001a003c00387a310961e147eb80150b1602b42d5800b168a03dc14d835f0c8e017400983bb1e0602aa00ac00519a2001c42590450f461e144198809004602640078393008a017414d833106de02441b6818501460a2c0624011800a3344007802910661bec0088d3b0c9a02843364011801e02640428005009e001c0068cd110662034425904500220a6c0e780f3106a) (q (ReplayFast.packedGroup 3 0x42000c01b003a000400980191902200c3af802906220a1c006800880070064002801b003e00840008013005a17c43fd8821062219ba000c005003e006c0068011002a00640058017003a00dc2eb800f0d4a000421085ff100e208c3374001800a006c00c8011003e002c00b801d001e175c0068037002a000c0648007166e19bc32686570caa20844118829004e1fec3ef875d0f0a1fd42c580ad0bd60f7c14485b7019a07a40004007800a006c00c8011003e002c00b801d001e003401b8a0b004a3acc01780070056029c1fa84828017004400180c9001a008430d804b1fee17cc01a800b0f6e1fc4410829b00be) (ReplayFast.packedGroup 0 0x23000a01ac0018001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29574 : (runProg 6 (evenMask 217) (s29574,get4 s29574 0) p29574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29574 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3782,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R (R Z5330 u26 26) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1734,(R Z6808 u28 28),Z1734,Z1734⟩,⟨Z2642,Z7335,Z2642,Z2642⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z973,Z5613,Z973,Z973⟩,⟨Z1900,Z6911,Z1900,Z1900⟩,⟨(R u57 Z2946 57),Z7516,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z6357,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),Z7041,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,(R Z7691 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R (R Z5067 u84 84) u114 114),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1498 u125 125),Z6718,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2390 126),Z7204,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R (R Z5352 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,Z6833,Z1765,Z1765⟩,⟨Z2719,Z7380,Z2719,Z2719⟩⟩,⟨⟨Z267,Z4196,Z267,Z267⟩,⟨Z1054,(R Z5990 u28 28),Z1054,Z1054⟩,⟨Z1952,Z6934,Z1952,Z1952⟩,⟨(R u57 Z3020 57),Z7567,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4492 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R Z6434 u108 108),Z1222,Z1222⟩,⟨(R Z2162 u46 46),(R Z7064 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3390,(R Z7726 u40 40),Z3390,Z3390⟩⟩,⟨⟨Z647,(R Z5113 u84 84),Z647,Z647⟩,⟨(R u127 (R u95 Z1597 95) 127),Z6742,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2437 127),Z7230,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5376 u26 26) u90 90) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z6865 u108 108),Z1820,Z1820⟩,⟨(R Z2770 u125 125),(R Z7421 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z297,(R (R Z4262 u26 26) u90 90),Z297,Z297⟩,⟨(R (R Z1100 u30 30) u54 54),Z6074,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,(R Z6966 u40 40),Z1977,Z1977⟩,⟨(R u126 Z3203 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4651 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1282 u90 90),(R Z6542 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2253,(R Z7097 u28 28),Z2253,Z2253⟩,⟨Z3456,Z7800,Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z5188 u84 84),Z683,Z683⟩,⟨(R u95 Z1641 95),Z6764,(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨Z2489,(R Z7278 u40 40),Z2489,Z2489⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4055,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z5408 u26 26) u90 90),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1863,Z6889,Z1863,Z1863⟩,⟨(R u127 Z2865 127),Z7489,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1126,Z6234,Z1126,Z1126⟩,⟨(R u71 Z2023 71),(R Z7012 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3302 126),(R (R Z7623 u40 40) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z4944 u26 26) u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1427,(R Z6646 u52 52),Z1427,Z1427⟩,⟨Z2330,Z7155,Z2330,Z2330⟩,⟨Z3517,(R (R Z7845 u40 40) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z705,Z5273,Z705,Z705⟩,⟨(R u65 Z1689 65),Z6786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z7309,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,(R (R Z5335 u26 26) u90 90),Z778,Z778⟩,⟨Z1740,(R Z6813 u40 40),Z1740,Z1740⟩,⟨Z2651,Z7345,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z5670,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1919,Z6918,Z1919,Z1919⟩,⟨(R u121 Z2952 121),(R Z7525 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,Z6374,Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z7048 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3357,Z7706,Z3357,Z3357⟩⟩,⟨⟨Z605,(R (R (R Z5076 u26 26) u84 84) u90 90),Z605,Z605⟩,⟨(R u126 Z1542 126),Z6725,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2396,(R Z7210 u40 40),Z2396,Z2396⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5357 u26 26) u90 90) u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1789 u43 43),Z6838,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7386 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z271,Z4215,Z271,Z271⟩,⟨Z1070,Z6006,Z1070,Z1070⟩,⟨Z1960,Z6940,Z1960,Z1960⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7578 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4558,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u120 120),Z6466,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2186 u108 108),Z7070,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3417,(R Z7747 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z652,(R Z5127 u84 84),Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z6747,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u127 Z2443 127),(R Z7236 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R Z5390 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6871,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 Z2818 126),Z7461,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4267 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z6101,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3207 126),Z7605,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z484,(R Z4676 u114 114),Z484,Z484⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z6550 u28 28) u40 40),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7112,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3471,(R (R Z7810 u40 40) u52 52),Z3471,Z3471⟩⟩,⟨⟨Z687,(R (R Z5197 u26 26) u90 90),Z687,Z687⟩,⟨Z1649,Z6768,Z1649,Z1649⟩,⟨(R Z2501 u108 108),(R Z7286 u40 40),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5458 u114 114),Z926,Z926⟩,⟨(R Z1869 u108 108),Z6894,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7495,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4298 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R Z6274 u40 40),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z7019,Z2067,Z2067⟩,⟨Z3318,(R Z7630 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4948 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1447,(R (R Z6674 u40 40) u108 108),Z1447,Z1447⟩,⟨Z2339,(R (R Z7163 u40 40) u108 108),Z2339,Z2339⟩,Z3524⟩,⟨⟨(R u7 Z716 7),(R (R Z5314 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z6794,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u114 114),(R Z7316 u108 108),(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R (R Z5341 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1753,Z6822,Z1753,Z1753⟩,⟨(R Z2663 u123 123),(R Z7349 u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,(R Z5777 u114 114),Z1030,Z1030⟩,⟨Z1923,(R Z6922 u28 28),Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z7540,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4416,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u56 Z1195 56),Z6406,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7055,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3375,(R Z7713 u40 40),Z3375,Z3375⟩⟩,⟨⟨Z621,(R (R (R Z5081 u26 26) u84 84) u90 90),Z621,Z621⟩,⟨(R u127 (R u95 Z1583 95) 127),Z6731,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R (R Z2424 u43 43) u63 63),Z7219,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,(R (R Z5365 u26 26) u90 90),Z808,Z808⟩,⟨(R u107 Z1793 107),(R (R Z6844 u28 28) u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2755,Z7398,Z2755,Z2755⟩⟩,⟨⟨Z289,Z4240,Z289,Z289⟩,⟨Z1076,Z6029,Z1076,Z1076⟩,⟨Z1965,(R Z6949 u28 28),Z1965,Z1965⟩,⟨Z3115,(R Z7583 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z436,(R Z4568 u114 114),Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z6494 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2228 107),Z7076,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3427,(R (R Z7755 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z663,(R (R Z5142 u84 84) u114 114),Z663,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6753,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z7243 u40 40),Z2461,Z2461⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R (R Z5395 u26 26) u90 90),Z864,Z864⟩,⟨Z1847,(R (R Z6876 u40 40) u52 52),Z1847,Z1847⟩,⟨(R u56 Z2828 56),Z7468,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4275 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1115,Z6126,Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R Z6987 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z3245 127),Z7612,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 Z1368 95),Z6602,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2310,(R Z7123 u40 40),Z2310,Z2310⟩,⟨Z3498,(R (R Z7823 u40 40) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R (R Z5202 u26 26) u90 90) u114 114),Z695,Z695⟩,⟨Z1659,(R Z6774 u40 40),Z1659,Z1659⟩,⟨(R Z2505 u108 108),Z7295,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3713⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,⟨Z942,(R Z5488 u114 114),Z942,Z942⟩,⟨Z1879,Z6898,Z1879,Z1879⟩,⟨(R u57 Z2933 57),Z7500,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4306 u26 26) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z6306,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2077 u120 120),(R Z7025 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3323,(R Z7641 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z583 76),(R Z5006 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z6694 u52 52) u108 108),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u125 125),Z7175,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3530⟩,⟨⟨(R u71 Z736 71),(R (R Z5319 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z6799,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7324,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3818,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z791 76),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1761 u114 114),Z6828,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R Z7358 u28 28) u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z261,(R Z4184 u84 84),Z261,Z261⟩,⟨Z1047,Z5962,Z1047,Z1047⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6927 u40 40),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7553 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4442,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1200 56),Z6422,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2140,Z7060,Z2140,Z2140⟩,⟨Z3384,Z7720,Z3384,Z3384⟩⟩,⟨⟨Z631,(R (R (R Z5086 u26 26) u84 84) u90 90),Z631,Z631⟩,⟨(R u95 Z1591 95),Z6735,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R u127 Z2430 127),(R Z7223 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z819 1),(R (R Z5369 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1805 107),(R Z6858 u40 40),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2764,(R Z7409 u52 52),Z2764,Z2764⟩⟩,⟨⟨Z293,(R (R Z4256 u26 26) u90 90),Z293,Z293⟩,⟨Z1088,Z6038,Z1088,Z1088⟩,⟨Z1972,Z6960,Z1972,Z1972⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7589 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4624,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1276 121),(R Z6514 u40 40),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7089,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3443,(R (R (R Z7759 u28 28) u40 40) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5168 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u95 Z1637 95),(R Z6759 u40 40),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7266,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z880,(R (R Z5401 u26 26) u90 90),Z880,Z880⟩,⟨Z1854,Z6885,Z1854,Z1854⟩,⟨(R Z2851 u63 63),(R Z7477 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4284 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,Z6178,Z1121,Z1121⟩,⟨(R u71 Z2018 71),(R (R Z6996 u28 28) u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7619 u108 108),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4938 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1381,(R Z6622 u52 52),Z1381,Z1381⟩,⟨(R (R Z2319 u46 46) u61 61),Z7146,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,(R Z7837 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z701,(R Z5216 u114 114),Z701,Z701⟩,⟨(R u1 Z1672 1),Z6778,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z7301,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3729⟩⟩,⟨⟨⟨Z164,Z4116,Z164,Z164⟩,⟨(R Z967 u84 84),Z5540,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z6904,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7507 u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4318,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z6330 u40 40),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2081 u120 120),(R (R Z7032 u52 52) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3333,(R Z7673 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z593 76),(R Z5042 u114 114),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u95 Z1476 95),Z6714,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 Z2382 126),(R Z7183 u40 40),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5323 u26 26) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1723,(R Z6804 u52 52),Z1723,Z1723⟩,⟨Z2632,(R Z7330 u52 52),Z2632,Z2632⟩,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R (R Z5332 u26 26) u90 90),Z758,Z758⟩,⟨Z1735,Z6810,Z1735,Z1735⟩,⟨Z2645,Z7337,Z2645,Z2645⟩⟩,⟨⟨(R Z190 u84 84),(R Z4140 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z976,(R Z5641 u114 114),Z976,Z976⟩,⟨Z1903,(R Z6912 u40 40),Z1903,Z1903⟩,⟨(R u57 Z2947 57),(R Z7517 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4344,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6358,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2100 57),Z7042,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,(R (R Z7695 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u126 Z1535 126),Z6719,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z7207,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R (R Z5353 u26 26) u90 90),Z798,Z798⟩,⟨Z1771,(R Z6834 u40 40),Z1771,Z1771⟩,⟨Z2732,(R Z7383 u40 40),Z2732,Z2732⟩⟩,⟨⟨Z268,Z4207,Z268,Z268⟩,⟨Z1056,Z5998,Z1056,Z1056⟩,⟨Z1953,(R Z6936 u28 28),Z1953,Z1953⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4516,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1229 u84 84),(R Z6442 u52 52),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2180,(R Z7066 u52 52),Z2180,Z2180⟩,⟨Z3412,(R Z7727 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z649,(R Z5119 u84 84),Z649,Z649⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z6743 u40 40),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u107 Z2438 107),Z7232,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3627⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R (R Z5377 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z6867 u52 52),Z1822,Z1822⟩,⟨(R Z2771 u125 125),Z7428,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,(R (R Z4263 u26 26) u90 90),Z298,Z298⟩,⟨(R (R Z1101 u30 30) u54 54),Z6077,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R Z6969 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),(R Z7594 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4660,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,(R Z6545 u28 28),Z1341,Z1341⟩,⟨Z2254,Z7101,Z2254,Z2254⟩,⟨Z3458,(R Z7801 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z684,(R (R Z5193 u26 26) u90 90),Z684,Z684⟩,⟨(R u95 Z1642 95),Z6765,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2490,(R Z7279 u108 108),Z2490,Z2490⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4058 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5410 u26 26) u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1865 u108 108),Z6890,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2866 127),Z7490,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1127,Z6245,Z1127,Z1127⟩,⟨Z2057,Z7013,Z2057,Z2057⟩,⟨(R u126 Z3303 126),(R Z7626 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4945 u26 26) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u76 Z1430 76),(R Z6653 u40 40),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,(R Z7158 u40 40),Z2332,Z2332⟩,⟨Z3519,(R (R Z7846 u40 40) u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z5288,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z6787,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z7310 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3792,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),(R (R Z5336 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z6814 u108 108),Z1743,Z1743⟩,⟨Z2658,Z7346,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5694 u114 114),Z1023,Z1023⟩,⟨Z1920,Z6919,Z1920,Z1920⟩,⟨(R u121 Z2953 121),(R (R Z7527 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4356,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1187,(R Z6382 u40 40),Z1187,Z1187⟩,⟨(R u121 Z2119 121),(R Z7051 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3359,(R Z7707 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z609,(R (R (R Z5077 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨(R u126 Z1546 126),(R Z6726 u40 40),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z7213 u52 52),Z2401,Z2401⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R (R Z5359 u26 26) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1790 u43 43),(R Z6841 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7387,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4216,Z272,Z272⟩,⟨Z1072,(R Z6010 u40 40),Z1072,Z1072⟩,⟨Z1961,(R Z6941 u40 40),Z1961,Z1961⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7580,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4560,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6469,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2187,(R Z7072 u28 28),Z2187,Z2187⟩,⟨Z3422,(R Z7748 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z653,(R Z5128 u84 84),Z653,Z653⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z6748,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7240,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z6872 u52 52),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R (R Z2821 u114 114) u120 120),Z7462,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4271 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,Z6102,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z7606,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4696,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z6554 u28 28) u108 108),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z7113 u40 40),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3472,(R Z7812 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z689,(R (R Z5198 u26 26) u90 90),Z689,Z689⟩,⟨Z1651,Z6771,Z1651,Z1651⟩,⟨(R Z2502 u108 108),(R Z7287 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5462,Z938,Z938⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7496 u40 40),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4299 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z6286 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,(R Z7022 u40 40),Z2069,Z2069⟩,⟨Z3319,Z7636,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4950 u26 26) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1464,(R Z6678 u40 40),Z1464,Z1464⟩,⟨(R Z2342 u125 125),(R (R Z7165 u40 40) u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3525⟩,⟨⟨(R u7 Z720 7),(R (R Z5315 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z6795,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7320,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u12 12),(R (R Z5342 u26 26) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1756,Z6823,Z1756,Z1756⟩,⟨(R Z2665 u123 123),(R Z7351 u52 52),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R Z5824 u114 114),Z1032,Z1032⟩,⟨Z1924,Z6924,Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7541 u40 40),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4422,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1196,(R Z6409 u28 28),Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z7056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R Z7714 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z625,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),Z625,Z625⟩,⟨(R u127 (R u95 Z1586 95) 127),Z6732,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7220,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z5366 u26 26) u90 90),Z811,Z811⟩,⟨(R u107 Z1796 107),(R (R Z6846 u28 28) u52 52),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2757,Z7399,Z2757,Z2757⟩⟩,⟨⟨Z290,(R (R Z4253 u26 26) u90 90),Z290,Z290⟩,⟨Z1077,Z6030,Z1077,Z1077⟩,⟨Z1966,Z6953,Z1966,Z1966⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7584 u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z440,Z4576,Z440,Z440⟩,⟨(R u57 Z1253 57),Z6502,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2230 107),(R Z7077 u40 40),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3428,(R Z7756 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5146 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u95 Z1633 95),Z6756,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7246 u52 52),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z868,(R (R (R Z5397 u26 26) u90 90) u114 114),Z868,Z868⟩,⟨Z1848,(R Z6877 u40 40),Z1848,Z1848⟩,⟨(R u56 Z2829 56),(R Z7469 u40 40),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4276 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R Z6130 u28 28),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R Z6988 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u95 Z3246 95) 127),(R Z7613 u40 40),(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4915 u84 84) u114 114),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u95 Z1372 95),Z6606,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2313,(R Z7126 u52 52),Z2313,Z2313⟩,⟨Z3500,(R (R Z7825 u40 40) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z696,(R (R Z5203 u26 26) u90 90),Z696,Z696⟩,⟨(R u1 Z1663 1),(R Z6775 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2506 u108 108),(R Z7297 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3715⟩⟩,⟨⟨⟨Z160,Z4084,Z160,Z160⟩,⟨Z943,Z5489,Z943,Z943⟩,⟨Z1885,(R Z6899 u52 52),Z1885,Z1885⟩,⟨(R u57 Z2935 57),Z7501,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z334,(R (R Z4307 u26 26) u90 90),Z334,Z334⟩,⟨(R u7 Z1148 7),(R Z6310 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,Z7026,Z2078,Z2078⟩,⟨Z3326,(R Z7646 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z584 76),Z5010,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6698 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z7176,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3531⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5320 u26 26) u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1706,Z6800,Z1706,Z1706⟩,⟨Z2613,Z7326,Z2613,Z2613⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R (R Z5347 u26 26) u90 90),Z794,Z794⟩,⟨(R Z1762 u114 114),(R Z6829 u28 28),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7371,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z263,(R (R Z4190 u26 26) u90 90),Z263,Z263⟩,⟨Z1049,Z5966,Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6928 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7555 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1201 56),Z6425,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2151,Z7061,Z2151,Z2151⟩,⟨Z3385,(R Z7721 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z632,(R (R Z5096 u84 84) u114 114),Z632,Z632⟩,⟨(R u127 (R u95 Z1592 95) 127),Z6736,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z7225 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z823 1),(R (R Z5371 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),(R Z6861 u52 52),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2766 u125 125),Z7412,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z294,(R (R Z4258 u26 26) u90 90),Z294,Z294⟩,⟨(R Z1097 u30 30),Z6042,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,(R Z6961 u28 28),Z1974,Z1974⟩,⟨(R u126 Z3200 126),(R Z7590 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4628 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1277 121),(R Z6518 u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z7090 u40 40),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3445,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z5170 u84 84),Z679,Z679⟩,⟨(R u95 Z1638 95),(R Z6760 u108 108),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2482,(R Z7267 u40 40),Z2482,Z2482⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u26 26),(R (R (R Z5403 u26 26) u90 90) u114 114),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1856,Z6886,Z1856,Z1856⟩,⟨(R u127 Z2862 127),Z7478,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4286 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1123,Z6209,Z1123,Z1123⟩,⟨(R u71 Z2019 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7620,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4939 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u95 Z1384 95),Z6626,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7148 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,(R (R Z7838 u52 52) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z702,Z5220,Z702,Z702⟩,⟨(R u1 Z1674 1),Z6779,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z7302 u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3732⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4124 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z968 u84 84),Z5544,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1895,Z6905,Z1895,Z1895⟩,⟨(R u57 Z2940 57),(R Z7512 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4324,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z6342 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),Z7037,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3335,(R Z7674 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5045 u114 114),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u95 Z1484 95),Z6715,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2384 126),Z7187,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546⟩,⟨⟨(R u71 Z746 71),(R (R Z5325 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1724,Z6805,Z1724,Z1724⟩,⟨(R Z2634 u52 52),Z7331,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,(R (R Z5333 u26 26) u90 90),Z761,Z761⟩,⟨Z1736,Z6811,Z1736,Z1736⟩,⟨Z2646,(R Z7338 u40 40),Z2646,Z2646⟩⟩,⟨⟨Z194,(R Z4148 u84 84),Z194,Z194⟩,⟨Z982,Z5648,Z982,Z982⟩,⟨Z1905,(R Z6915 u52 52),Z1905,Z1905⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7518 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4346 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z6362 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7045,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3353,(R Z7696 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z599,(R (R (R Z5074 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨(R u126 Z1536 126),Z6720,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z7208,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z799,(R (R Z5355 u26 26) u90 90),Z799,Z799⟩,⟨(R Z1787 u43 43),(R Z6835 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,(R Z7384 u108 108),Z2735,Z2735⟩⟩,⟨⟨Z269,Z4212,Z269,Z269⟩,⟨Z1058,Z6002,Z1058,Z1058⟩,⟨Z1954,Z6938,Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7572,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4524,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6449,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2183 u108 108),Z7067,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3413,(R Z7742 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z650,(R (R Z5121 u84 84) u114 114),Z650,Z650⟩,⟨(R u95 Z1600 95),Z6745,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7233 u40 40),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R (R Z5378 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z6869 u40 40),Z1827,Z1827⟩,⟨(R u126 Z2806 126),Z7438,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4264 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6082 u40 40),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6971,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),(R (R Z7595 u28 28) u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4666,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1355,(R Z6546 u28 28),Z1355,Z1355⟩,⟨Z2256,(R Z7102 u40 40),Z2256,Z2256⟩,⟨Z3469,(R Z7806 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z685,(R (R Z5195 u26 26) u90 90),Z685,Z685⟩,⟨Z1644,Z6766,Z1644,Z1644⟩,⟨Z2495,(R Z7281 u52 52),Z2495,Z2495⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4059 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z5413 u26 26) u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1866 u108 108),(R Z6891 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2868 127),(R Z7491 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4294 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1128,Z6269,Z1128,Z1128⟩,⟨Z2058,Z7016,Z2058,Z2058⟩,⟨(R u126 Z3306 126),(R Z7627 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4946 u26 26) u90 90) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1439 76),(R Z6654 u40 40),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,(R Z7159 u108 108),Z2334,Z2334⟩,Z3521⟩,⟨⟨(R u7 Z710 7),(R Z5301 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z6788 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z7313,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R (R Z5338 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1749,(R Z6816 u52 52),Z1749,Z1749⟩,⟨(R Z2660 u123 123),Z7347,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4166 u84 84) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,Z5736,Z1025,Z1025⟩,⟨Z1921,Z6920,Z1921,Z1921⟩,⟨(R u121 Z2961 121),(R (R Z7529 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4364,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1193,(R Z6386 u108 108),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7052,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3372,(R Z7708 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z615,(R (R (R Z5078 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨(R Z1547 u90 90),(R Z6729 u52 52),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2403,Z7216,Z2403,Z2403⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R (R Z5361 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1791 u43 43),(R Z6842 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2748,(R (R Z7390 u40 40) u52 52),Z2748,Z2748⟩⟩,⟨⟨Z287,Z4224,Z287,Z287⟩,⟨Z1073,(R Z6014 u108 108),Z1073,Z1073⟩,⟨Z1962,Z6947,Z1962,Z1962⟩,⟨(R (R Z3094 u28 28) u64 64),Z7581,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4562,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6470,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2188 u108 108),Z7074,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3424,(R (R Z7749 u28 28) u40 40),Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z5132 u84 84) u114 114),Z654,Z654⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z6750,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7241,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z5392 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z6873,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2825,(R Z7464 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4272 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,Z6114,Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z6985,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3209 126),(R Z7608 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z6562 u28 28) u52 52),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7117,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3489,(R (R Z7813 u52 52) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z692,(R (R Z5200 u26 26) u90 90),Z692,Z692⟩,⟨Z1652,Z6772,Z1652,Z1652⟩,⟨(R Z2503 u108 108),(R Z7290 u52 52),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4071,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5467 u114 114),Z940,Z940⟩,⟨Z1873,(R Z6896 u40 40),Z1873,Z1873⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z7497 u108 108),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4300 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),Z6294,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R Z7023 u108 108),Z2071,Z2071⟩,⟨Z3321,Z7637,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z578 76),(R Z4960 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z6682 u40 40) u52 52),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2344 u125 125),(R Z7166 u40 40),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3527⟩,⟨⟨(R u7 Z723 7),(R (R Z5316 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R Z6796 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7321,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z785 76),(R (R Z5344 u26 26) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1759 u114 114),(R Z6824 u40 40),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2700,Z7352,Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4176 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5841 u114 114),Z1044,Z1044⟩,⟨Z1931,Z6925,Z1931,Z1931⟩,⟨Z2965,(R Z7547 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4428,Z386,Z386⟩,⟨(R u56 Z1197 56),(R Z6410 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2128 121),Z7057,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z7718 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z628,(R (R (R Z5083 u26 26) u84 84) u90 90),Z628,Z628⟩,⟨(R u127 (R u95 Z1588 95) 127),Z6733,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R (R Z2427 u43 43) u63 63),Z7221,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3841,Z35,Z35⟩,⟨(R u1 Z814 1),(R (R (R Z5367 u26 26) u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1799 107),Z6856,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2758,Z7400,Z2758,Z2758⟩⟩,⟨⟨Z291,(R (R Z4254 u26 26) u90 90),Z291,Z291⟩,⟨Z1079,Z6033,Z1079,Z1079⟩,⟨Z1969,(R Z6954 u40 40),Z1969,Z1969⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7586 u52 52),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z447,Z4582,Z447,Z447⟩,⟨(R u57 Z1254 57),Z6506,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2233 107),Z7082,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,(R (R Z7757 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5151 u84 84) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u95 Z1634 95),Z6757,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7247,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z876,(R (R Z5398 u26 26) u90 90),Z876,Z876⟩,⟨Z1850,(R (R Z6879 u52 52) u108 108),Z1850,Z1850⟩,⟨(R u56 Z2831 56),(R Z7474 u40 40),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4282 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z6138,Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6991,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u95 Z3247 95) 127),(R Z7614 u108 108),(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4921 u26 26) u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u95 Z1373 95),(R Z6610 u40 40),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7131 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7828 u52 52) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z699,(R (R Z5204 u26 26) u90 90),Z699,Z699⟩,⟨(R u1 Z1666 1),Z6776,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z7299,Z2507,Z2507⟩,Z3725⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4091,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z964 u84 84),(R Z5494 u114 114),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1888,Z6900,Z1888,Z1888⟩,⟨(R u57 Z2936 57),Z7505,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4308 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z6318,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),(R (R Z7029 u40 40) u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3328,(R (R Z7650 u28 28) u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z586 76),Z5019,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z6710 u52 52),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),Z7177,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3533⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5321 u26 26) u90 90) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z6801 u40 40),Z1712,Z1712⟩,⟨Z2626,(R Z7327 u40 40),Z2626,Z2626⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R (R Z5348 u26 26) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1763 u114 114),Z6831,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7374,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨Z264,(R (R Z4191 u26 26) u90 90),Z264,Z264⟩,⟨Z1051,Z5974,Z1051,Z1051⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6931,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7557 u40 40) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4456,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1203,Z6426,Z1203,Z1203⟩,⟨(R Z2157 u46 46),Z7062,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3386,Z7722,Z3386,Z3386⟩⟩,⟨⟨Z635,(R Z5097 u84 84),Z635,Z635⟩,⟨(R u127 (R u95 Z1594 95) 127),Z6737,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u107 Z2434 107),Z7226,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R Z5374 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6863,Z1814,Z1814⟩,⟨(R Z2767 u125 125),(R Z7413 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z295,(R (R Z4259 u26 26) u90 90),Z295,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z6046,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1975,Z6964,Z1975,Z1975⟩,⟨(R u126 Z3201 126),(R Z7591 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4636,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 Z1279 121),(R Z6526 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z7094,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3446,(R (R Z7768 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z5178 u84 84) u114 114),Z680,Z680⟩,⟨(R u95 Z1639 95),(R Z6762 u52 52),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2484,Z7271,Z2484,Z2484⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5404 u26 26) u90 90) u114 114),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1857,Z6887,Z1857,Z1857⟩,⟨Z2863,(R (R Z7479 u40 40) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4288 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1124,(R Z6226 u52 52),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z7009,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7621 u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z4940 u26 26) u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1391 u123 123),(R Z6634 u40 40),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2321 u61 61),Z7152,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3510,(R (R Z7843 u40 40) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z703,Z5233,Z703,Z703⟩,⟨(R u1 Z1677 1),Z6780,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2521 57),Z7307,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z969,Z5588,Z969,Z969⟩,⟨Z1897,Z6906,Z1897,Z1897⟩,⟨(R u57 Z2941 57),Z7514,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4328,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z6350,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z7039,Z2083,Z2083⟩,⟨Z3339,(R Z7676 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u95 Z1485 95),Z6716,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2386 126),Z7196,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5327 u26 26) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1726,Z6806,Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z7332,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R (R (R Z5334 u26 26) u90 90) u114 114),Z774,Z774⟩,⟨Z1739,Z6812,Z1739,Z1739⟩,⟨Z2649,(R Z7339 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z5659,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1909,Z6916,Z1909,Z1909⟩,⟨(R u121 Z2951 121),(R Z7520 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4348 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6370,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 Z2115 121),Z7047,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3355,Z7705,Z3355,Z3355⟩⟩,⟨⟨Z602,(R (R (R Z5075 u26 26) u84 84) u90 90),Z602,Z602⟩,⟨(R u126 Z1541 126),Z6724,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2394 126),Z7209,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z800,(R (R Z5356 u26 26) u90 90),Z800,Z800⟩,⟨Z1788,(R Z6837 u52 52),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),Z7385,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4214,Z270,Z270⟩,⟨Z1064,Z6005,Z1064,Z1064⟩,⟨Z1957,Z6939,Z1957,Z1957⟩,⟨Z3071,(R Z7573 u40 40),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R Z4532 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6462,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2185 u108 108),Z7068,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3415,(R (R Z7743 u28 28) u40 40),Z3415,Z3415⟩⟩,⟨⟨Z651,(R Z5123 u84 84),Z651,Z651⟩,⟨Z1606,(R Z6746 u52 52),Z1606,Z1606⟩,⟨(R u127 Z2441 127),(R Z7234 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),(R (R Z5380 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,(R Z6870 u108 108),Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R Z7447 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4266 u26 26) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z6094 u52 52),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z6972 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),(R Z7596 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4674 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1361,(R (R Z6549 u28 28) u40 40),Z1361,Z1361⟩,⟨Z2259,(R Z7105 u52 52),Z2259,Z2259⟩,⟨Z3470,(R (R Z7808 u40 40) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z686,(R (R Z5196 u26 26) u90 90),Z686,Z686⟩,⟨Z1646,Z6767,Z1646,Z1646⟩,⟨Z2500,(R (R Z7283 u40 40) u108 108),Z2500,Z2500⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4060 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5425 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1868 u108 108),Z6893,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2874 u120 120),Z7494,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4295 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z6273 u40 40),Z1129,Z1129⟩,⟨Z2061,(R Z7017 u40 40),Z2061,Z2061⟩,⟨Z3317,(R Z7629 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4947 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6666 u52 52),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z7161 u52 52),Z2336,Z2336⟩,Z3522⟩,⟨⟨(R u7 Z714 7),(R (R Z5313 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z6791 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z7314,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z781 u12 12),(R (R Z5340 u26 26) u90 90),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1751,Z6818,Z1751,Z1751⟩,⟨(R Z2661 u123 123),(R Z7348 u40 40),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4168 u84 84) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R Z5739 u114 114),Z1028,Z1028⟩,⟨Z1922,Z6921,Z1922,Z1922⟩,⟨(R u121 Z2962 121),Z7539,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4382,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1194,(R Z6394 u52 52),Z1194,Z1194⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7054,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3373,Z7712,Z3373,Z3373⟩⟩,⟨⟨Z620,(R (R (R Z5080 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨(R u95 Z1580 95),Z6730,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2423 u43 43),(R Z7217 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,(R (R Z5363 u26 26) u90 90),Z804,Z804⟩,⟨Z1792,(R (R Z6843 u28 28) u40 40),Z1792,Z1792⟩,⟨Z2749,(R Z7391 u40 40),Z2749,Z2749⟩⟩,⟨⟨Z288,Z4227,Z288,Z288⟩,⟨Z1075,(R Z6022 u52 52),Z1075,Z1075⟩,⟨Z1963,Z6948,Z1963,Z1963⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7582,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4567 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z6486 u52 52),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z7075,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3425,(R (R Z7754 u28 28) u40 40),Z3425,Z3425⟩⟩,⟨⟨Z657,(R Z5138 u84 84),Z657,Z657⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6752,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2454,Z7242,Z2454,Z2454⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z859,(R (R Z5393 u26 26) u90 90),Z859,Z859⟩,⟨Z1845,(R (R Z6874 u40 40) u108 108),Z1845,Z1845⟩,⟨(R u56 Z2826 56),Z7465,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4274 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z6118,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z6986,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7611,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z505,(R Z4904 u84 84),Z505,Z505⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6566 u28 28),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2295,Z7122,Z2295,Z2295⟩,⟨Z3491,(R Z7821 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z693,(R (R Z5201 u26 26) u90 90),Z693,Z693⟩,⟨Z1658,Z6773,Z1658,Z1658⟩,⟨Z2504,Z7293,Z2504,Z2504⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z941,Z5468,Z941,Z941⟩,⟨Z1876,(R Z6897 u108 108),Z1876,Z1876⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7499 u52 52),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4305 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),Z6298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z7024,Z2074,Z2074⟩,⟨Z3322,(R Z7638 u40 40),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z580 76),Z4969,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z6686 u40 40),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u125 125),(R Z7167 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3528⟩,⟨⟨(R u71 Z733 71),(R (R Z5317 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z6798,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2585 u54 54),(R Z7322 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R (R Z5345 u26 26) u90 90),Z788,Z788⟩,⟨Z1760,(R Z6827 u52 52),Z1760,Z1760⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7356 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z247,(R Z4182 u84 84),Z247,Z247⟩,⟨Z1046,Z5958,Z1046,Z1046⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6926,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7552 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4430,Z387,Z387⟩,⟨(R u56 Z1198 56),Z6418,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2136,(R Z7058 u28 28),Z2136,Z2136⟩,⟨Z3382,(R Z7719 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z629,(R (R (R Z5084 u26 26) u84 84) u90 90),Z629,Z629⟩,⟨(R u127 (R u95 Z1589 95) 127),Z6734,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u107 Z2428 107),(R Z7222 u40 40),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z5368 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1802 107),Z6857,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2761,Z7405,Z2761,Z2761⟩⟩,⟨⟨Z292,(R (R Z4255 u26 26) u90 90),Z292,Z292⟩,⟨Z1082,Z6037,Z1082,Z1082⟩,⟨Z1971,(R Z6957 u52 52),Z1971,Z1971⟩,⟨(R (R Z3121 u108 108) u123 123),Z7587,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z458,Z4584,Z458,Z458⟩,⟨(R u121 Z1274 121),Z6510,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z7084,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3441,(R Z7758 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5153 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1635 95),Z6758,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7251 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z877,(R (R Z5399 u26 26) u90 90),Z877,Z877⟩,⟨Z1851,Z6884,Z1851,Z1851⟩,⟨(R u56 Z2832 56),Z7476,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4283 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z6162 u52 52),Z1119,Z1119⟩,⟨(R u71 Z2016 71),(R Z6995 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7618 u40 40),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4937 u26 26) u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1375,(R Z6614 u108 108),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z7145,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7835 u40 40) u52 52),Z3503,Z3503⟩⟩,⟨⟨Z700,(R (R Z5206 u26 26) u90 90),Z700,Z700⟩,⟨(R u1 Z1668 1),(R Z6777 u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z7300,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3727⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4108,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z966 u84 84),Z5519,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z6901,Z1893,Z1893⟩,⟨(R u57 Z2937 57),Z7506,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4316,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z6325,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R Z7031 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3331,Z7661,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z589 76),Z5040,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u95 Z1474 95),Z6713,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u126 Z2380 126),Z7182,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3534⟩,⟨⟨(R u71 Z742 71),(R (R Z5322 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,(R Z6802 u108 108),Z1718,Z1718⟩,⟨Z2630,(R Z7328 u108 108),Z2630,Z2630⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R Z5350 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1764 u114 114),Z6832,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7376,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z266,(R (R Z4192 u26 26) u90 90),Z266,Z266⟩,⟨Z1053,Z5985,Z1053,Z1053⟩,⟨Z1951,Z6932,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7561 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4464,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1210,(R Z6430 u40 40),Z1210,Z1210⟩,⟨(R Z2159 u46 46),(R Z7063 u40 40),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3388,(R (R Z7723 u40 40) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z646,(R Z5105 u84 84),Z646,Z646⟩,⟨(R u127 (R u95 Z1595 95) 127),Z6740,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u127 Z2435 127),Z7227,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z5375 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z6864 u40 40),Z1818,Z1818⟩,⟨(R Z2769 u125 125),Z7417,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z296,(R (R Z4260 u26 26) u90 90),Z296,Z296⟩,⟨(R Z1099 u54 54),(R Z6062 u28 28),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1976,Z6965,Z1976,Z1976⟩,⟨(R u126 Z3202 126),(R (R Z7592 u28 28) u40 40),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4644,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 Z1280 121),(R Z6538 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7096,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3451,(R Z7798 u40 40),Z3451,Z3451⟩⟩,⟨⟨Z681,(R (R Z5181 u84 84) u114 114),Z681,Z681⟩,⟨(R u95 Z1640 95),Z6763,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2488,(R Z7273 u40 40),Z2488,Z2488⟩,Z3670⟩⟩,⟨⟨⟨Z88,(R Z4052 u84 84),Z88,Z88⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5406 u26 26) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1860,Z6888,Z1860,Z1860⟩,⟨Z2864,(R (R Z7481 u40 40) u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4290 u26 26) u90 90) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1125,Z6229,Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z7010,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7622,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z4942 u26 26) u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u76 Z1426 76),(R Z6638 u108 108),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2325,(R Z7153 u40 40),Z2325,Z2325⟩,⟨Z3515,(R (R (R Z7844 u40 40) u52 52) u108 108),Z3515,Z3515⟩⟩,⟨⟨Z704,(R Z5241 u114 114),Z704,Z704⟩,⟨Z1680,Z6782,Z1680,Z1680⟩,⟨(R u121 Z2544 121),Z7308,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z971,Z5606,Z971,Z971⟩,⟨Z1899,Z6910,Z1899,Z1899⟩,⟨(R u57 Z2945 57),Z7515,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4332,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6354,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2089 57),Z7040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,(R Z7690 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5061 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u95 Z1487 95),Z6717,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2388 126),Z7202,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨(R u71 Z749 71),(R (R Z5328 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1729,Z6807,Z1729,Z1729⟩,⟨(R Z2637 u52 52),(R Z7333 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29574 ok29574)
