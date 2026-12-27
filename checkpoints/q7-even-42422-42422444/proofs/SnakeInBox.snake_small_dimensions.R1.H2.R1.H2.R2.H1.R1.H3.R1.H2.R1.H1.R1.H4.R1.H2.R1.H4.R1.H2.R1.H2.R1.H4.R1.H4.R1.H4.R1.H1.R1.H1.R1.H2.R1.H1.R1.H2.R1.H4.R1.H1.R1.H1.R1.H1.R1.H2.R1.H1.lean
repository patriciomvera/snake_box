import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422911560) (lf 7969903258232626429990) (lf 57349)) (node (lf 32438613270563) (lf 6715389547731715719196) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 123158187950144) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 693629111553441800) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 954863185889493046) (lf 1071964470836248644) (lf 352267)) (node (lf 12953460881) (lf 1116978477548650524) (lf 12953460881) (lf 12953460881)) (node (lf 122610110881943) (lf 1117015867118256212) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227907) (lf 855765302456254476) (lf 3227907) (lf 3227907))) (node (node (lf 5570207763) (lf 128657893974122) (lf 5570207763) (lf 5570207763)) (node (lf 105015575691422) (lf 7379562415175108132908) (lf 105015575691422) (lf 105015575691422)) (node (lf 123160269275294) (lf 1130534358286712852) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178801) (lf 7453232284685629177876) (lf 3178801) (lf 3178801))) (node (node (lf 120956816408716) (lf 15301640250) (lf 120956816408716) (lf 120956816408716)) (node (lf 1646665) (lf 1026943872557416502) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535475786) (lf 12752191605) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3375461) (lf 828755800259641370) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597573) (lf 15435874315) (lf 972878686393663536) (lf 1597573)) (node (lf 59926672416811) (lf 864776894657544220) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 8633995070778330677320) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 747672309632122888) (lf 974951) (lf 974951))) (node (node (lf 112711552835717) (lf 900825483422728203) (lf 112711552835717) (lf 112711552835717)) (node (lf 12349489300) (lf 1116992771199516712) (lf 12349489300) (lf 12349489300)) (node (lf 123709622509781) (lf 1053967664244621402) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178765) (lf 7453178237092054122508) (lf 3178765) (lf 3178765))) (node (node (lf 1243008891726479364) (lf 15033663516) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5033730115) (lf 7822338316140471222316) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 765696606900404250) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 81369229738004) (lf 3375425) (lf 3375425))) (node (node (lf 999903581552459926) (lf 15034024008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118760746287240) (lf 109957203165242) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742821) (lf 138001863278660) (lf 7315742821) (lf 7315742821)) (node (lf 3309935) (lf 8191264180520473935898) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 12752191568) (lf 4630618117)) (node (lf 1062946280693907596) (lf 8486367050803601473564) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726248130400632852) (lf 954875277229064268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130777) (lf 101164197216264) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302673) (lf 112159514902604) (lf 1302673) (lf 1302673)) (node (lf 135802505322647) (lf 1026932871938015272) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130488177992351752) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 792710505600253964) (lf 3162391) (lf 3162391))) (node (node (lf 118208171532435) (lf 15704342568) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042086981) (lf 1026915279752085548) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 16844898336) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 747680006213517334) (lf 3490121) (lf 3490121))) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 1053954476615417994) (lf 117653784674362) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 111063425695776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 9328607272) (lf 999917876880851032) (lf 581639)) (node (lf 16040452263) (lf 8486421093999130017820) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 1053965471798083660) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1941725) (lf 999873890375745544) (lf 1941725) (lf 1941725))) (node (node (lf 3288473613) (lf 117656804606038) (lf 3288473613) (lf 3288473613)) (node (lf 1414163272302936090) (lf 1117021358502264872) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101304989) (lf 1130488178260787212) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 675621313334919188) (lf 3326241) (lf 3326241))) (node (node (lf 711654513434574986) (lf 109963377180726) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8412670172896167502018) (lf 1008911881861595190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 1130500274902138922) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359063) (lf 82468741365782) (lf 3359063) (lf 3359063))) (node (node (lf 88859811084653856798556166) (lf 16644833400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793849485) (lf 7822320312737077985344) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941681) (lf 666607516339306504) (lf 1941681) (lf 1941681)) (node (lf 100064886702087) (lf 909828290939273254) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 548869) (lf 14227767307) (lf 7453277332776530870314) (lf 548869)) (node (lf 90068884478223274941366282) (lf 7527046286976412385308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1026943873228505152) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 747672307484590088) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 123157517262902) (lf 999910174259494982) (lf 1400971)) (node (lf 3691405331) (lf 8486529180390187106332) (lf 3691405331) (lf 3691405331)) (node (lf 1108007568621101266) (lf 1053959967663145046) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3318163) (lf 666609716033650700) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1117018060974129252) (lf 10403094675) (lf 10403094675)) (node (lf 175926223011872) (lf 1008911881190506540) (lf 175926223011872) (lf 175926223011872)) (node (lf 1153045214564942040) (lf 1130496975025029142) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 792714902975676436) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 109964048269376) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852103) (lf 8634112154473037873206) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164155175485482) (lf 16845832272) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506533) (lf 101165405093914) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204363) (lf 16643981319) (lf 882802288686039088) (lf 1204363)) (node (lf 11068532865974057410602) (lf 85767947239452) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14430150867) (lf 8486457146985404858440) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 828755799051681800) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 1026926274868150283) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1396146124410372118) (lf 136347495383080) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 136904298930391) (lf 1117018066946818148) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 882782497342226444) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670547) (lf 11543085096) (lf 117108525670547) (lf 117108525670547)) (node (lf 5570650179) (lf 8412634126500250615852) (lf 5570650179) (lf 5570650179)) (node (lf 15772442819) (lf 138001461231642) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 8191264177221939052564) (lf 3547567) (lf 3547567))) (node (node (lf 1297054836638056464) (lf 136352864600136) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 58829979639883) (lf 954875276826345530) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693613) (lf 16844980294) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 91264163037216) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122437) (lf 85771235835932) (lf 909834889216999492) (lf 1122437)) (node (lf 7449485359) (lf 7822320292945868685340) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237843) (lf 8634031101774372962380) (lf 121510599237843) (lf 121510599237843)) (node (lf 16711884985) (lf 104462732017672) (lf 16711884985) (lf 16711884985))) (node (node (lf 1433739) (lf 1026932874287022156) (lf 1433739) (lf 1433739)) (node (lf 9076626847213796245654) (lf 123159530078248) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1130500272620437512) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293463) (lf 101164465651724) (lf 3293463) (lf 3293463))) (node (node (lf 963857191810515078) (lf 105564659515436) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111478853827) (lf 1035951071141085228) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 138004682096672) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 792716002487304214) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 15034138710) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140427) (lf 125351037190202) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449960495) (lf 6493884492663606050824) (lf 7449960495) (lf 7449960495)) (node (lf 3441021) (lf 972885277557686304) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 94561892663307) (lf 107764890861636) (lf 1122313)) (node (lf 35737416605737) (lf 954848888949997596) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 963886874530332756) (lf 52232775720983) (lf 52232775720983)) (node (lf 25636552814) (lf 972852292208951304) (lf 25636552814) (lf 25636552814))) (node (node (lf 5435957257) (lf 1053959969877868630) (lf 5435957257) (lf 5435957257)) (node (lf 4094124077) (lf 1008906383632285740) (lf 4094124077) (lf 4094124077)) (node (lf 1008927826794610844) (lf 792710508083281932) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309863) (lf 7231817312605183361044) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 12214550582) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 7896107283534492270646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892553) (lf 138000118366250) (lf 1892553) (lf 1892553)) (node (lf 3277145) (lf 972859988790345750) (lf 3277145) (lf 3277145))) (node (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464516) (lf 9150485886046581620800) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958563) (lf 8191020976244990836744) (lf 958563) (lf 958563)) (node (lf 10470121500) (lf 1071957877524906022) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 286739) (lf 1138778) (lf 999900283755282474) (lf 286739)) (node (lf 783720904639398026) (lf 8412490002516081475612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535523156041) (lf 8486529200181396406336) (lf 44535523156041) (lf 44535523156041)) (node (lf 991349) (lf 882780298318970888) (lf 991349) (lf 991349))) (node (node (lf 80999653353768227677749252) (lf 112159514787898) (lf 130849266335814) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 9150638988642703196188) (lf 1466531) (lf 1466531)) (node (lf 1108007568621101206) (lf 1053965472469172310) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3547567) (lf 5682272791614206427148) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 141300197695665) (lf 9150449846254446313516) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668568) (lf 1130511268676403222) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522871) (lf 101165002440724) (lf 3522871) (lf 3522871))) (node (node (lf 6375596059) (lf 15033958464) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 918839882200645690) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 138001864179780) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457383) (lf 909831588668850202) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 85764591550475) (lf 96762392526896) (lf 1597587)) (node (lf 11879686315) (lf 1053928081825677340) (lf 11879686315) (lf 11879686315)) (node (lf 14430134419) (lf 1026930672914874440) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 792708305905909768) (lf 16577781975) (lf 16577781975))) (node (node (lf 385041) (lf 954873077803057159) (lf 385041) (lf 385041)) (node (lf 101717107957911) (lf 918844280247222312) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762026697) (lf 137998776573974) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244303) (lf 972854491231813644) (lf 3244303) (lf 3244303))) (node (node (lf 14295474325) (lf 13422362664) (lf 14295474325) (lf 14295474325)) (node (lf 15235326147) (lf 954857685043019820) (lf 15235326147) (lf 15235326147)) (node (lf 59930162520133) (lf 137999044706330) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342661) (lf 1071938082557263892) (lf 3342661) (lf 3342661))) (node (node (lf 2886000675) (lf 15034056780) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1035940071326974010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 138002265931850) (lf 15906726093) (lf 15906726093)) (node (lf 3375481) (lf 96761721258016) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221601413) (lf 1026906483658555403) (lf 111063023042630) (lf 13221601413)) (node (lf 11879702699) (lf 8486403079600620503068) (lf 11879702699) (lf 11879702699)) (node (lf 121510330785941) (lf 9150548943038434689100) (lf 121510330785941) (lf 121510330785941)) (node (lf 892989) (lf 882780298453483528) (lf 892989) (lf 892989))) (node (node (lf 1695879) (lf 1053954472319729740) (lf 1695879) (lf 1695879)) (node (lf 16711622839) (lf 15033122856) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 137997836664840) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 104463000535052) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 11543461932) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 8634103141776224976940) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012121219110) (lf 138001058676774) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260753) (lf 909828289865531414) (lf 3260753) (lf 3260753))) (node (node (lf 1876141) (lf 1835098) (lf 1876141) (lf 1876141)) (node (lf 59928820162629) (lf 126458870415418) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943847) (lf 630578719991365640) (lf 16040943847) (lf 16040943847)) (node (lf 3359103) (lf 118753162035232) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205152083120300038) (lf 94564040146951) (lf 12751339590) (lf 9740205152083120300038)) (node (lf 11215908654132681342992) (lf 9150539909450900865052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65427317907527) (lf 9150548947436481200212) (lf 65427317907527) (lf 65427317907527)) (node (lf 17249018081) (lf 8781623031379431981064) (lf 17249018081) (lf 17249018081))) (node (node (lf 9731940489) (lf 126453166162010) (lf 9731940489) (lf 9731940489)) (node (lf 4094009373) (lf 900814488306401324) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 137998105182220) (lf 6376087631) (lf 6376087631)) (node (lf 3244331) (lf 765693303332274196) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 1008918478931460150) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711983305) (lf 1130525563669954602) (lf 16711983305) (lf 16711983305)) (node (lf 3473755) (lf 104463939665946) (lf 3473755) (lf 3473755))) (node (node (lf 1035927981531652230) (lf 864776894657396764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 1008918479602548800) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 6124994647185017716744) (lf 974899) (lf 974899)) (node (lf 1138728) (lf 972881984257458214) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 1106053) (lf 15301927012) (lf 909820588586516522) (lf 1106053)) (node (lf 1053937981793255562) (lf 819740897981153308) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513254010252492816) (lf 918844281186779208) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991351) (lf 972852292208558088) (lf 991351) (lf 991351))) (node (node (lf 112710479126669) (lf 15032860683) (lf 999917870841004112) (lf 112710479126669)) (node (lf 1515699) (lf 963864884028997672) (lf 1515699) (lf 1515699)) (node (lf 66526426882133) (lf 126458870415450) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 828747003226963980) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922736) (lf 8412616112101741101100) (lf 140750441922736) (lf 140750441922736)) (node (lf 7181475939) (lf 1130525562327777302) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 882786895523250196) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 112163608428616) (lf 14966579355) (lf 14966579355)) (node (lf 14564270277) (lf 1026926274868150330) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023324234301610) (lf 138003609010270) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457387) (lf 909811792090808346) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 864776894657298443) (lf 972874282441506864) (lf 872488965)) (node (lf 11879686285) (lf 7822284264148849655836) (lf 11879686285) (lf 11879686285)) (node (lf 46734814781461) (lf 8486529204579442917448) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 104465953783816) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647215) (lf 1053952273296474184) (lf 647215) (lf 647215)) (node (lf 101717107859607) (lf 1117002666804314152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570708) (lf 1130480481410842632) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856606773254) (lf 737320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1613893) (lf 963864884297777196) (lf 1613893) (lf 1613893)) (node (lf 1603345246266892356) (lf 138000118136864) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3260743) (lf 909809593067241494) (lf 3260743) (lf 3260743))) (node (node (lf 1368227) (lf 136353133035596) (lf 1368227) (lf 1368227)) (node (lf 1053955576194228418) (lf 1026937269984591930) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1941677) (lf 138003608223824) (lf 1941677) (lf 1941677)) (node (lf 3473785) (lf 111063023042592) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 94560953106439) (lf 111063023091786) (lf 1105927)) (node (lf 11745452199) (lf 7896125283639350624284) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 1053954470105006156) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056429) (lf 8191237149027105013768) (lf 2056429) (lf 2056429))) (node (node (lf 7600842271574581133446) (lf 123159530528852) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 33539064422427) (lf 125359358771240) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241755165) (lf 1130525561388253192) (lf 6241755165) (lf 6241755165)) (node (lf 3178785) (lf 7969903243938975268876) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 128654404042796) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111478853765) (lf 100061598400566) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 1130514568285077542) (lf 16577847527) (lf 16577847527)) (node (lf 3391829) (lf 104463671623702) (lf 3391829) (lf 3391829))) (node (node (lf 30239724216359) (lf 16643981402) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939107644646129676) (lf 1053968763756265530) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1076488969238724782) (lf 6124985639985762959368) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3473791) (lf 7453277330577507614758) (lf 3473791) (lf 3473791)))) (node (node (node (lf 109960827576452) (lf 1053936880133685292) (lf 999917877283504216) (lf 109960827576452)) (node (lf 12953460911) (lf 123155772031004) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215151126) (lf 1117009263874228308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248821441) (lf 6124985642184786214924) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 125359358771207) (lf 1204243) (lf 1204243)) (node (lf 105565935550638) (lf 1026915279751823404) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162911) (lf 137998641659924) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375405) (lf 909808493555613716) (lf 3375405) (lf 3375405))) (node (node (lf 85837127663780156267462668) (lf 14227767354) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217785703672605851654) (lf 1008923976489680950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084331) (lf 1130514568956166192) (lf 61030211084331) (lf 61030211084331)) (node (lf 3277151) (lf 972862187813208090) (lf 3277151) (lf 3277151))) (node (node (lf 162730472685576) (lf 85767947091996) (lf 162730472685576) (lf 162730472685576)) (node (lf 5436465223) (lf 9150503900445091135552) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 675614715594063880) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 12885426187) (lf 909818389160575014) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 90117) (lf 13691314252) (lf 8781559997477323096102) (lf 90117)) (node (lf 58827831877675) (lf 774704901707366428) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1026926274868363328) (lf 7449731147) (lf 7449731147)) (node (lf 2056419) (lf 828747002958528520) (lf 2056419) (lf 2056419))) (node (node (lf 614411) (lf 100064886997046) (lf 972885277557784644) (lf 614411)) (node (lf 864788446912544912) (lf 1026943870812586012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804250415255) (lf 8634112170965712289876) (lf 135804250415255) (lf 135804250415255)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 136354475335800) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 7527136367765052981292) (lf 1581121) (lf 1581121)) (node (lf 122609909481630) (lf 1130488178931875862) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211569) (lf 747678907372978196) (lf 3211569) (lf 3211569))) (node (node (lf 990878240020267148) (lf 15435874362) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1035951071812173878) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535475754) (lf 16845881528) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391845) (lf 7453250302382673575962) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204359) (lf 15704342535) (lf 1071957878195994672) (lf 1204359)) (node (lf 59926403964941) (lf 900805692213379100) (lf 59926403964941) (lf 59926403964941)) (node (lf 5704933395) (lf 9150503904843137646664) (lf 5704933395) (lf 5704933395)) (node (lf 974935) (lf 7453232278088559411208) (lf 974935) (lf 974935))) (node (node (lf 112711552966797) (lf 954868679756480523) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 6040272936) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 1117018059967332442) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195149) (lf 7969687071156861091852) (lf 3195149) (lf 3195149))) (node (node (lf 10182981046450943836164) (lf 125354795368476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5033746499) (lf 7896125292435443646508) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1130496975293464602) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 972858889278636052) (lf 3408193) (lf 3408193))) (node (node (lf 35736342749213) (lf 125357748158536) (lf 35736342749213) (lf 35736342749213)) (node (lf 1663051) (lf 123158724673594) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 1130522266879852612) (lf 7315742797) (lf 7315742797)) (node (lf 3342703) (lf 8781559990880253329434) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630683653) (lf 963856087935844363) (lf 118760007991384) (lf 4630683653)) (node (lf 1433647) (lf 8633941003393546321948) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 1008922878454431820) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130745) (lf 972878683709308936) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433745) (lf 123158993141767) (lf 1433745) (lf 1433745)) (node (lf 7010591510958326464662) (lf 1053954470104891432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 137997836353544) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211543) (lf 104465953816588) (lf 3211543) (lf 3211543))) (node (node (lf 118209782145171) (lf 16643981352) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926090784102505085681668) (lf 1035922479141044268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 138002265882656) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 7453232285785140805654) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 128657088397396) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576127045770) (lf 123159664312378) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960551) (lf 5534653800828964536328) (lf 7449960551) (lf 7449960551)) (node (lf 3375485) (lf 118760007204896) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122439) (lf 126450682626059) (lf 1071975470918910040) (lf 1122439)) (node (lf 16040583343) (lf 8633995046589074866204) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573102740) (lf 8634103159368411021388) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754267504860) (lf 1071931485487415304) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 5435957261) (lf 117657073041494) (lf 5435957261) (lf 5435957261)) (node (lf 11584825526706189451290) (lf 819749694074175532) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832804045) (lf 137998104789004) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 6272586620770541846548) (lf 3162407) (lf 3162407))) (node (node (lf 86871888846986) (lf 112162400469046) (lf 86871888846986) (lf 86871888846986)) (node (lf 7822338331541218279556) (lf 8412580088802280210486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 138001058709546) (lf 1892581) (lf 1892581)) (node (lf 3490135) (lf 972859988790263830) (lf 3490135) (lf 3490135))) (node (node (lf 88859811120682653817520134) (lf 126459138850916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 900825484630753344) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105521) (lf 7453151213295266594824) (lf 2105521) (lf 2105521)) (node (lf 117656804573195) (lf 101166210482214) (lf 117656804573195) (lf 117656804573195))))) (node (node (node (node (lf 155659) (lf 14362402902) (lf 104465954062378) (lf 155659)) (node (lf 90068884532267570048622602) (lf 7822194192156302082076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1035951072483262528) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 765686706262507528) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 1026920777309929483) (lf 1071967769371164742) (lf 1663115)) (node (lf 3959840803) (lf 8634103132980131954716) (lf 3959840803) (lf 3959840803)) (node (lf 999917878962176150) (lf 1117010363385856086) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 12013707411) (lf 12013707411)) (node (lf 1441187618913386528) (lf 8412580083304722071596) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709958095064) (lf 1130500273559961622) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326257) (lf 7453277320681902964756) (lf 3326257) (lf 3326257))) (node (node (lf 2214846487) (lf 112163071557696) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 9150620988537844842550) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900137643) (lf 138003206307928) (lf 130307900137643) (lf 130307900137643)) (node (lf 3539301) (lf 909828290133966874) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335435) (lf 16644104312) (lf 882802289357127728) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 123155771768860) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916739) (lf 1008923977697640520) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980976582794) (lf 1053947873035026443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1396180759362289702) (lf 918839882200645672) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 136903762043081) (lf 1117019166458445926) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326221) (lf 76970511826956) (lf 3326221) (lf 3326221))) (node (node (lf 14295408787) (lf 12214255656) (lf 14295408787) (lf 14295408787)) (node (lf 6644392003) (lf 8486421102795223040044) (lf 6644392003) (lf 6644392003)) (node (lf 15772442787) (lf 1130511268944838682) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 8781559987581718446100) (lf 3178821) (lf 3178821))) (node (node (lf 10625612834976808796176) (lf 116561923440716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99739700883462732043010058) (lf 112156226453562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 138003205521478) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 909818389160312864) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221568645) (lf 123155772399644) (lf 107764488208452) (lf 13221568645)) (node (lf 3154468903) (lf 900805693421453340) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 9150539935839179931724) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315055288) (lf 909831587460890632) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1695883) (lf 1026932871938015243) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651826838) (lf 1026937269984591912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 138001058430984) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 972878683977744396) (lf 3326231) (lf 3326231))) (node (node (lf 963870385950048390) (lf 109962706092076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747289283) (lf 1053965469650599980) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365639) (lf 1130496976098770982) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 7453277321781414592534) (lf 3178833) (lf 3178833))) (node (node (lf 1417379) (lf 125358687682646) (lf 1417379) (lf 1417379)) (node (lf 44535388921869) (lf 126450683035706) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 7231754255613330292744) (lf 7449927759) (lf 7449927759)) (node (lf 3473789) (lf 5369282592) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740061023700435124228) (lf 94567328596012) (lf 972885284402954308) (lf 9740061023700435124228)) (node (lf 35737416572945) (lf 1008922875233206300) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106488855) (lf 1008923978502946900) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636552798) (lf 999873890375827464) (lf 25636552798) (lf 25636552798))) (node (node (lf 3288604689) (lf 1117010364392734806) (lf 3288604689) (lf 3288604689)) (node (lf 4094124061) (lf 8412535047308448284716) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 138001058463756) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 693635711173345300) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 15033876534) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172896167501956) (lf 900819987072614454) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999689) (lf 909820591069544490) (lf 16711999689) (lf 16711999689)) (node (lf 3359067) (lf 999881586957221910) (lf 3359067) (lf 3359067))) (node (node (lf 819750800901554310) (lf 136355146301546) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 990904631520952460) (lf 7822338327135587500096) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958547) (lf 8781316786604770230280) (lf 958547) (lf 958547)) (node (lf 327687) (lf 882809991709884454) (lf 327687) (lf 327687))))) (node (node (node (node (lf 548883) (lf 1835143) (lf 909831589742592042) (lf 548883)) (node (lf 8633859947400709554314) (lf 8486276978811053899804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396576851988690042896) (lf 8634103152771341254720) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958565) (lf 74771488571400) (lf 958565) (lf 958565))) (node (node (lf 81000833945388945089052676) (lf 6040272907) (lf 1071975465952673862) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 94561892663336) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 1117015867252473942) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 7453160222693544607756) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 10469457948) (lf 14161207443) (lf 14161207443)) (node (lf 106115624272048) (lf 7527172396562072010796) (lf 106115624272048) (lf 106115624272048)) (node (lf 140752589652184) (lf 137998776188950) (lf 140752589652184) (lf 140752589652184)) (node (lf 3359035) (lf 909828289731313684) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 48933166948361) (lf 954868679756480570) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 16845881414) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 104463940059162) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 774704900767711243) (lf 909823887121399856) (lf 1597603)) (node (lf 97318390292621) (lf 1116978477548388380) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 1117002666804461640) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781943) (lf 7453277314084833198088) (lf 16577781943) (lf 16577781943))) (node (node (lf 385035) (lf 954873077803057163) (lf 385035) (lf 385035)) (node (lf 105015777091751) (lf 954873077803057192) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930377) (lf 137999045009434) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687))) (node (node (lf 14295408773) (lf 13690830888) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 1008922876306948140) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426180) (lf 1130525562596212762) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162439) (lf 693636810684973078) (lf 3162439) (lf 3162439))) (node (node (lf 3422871587) (lf 125358016593996) (lf 3422871587) (lf 3422871587)) (node (lf 113813212455107) (lf 1053954470104891450) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726061) (lf 1130525565817438282) (lf 15906726061) (lf 15906726061)) (node (lf 3408249) (lf 909823886718533664) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1220741) (lf 1026906486276390940) (lf 12348686406) (lf 1220741)) (node (lf 11879702695) (lf 8633977032190565351452) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 123158993256524) (lf 121510599237829) (lf 121510599237829)) (node (lf 761917) (lf 7453367386077380771848) (lf 761917) (lf 761917))) (node (node (lf 1433759) (lf 1117004867103031372) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 125351037190184) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869853) (lf 1130514566271811592) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 7453367388276404027404) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 15033794604) (lf 32437539397651) (lf 32437539397651)) (node (lf 125907840344261) (lf 9150620983040286703660) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208400238163494748198) (lf 138001461329958) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293521) (lf 101165136740374) (lf 3293521) (lf 3293521))) (node (node (lf 1876101) (lf 15301640282) (lf 1876101) (lf 1876101)) (node (lf 44535388872717) (lf 128657893703738) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 5534689829625983565832) (lf 16040943823) (lf 16040943823)) (node (lf 3383707) (lf 828755801064947750) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79174032212100) (lf 94567328858156) (lf 118760007204934) (lf 79174032212100)) (node (lf 11215908654132681310224) (lf 963856088204754972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 123159530127444) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018049) (lf 5534689831825006821388) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456909) (lf 128649974726667) (lf 11879456909) (lf 11879456909)) (node (lf 106115691372719) (lf 918828887084318764) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087583) (lf 1130525561656688652) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 104463537012756) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 12885426234) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687899719) (lf 8412634131997808754742) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040009) (lf 1130534359763107882) (lf 2040009) (lf 2040009)) (node (lf 3490139) (lf 882790193923620890) (lf 3490139) (lf 3490139))) (node (node (lf 8486322024707295297670) (lf 900805692213231644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1062970472097415308) (lf 8412634137495366893632) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811091) (lf 6493929528659879837704) (lf 811091) (lf 811091)) (node (lf 11543085067) (lf 882796791127900198) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1138821) (lf 15301640203) (lf 104465954111536) (lf 1138821)) (node (lf 1417261) (lf 7379517370382741323804) (lf 1417261) (lf 1417261)) (node (lf 1513254010118275088) (lf 1008918480139419720) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121147495) (lf 1071931485487104008) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552868493) (lf 15033524282) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416606357) (lf 94564040146984) (lf 12416606357) (lf 12416606357)) (node (lf 66526426882121) (lf 128657893703770) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 855768600991186956) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 140750441873584) (lf 8486403088396713525292) (lf 140750441873584) (lf 140750441873584)) (node (lf 7181492323) (lf 1130534358420930582) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 882786896194338836) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 119310502109321) (lf 1053947873035026490) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224435015574619766954) (lf 138004682752110) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3506539) (lf 84667764621338) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409359877) (lf 918820090991050759) (lf 107764891713604) (lf 1409359877)) (node (lf 15906250925) (lf 864776896402423836) (lf 15906250925) (lf 15906250925)) (node (lf 51133264076869) (lf 8634103157169387765832) (lf 51133264076869) (lf 51133264076869)) (node (lf 206716307161204) (lf 882806691161735176) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81605370723245044590002182) (lf 954875280248963148) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 954875276826345512) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117012018962530504) (lf 666607519493423112) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195157) (lf 7231916387398939181068) (lf 3195157) (lf 3195157))) (node (node (lf 10256777031044682629126) (lf 1835048) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 46734412161093) (lf 1008923975818592300) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676963) (lf 138000520839200) (lf 15906676963) (lf 15906676963)) (node (lf 3293511) (lf 82468741054486) (lf 3293511) (lf 3293511))) (node (node (lf 1400995) (lf 117661971955796) (lf 1400995) (lf 1400995)) (node (lf 927853687049044106) (lf 1035944469373550650) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 138004682096720) (lf 15906676941) (lf 15906676941)) (node (lf 3506553) (lf 12348686368) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 94567060045864) (lf 972888582535184458) (lf 73735)) (node (lf 12819226795) (lf 918820091930968092) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217476) (lf 1117004865827717196) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056413) (lf 909801896486158344) (lf 2056413) (lf 2056413))) (node (node (lf 1187857) (lf 1026937272333533268) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 136354475212840) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839352759550854397980) (lf 1130534357481406472) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3211553) (lf 8781559983183671934988) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 136350985551916) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377247941) (lf 123157516599350) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 137999850012710) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 972881983183716374) (lf 3424597) (lf 3424597))) (node (node (lf 56628003282983) (lf 15302656100) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849541) (lf 1117019159478976570) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958125) (lf 6493920521460625080328) (lf 1958125) (lf 1958125)) (node (lf 3539327) (lf 104465954029606) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 107757508804676) (lf 1138699)) (node (lf 106114751766673) (lf 1026906483659063324) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610110882003) (lf 1026943874570682452) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 6272559594774731063308) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 125359359090788) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550622) (lf 1035922479140782124) (lf 105565935550622) (lf 105565935550622)) (node (lf 123160269340878) (lf 1130494775867523092) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391789) (lf 972858889278324756) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 14362001466) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821732469624815622) (lf 9150548930943806783542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930564976683) (lf 138000521101360) (lf 59930564976683) (lf 59930564976683)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 162730942472200) (lf 123155771621404) (lf 162730942472200) (lf 162730942472200)) (node (lf 6376005711) (lf 954868680159297600) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 7453160220494521352200) (lf 2056439) (lf 2056439)) (node (lf 13422362631) (lf 91264834388006) (lf 13422362631) (lf 13422362631)))))) (node (node (node (node (node (lf 155653) (lf 13690830859) (lf 972868784883367974) (lf 155653)) (node (lf 58827831894059) (lf 7084324429206577840156) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1035933474257322048) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 693629114103578632) (lf 2056403) (lf 2056403))) (node (node (lf 1155211) (lf 123157516566535) (lf 999906875724660804) (lf 1155211)) (node (lf 1466419) (lf 1035951070067343388) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 123159664345174) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260675) (lf 666609715362562060) (lf 3260675) (lf 3260675))) (node (node (lf 3422740499) (lf 136354475368568) (lf 3422740499) (lf 3422740499)) (node (lf 35738221944865) (lf 7896071249239915102252) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025212121) (lf 137998775877654) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244337) (lf 828755799856988180) (lf 3244337) (lf 3244337))) (node (node (lf 120956816359564) (lf 15704342586) (lf 120956816359564) (lf 120956816359564)) (node (lf 48933166964805) (lf 1117015865104990262) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164705535279146) (lf 16845832262) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3424613) (lf 792718201510559770) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335431) (lf 15704342539) (lf 909831590145245232) (lf 1335431)) (node (lf 59926672416781) (lf 918820090991296540) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107619411) (lf 954873078205808712) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 747672310303211528) (lf 974903) (lf 974903))) (node (node (lf 6346382602072256233604) (lf 963875879145439243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30239992635415) (lf 15032860712) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043093) (lf 1053968763756265562) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 765688905285763084) (lf 3244301) (lf 3244301))) (node (node (lf 1243039678052057092) (lf 128653330300956) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5570617411) (lf 918828888023990316) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 1071938082557181972) (lf 3440961) (lf 3440961))) (node (node (lf 35736342732817) (lf 126457259802696) (lf 35736342732817) (lf 35736342732817)) (node (lf 50032947060803) (lf 1026930672914726970) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315742765) (lf 1130525565414785092) (lf 7315742765) (lf 7315742765)) (node (lf 3482023) (lf 972862187813601306) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 963856091493089308) (lf 122058542874718) (lf 9463472261)) (node (lf 3288719403) (lf 9150449837458353291292) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 8412670172889455689804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775325369) (lf 1071957875511640072) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695889) (lf 123158993141771) (lf 1695889) (lf 1695889)) (node (lf 9076653869361651925158) (lf 1117004865827602472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1130494775062216712) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227927) (lf 882806691430170636) (lf 3227927) (lf 3227927))) (node (node (lf 118209782210711) (lf 100067101294636) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681079912863791333380) (lf 1053936877918961708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941733) (lf 16844980256) (lf 1941733) (lf 1941733)) (node (lf 3244363) (lf 747680006884605974) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 136353669906516) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1053959967663112250) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 5682227753418909384712) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391869) (lf 107756837699616) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 1071978769453793374) (lf 1237127)) (node (lf 1450033) (lf 9150503880653881835548) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 9150611993433217990732) (lf 1761367) (lf 1761367)) (node (lf 7986864223) (lf 909801896888844296) (lf 7986864223) (lf 7986864223))) (node (node (lf 2214731785) (lf 123159664312331) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 7379517379178834346028) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832803997) (lf 1130494775330652172) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 828747003763834900) (lf 3227943) (lf 3227943))) (node (node (lf 85772310036618) (lf 116560447045686) (lf 85772310036618) (lf 85772310036618)) (node (lf 8412634141899923931268) (lf 7527172402059630149686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023753) (lf 138001461362730) (lf 15504023753) (lf 15504023753)) (node (lf 3178841) (lf 1071939182068809750) (lf 3178841) (lf 3178841))) (node (node (lf 88859811120685952419553286) (lf 128658162139236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 1008916280579260480) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753462198448) (lf 666607517010395144) (lf 140753462198448) (lf 140753462198448)) (node (lf 15033491467) (lf 972878685722574886) (lf 15033491467) (lf 15033491467))))) (node (node (node (node (lf 286731) (lf 14362435670) (lf 909828291207708714) (lf 286731)) (node (lf 90068884532267569981440010) (lf 774704903854850076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1053965470992777280) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 792708304429383688) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 1026920779927552054) (lf 118753162035270) (lf 1155085)) (node (lf 3959840787) (lf 9150611967044938924060) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 1026943874704900182) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 10469310492) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389105) (lf 8486367059599694495788) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942040) (lf 138001058545686) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 792714903646765076) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 9150639002936354357302) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407411962059) (lf 138003608961118) (lf 131407411962059) (lf 131407411962059)) (node (lf 3359079) (lf 101165405175834) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 16643981323) (lf 7969876242132420296752) (lf 1597579)) (node (lf 11068532865973856059404) (lf 1026906483658801180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14295916691) (lf 8412679177889687191624) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 8781415865796572561416) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980775231620) (lf 918844284206678088) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1396180759362289686) (lf 123158187737128) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123709622493385) (lf 1117021365481701482) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 909804095509102604) (lf 3162383) (lf 3162383))) (node (node (lf 10537312389) (lf 475176) (lf 10537312389) (lf 10537312389)) (node (lf 13624713411) (lf 8633995055385167888428) (lf 13624713411) (lf 13624713411)) (node (lf 8634112179769926238370) (lf 137999044624410) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 972858889278717972) (lf 3195205) (lf 3195205))) (node (node (lf 1297071879269629968) (lf 117661435084876) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 99740291179273090748661770) (lf 123158993141818) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941739) (lf 138003608223814) (lf 1941739) (lf 1941739)) (node (lf 3506547) (lf 91264834125856) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000375941) (lf 123155771523083) (lf 972885284000301124) (lf 10000375941)) (node (lf 7449468971) (lf 1008916278163341340) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 963882476483821644) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 104462732099592) (lf 2056427) (lf 2056427))) (node (node (lf 1302663) (lf 1026932874555457612) (lf 1302663) (lf 1302663)) (node (lf 9076653868811560468630) (lf 1117009263874179112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 138001461084168) (lf 1810525) (lf 1810525)) (node (lf 3162395) (lf 999900281742016524) (lf 3162395) (lf 3162395))) (node (node (lf 963870386419851398) (lf 112161729380396) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125907840311491) (lf 1117015864433901612) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 1130500274633703462) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 792716003158392854) (lf 3211601) (lf 3211601))) (node (node (lf 1876131) (lf 128657222615126) (lf 1876131) (lf 1876131)) (node (lf 59928551710789) (lf 128649974726714) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 630578719320277000) (lf 7449927727) (lf 7449927727)) (node (lf 3506557) (lf 130849266253856) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 900814488306286603) (lf 1071964476205285444) (lf 9740205138888510980100)) (node (lf 91880723694654925561987088) (lf 8486457122796149047324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470535) (lf 8412679184486756958292) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636487262) (lf 1071931485487497224) (lf 25636487262) (lf 25636487262))) (node (node (lf 5436088337) (lf 15033524314) (lf 5436088337) (lf 5436088337)) (node (lf 4362575917) (lf 8633895976193365557292) (lf 4362575917) (lf 4362575917)) (node (lf 52232909938767) (lf 138001461116940) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 7453178241490100633620) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 125356540198966) (lf 18143888236557) (lf 18143888236557)) (node (lf 43435608825923) (lf 1008916279908171830) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040037) (lf 1130514568553513002) (lf 2040037) (lf 2040037)) (node (lf 3391835) (lf 765696601867157530) (lf 3391835) (lf 3391835))) (node (node (lf 1035923583015338118) (lf 774704900767809564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 7896125303430559924288) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958515) (lf 5682272789415183171592) (lf 958515) (lf 958515)) (node (lf 1105960) (lf 909831589474156582) (lf 1105960) (lf 1105960))))) (node (node (node (node (lf 548899) (lf 1835019) (lf 7453367404769078444074) (lf 548899)) (node (lf 1053937981860438154) (lf 8633850931400998748188) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12396576851988690042896) (lf 7822338331533634011208) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958549) (lf 909801896485847048) (lf 958549) (lf 958549))) (node (node (lf 81000834017446539126980612) (lf 9328869434) (lf 999910174259544138) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 900814488306286632) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 9150639020528540401750) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 675616915288408076) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231119024) (lf 900814489514475564) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 101165002522644) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 128655746220096) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852041) (lf 105559156588602) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224444023324234498250) (lf 138002266832970) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3391851) (lf 882790194058133530) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 7969903263730184568880) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 7379562406379015110684) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 1026943873765376072) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 792708306576998408) (lf 16577650871) (lf 16577650871))) (node (node (lf 385055) (lf 123158725222472) (lf 385055) (lf 385055)) (node (lf 105015777091735) (lf 123158724673576) (lf 105015777091735) (lf 105015777091735)) (node (lf 9150593986187843240136) (lf 16845881461) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 954848892909928580) (lf 14227767336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 8412670155297269645356) (lf 15235375299) (lf 15235375299)) (node (lf 1603345246266892386) (lf 1130534358689366042) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3211591) (lf 7453178242589612261398) (lf 3211591) (lf 3211591))) (node (node (lf 6644097059) (lf 126457528238156) (lf 6644097059) (lf 6644097059)) (node (lf 129206509478091) (lf 116554273030202) (lf 129206509478091) (lf 129206509478091)) (node (lf 1941733) (lf 1130534361910591562) (lf 1941733) (lf 1941733)) (node (lf 3424633) (lf 96762392346656) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221666949) (lf 1053928084040663068) (lf 118759604551750) (lf 13221666949)) (node (lf 12819243183) (lf 9150485866255372320796) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 1026932871938129996) (lf 121510599237781) (lf 121510599237781)) (node (lf 1711431637323710524) (lf 882780299124572168) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1695903) (lf 116554273030155) (lf 1695903) (lf 1695903)) (node (lf 16711688377) (lf 128649974726696) (lf 16711688377) (lf 16711688377)) (node (lf 6241820749) (lf 137997836746760) (lf 6241820749) (lf 6241820749)) (node (lf 3293467) (lf 909804095509413900) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 125355869110316) (lf 50029725442067) (lf 50029725442067)) (node (lf 112713432342661) (lf 9150638997438796218412) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911075) (lf 1130511269750145062) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 972878684648833046) (lf 3342673) (lf 3342673))) (node (node (lf 125355869618308) (lf 15435874394) (lf 125355869618308) (lf 125355869618308)) (node (lf 51132458639373) (lf 1035953265466703930) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 5682263782215928414216) (lf 16040943791) (lf 16040943791)) (node (lf 3408255) (lf 7453250308979743342630) (lf 3408255) (lf 3408255)))) (node (node (node (lf 900799099506311300) (lf 123156845395975) (lf 111063425744970) (lf 900799099506311300)) (node (lf 106114751783085) (lf 1008923974744850460) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 1026937269984641108) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105569) (lf 5682263784414951669772) (lf 2105569) (lf 2105569))) (node (node (lf 11879456905) (lf 128652189450330) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 94564040261676) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913148743045081579550) (lf 1130534357749841932) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 882786895388737556) (lf 3309867) (lf 3309867))) (node (node (lf 51129505521677) (lf 13422362682) (lf 51129505521677) (lf 51129505521677)) (node (lf 56630151012419) (lf 1008922876978036790) (lf 56630151012419) (lf 56630151012419)) (node (lf 136354878750920) (lf 138001461411888) (lf 136354878750920) (lf 136354878750920)) (node (lf 3539291) (lf 84667093221402) (lf 3539291) (lf 3539291))) (node (node (lf 26940786663433) (lf 918820090991149084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8486421113790339317824) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 828744803935240200) (lf 811059) (lf 811059)) (node (lf 11543863340) (lf 882796791798988838) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 909828291610361904) (lf 1204357)) (node (lf 33538393350187) (lf 819740900128636956) (lf 33538393350187) (lf 33538393350187)) (node (lf 1728595) (lf 8412634141893413404744) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 828753600028393480) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293049477) (lf 125351036928011) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466517) (lf 1053936877918584872) (lf 1466517) (lf 1466517)) (node (lf 66526426865737) (lf 136354475212890) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 7231817308207136849932) (lf 3293449) (lf 3293449))) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (node (lf 1597507) (lf 8633977040986658373676) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 137999044313114) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 7969876226739257507860) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 117661166649416) (lf 14966579351) (lf 14966579351)) (node (lf 13490495625) (lf 918844280247222330) (lf 13490495625) (lf 13490495625)) (node (lf 9224444022773874507946) (lf 138001863196740) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539307) (lf 1071941381092065306) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630585349) (lf 918820095219302428) (lf 12752191558) (lf 4630585349)) (node (lf 130304007577741) (lf 1008911880116764700) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 9150620998433449492552) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 101164197134344) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187979) (lf 954875280517398604) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 112156226453544) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570696) (lf 1130484879457419272) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227925) (lf 792710504929165324) (lf 3227925) (lf 3227925))) (node (node (lf 10256777044239291965446) (lf 15301640232) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55530505183301) (lf 8634040091381441675308) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 16845832224) (lf 15369789637) (lf 15369789637)) (node (lf 3342663) (lf 999881586956828694) (lf 3342663) (lf 3342663))) (node (node (lf 1466531) (lf 14227816532) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 1053958868151468090) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676909) (lf 1130534362850115672) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 118759604551712) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 94560953106443) (lf 999910180299456586) (lf 188423)) (node (lf 16040452267) (lf 1008918477186629660) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217428) (lf 1026943874033811532) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2105581) (lf 74772159971336) (lf 2105581) (lf 2105581))) (node (node (lf 1140957193) (lf 1053958868151468043) (lf 1140957193) (lf 1140957193)) (node (lf 1414163272303001642) (lf 1117018059967332392) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 1071933684510752780) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 12214288438) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 1026920777309962294) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526567) (lf 1130525563401519142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473749) (lf 882787995034877974) (lf 3473749) (lf 3473749))) (node (node (lf 56628540153895) (lf 15436873830) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871749) (lf 1117021358502264890) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105583) (lf 828743704423596040) (lf 2105583) (lf 2105583)) (node (lf 1105931) (lf 882806693175001126) (lf 1105931) (lf 1105931)))) (node (node (node (lf 106507) (lf 100064886734902) (lf 972885277557702724) (lf 106507)) (node (lf 12953460909) (lf 1035913683048022044) (lf 12953460909) (lf 12953460909)) (node (lf 119311441748119) (lf 1035951073825439828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 126458870415367) (lf 1812111379) (lf 1812111379)) (node (lf 105565935485086) (lf 1053936877918699564) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926440472734) (lf 1130496974890811412) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 828753600833699860) (lf 3457325) (lf 3457325))) (node (node (lf 86321998758028) (lf 737338) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848774) (lf 123157516861494) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076604459) (lf 1130525564072607792) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342687) (lf 747682205236772890) (lf 3342687) (lf 3342687))) (node (node (lf 1400875) (lf 1026906483658653724) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1008922877649125440) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 675614716265152520) (lf 2023651) (lf 2023651)) (node (lf 13422878792) (lf 1071947978161831974) (lf 13422878792) (lf 13422878792)))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 828759099868315690) (lf 286725)) (node (lf 58827831861283) (lf 7379472334386467536924) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1053947873035239488) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 7453178234893030866952) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 123157516566539) (lf 111056043720774) (lf 1269899)) (node (lf 3959873587) (lf 1053965468576858140) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 1026938369496268886) (lf 135804653068439) (lf 135804653068439)) (node (lf 3285391) (lf 7453151215494289850380) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 1053967664244621323) (lf 10134659219) (lf 10134659219)) (node (lf 175926223011888) (lf 864785692495446060) (lf 175926223011888) (lf 175926223011888)) (node (lf 141302345490649) (lf 1130494776001740822) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260721) (lf 7453250299084138692628) (lf 3260721) (lf 3260721))) (node (node (lf 1302559) (lf 16643981370) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 8486529194683838267446) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355929156955920744490) (lf 138002266783818) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457381) (lf 7453277323980437848090) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597575) (lf 15704612970) (lf 972881984928546864) (lf 1597575)) (node (lf 11068316686594672508940) (lf 954848888547131420) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5839151123) (lf 1008922878185996360) (lf 5839151123) (lf 5839151123)) (node (lf 7986798679) (lf 7969741112153366380552) (lf 7986798679) (lf 7986798679))) (node (node (lf 7526974222789667537028) (lf 105559156588555) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633159703) (lf 128649974464552) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509769) (lf 1035953273654001764) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260685) (lf 104463000141836) (lf 3260685) (lf 3260685))) (node (node (lf 10537312403) (lf 136349911810076) (lf 10537312403) (lf 10537312403)) (node (lf 6644359235) (lf 1008918478260371500) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 138001058578458) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 909808493958610964) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808796176) (lf 128656283091016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979623499) (lf 1053952271081603130) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693645) (lf 138002265882694) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 101166210138144) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 85767946993675) (lf 107764488126532) (lf 10000343173)) (node (lf 3288719399) (lf 7527172387765978988572) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 8486457149184428113996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 141303956054201) (lf 882809989696618504) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302667) (lf 123158993657932) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925142) (lf 116554273030184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 1130496974085505032) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277079) (lf 909828289194442764) (lf 3277079) (lf 3277079))) (node (node (lf 819742003734659206) (lf 11543199788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 112713432342723) (lf 1026943871886327852) (lf 112713432342723) (lf 112713432342723)) (node (lf 1876165) (lf 138003608223776) (lf 1876165) (lf 1876165)) (node (lf 3293515) (lf 7453250300183650320406) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 14362034262) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 15033122874) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960527) (lf 630578716770140168) (lf 7449960527) (lf 7449960527)) (node (lf 3416479) (lf 107757508788256) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 94561892663303) (lf 107764890779716) (lf 1368199)) (node (lf 35737416622121) (lf 7896161312436369653788) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 9150639015030982262860) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014640652382) (lf 7969903241739952013320) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3288473609) (lf 1053959967663112203) (lf 3288473609) (lf 3288473609)) (node (lf 4362575931) (lf 7527091331768779194412) (lf 4362575931) (lf 4362575931)) (node (lf 14832738461) (lf 1130496974353940492) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 855768601528057876) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 117659958689846) (lf 86871821664394) (lf 86871821664394)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040039) (lf 1130511270018580522) (lf 2040039) (lf 2040039)) (node (lf 3227993) (lf 909809593470238742) (lf 3227993) (lf 3227993))) (node (node (lf 88859811120685952352403462) (lf 136354743648356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 8633977051981774651456) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 7969660047360073564168) (lf 974965) (lf 974965)) (node (lf 10470088732) (lf 999900283486847014) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 548875) (lf 1106010) (lf 972878685991010346) (lf 548875)) (node (lf 129204227498147) (lf 1008900885000323100) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 1117015865776078912) (lf 16040845519) (lf 16040845519)) (node (lf 1126035161941164210) (lf 101164196823048) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 42334217805837) (lf 1053942377691824182) (lf 122052099571782) (lf 42334217805837)) (node (lf 1499315) (lf 8634112140179386712092) (lf 1499315) (lf 1499315)) (node (lf 1108004270019068054) (lf 1035951073959657558) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 141300197744817) (lf 8633941012189639344172) (lf 141300197744817) (lf 141300197744817)) (node (lf 140752589668572) (lf 138001461198870) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 104465953882132) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 12885639232) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 900825483422728250) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962027) (lf 138004682702958) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424615) (lf 999900282681540634) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1335443) (lf 16644137080) (lf 909823886718713904) (lf 1335443)) (node (lf 11068532865974057410572) (lf 1035913683047759900) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14430134467) (lf 123158724821064) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 7231916385199915925512) (lf 16712130743) (lf 16712130743))) (node (node (lf 253969) (lf 918844280247222283) (lf 253969) (lf 253969)) (node (lf 1396180759362191382) (lf 1026926274868150312) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 136904298930389) (lf 9150639028225121796196) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 76971182915596) (lf 3211535) (lf 3211535))) (node (node (lf 117108525670533) (lf 12885426216) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130514567479771162) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 999880487445594132) (lf 3227973) (lf 3227973))) (node (node (lf 1335331) (lf 13690945612) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 1026932871938015290) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726117) (lf 138004682096710) (lf 15906726117) (lf 15906726117)) (node (lf 3252619) (lf 909820588183601184) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 123155772432412) (lf 999906881764573252) (lf 1155205)) (node (lf 7449468967) (lf 8412616103305648078876) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785989) (lf 1008923977966075980) (lf 121510330785989) (lf 121510330785989)) (node (lf 893021) (lf 972881982244192264) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 1053954470104891403) (lf 1433735) (lf 1433735)) (node (lf 12953526455) (lf 1117010363385823272) (lf 12953526455) (lf 12953526455)) (node (lf 6241869909) (lf 1130511267736879112) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 909831587729326092) (lf 3195163) (lf 3195163))) (node (node (lf 7896026205551422750854) (lf 116559775957036) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125908377182403) (lf 8486529189186280128556) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219142) (lf 101166210785318) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244369) (lf 101165136658454) (lf 3244369) (lf 3244369))) (node (node (lf 1417349) (lf 136353804124246) (lf 1417349) (lf 1417349)) (node (lf 42336231399437) (lf 136347495645242) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 7453115184498247565320) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539325) (lf 111056043720736) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605864921497911300) (lf 918828891312324652) (lf 111063425695814) (lf 79791760605864921497911300)) (node (lf 11215841098488869093392) (lf 8634031075386093895708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 8634040113371674230868) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105593) (lf 8191327221019652587528) (lf 2105593) (lf 2105593))) (node (node (lf 5436219409) (lf 125351037190155) (lf 5436219409) (lf 5436219409)) (node (lf 4362575901) (lf 864785690750566444) (lf 4362575901) (lf 4362575901)) (node (lf 6376087639) (lf 1130514566540247052) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 7969687075554907602964) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521691) (lf 128655075131446) (lf 51129505521691) (lf 51129505521691)) (node (lf 56629748359235) (lf 8412616117599299239990) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876169) (lf 138000118448170) (lf 1876169) (lf 1876169)) (node (lf 3440987) (lf 101165404782618) (lf 3440987) (lf 3440987))) (node (node (lf 1035927981061849222) (lf 85765799608348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 918839883140268096) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974947) (lf 675614713043927048) (lf 974947) (lf 974947)) (node (lf 327691) (lf 104464745365542) (lf 327691) (lf 327691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1835147) (lf 909820588183830570) (lf 77978150488493595035746308)) (node (lf 1053936882281627786) (lf 9150359765465805717532) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1513254010252525584) (lf 7896125307828606435400) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2023543) (lf 74772159660040) (lf 2023543) (lf 2023543))) (node (node (lf 95118293082253) (lf 15032860679) (lf 8781623067663315697738) (lf 95118293082253)) (node (lf 12282388627) (lf 918828887084204072) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 125359358771290) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 109961632350236) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922744) (lf 1008916279237083180) (lf 140750441922744) (lf 140750441922744)) (node (lf 6913040483) (lf 137998776270870) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 909831588266197012) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 12101460473106039078920) (lf 123158187737146) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9224444023324234498218) (lf 16845881424) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3441003) (lf 7969876230037792391194) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1089541) (lf 85765799510027) (lf 8191264192615101841456) (lf 1089541)) (node (lf 130303739125901) (lf 7527136358968959959068) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972369477) (lf 1117015866312949832) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 7969786148149640167432) (lf 2039929) (lf 2039929))) (node (node (lf 647199) (lf 1026930675263766600) (lf 647199) (lf 647199)) (node (lf 135802505339063) (lf 1026930672914726952) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905638600) (lf 138004682154094) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 14362001448) (lf 1237015) (lf 1237015)) (node (lf 1017928978064244931) (lf 8634031084182186917932) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1603345245797105732) (lf 137999849668640) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3227975) (lf 82468069965846) (lf 3227975) (lf 3227975))) (node (node (lf 3422904355) (lf 128656551526476) (lf 3422904355) (lf 3422904355)) (node (lf 129206375243971) (lf 123159530078266) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941709) (lf 138003205521488) (lf 1941709) (lf 1941709)) (node (lf 3449251) (lf 12348604448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1613957) (lf 1116978478823964700) (lf 122058139484230) (lf 1613957)) (node (lf 16040468655) (lf 7822338307344378200092) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 1035940071327088716) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105595) (lf 7969876220142187741192) (lf 2105595) (lf 2105595))) (node (node (lf 1695919) (lf 116557561413716) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 136347495645224) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241820701) (lf 1130522262853320712) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 909804095912099852) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 126455380754476) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377215173) (lf 900819985864540214) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 137999849930790) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 909831588400414742) (lf 3375445) (lf 3375445))) (node (node (lf 30239321546787) (lf 15704342618) (lf 30239321546787) (lf 30239321546787)) (node (lf 59928551661581) (lf 1053967664244621370) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 666607513789169672) (lf 16040911055) (lf 16040911055)) (node (lf 3441023) (lf 828759099599880230) (lf 3441023) (lf 3441023)))) (node (node (node (lf 109960357789828) (lf 1026915282369413164) (lf 1071967774740168778) (lf 109960357789828)) (node (lf 11879702701) (lf 8412679153700431380508) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151174) (lf 1053958868151517268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105537) (lf 666609712812425228) (lf 2105537) (lf 2105537))) (node (node (lf 96766755176584) (lf 136348770959450) (lf 96766755176584) (lf 96766755176584)) (node (lf 864796144030826654) (lf 123156845510700) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 1130488178797658132) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326251) (lf 81368558338068) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280076) (lf 13690830906) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 8486457137089800208438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 138000521019440) (lf 1925227) (lf 1925227)) (node (lf 3178845) (lf 909811792090497050) (lf 3178845) (lf 3178845))) (node (node (lf 162730942472230) (lf 954848888546983964) (lf 162730942472230) (lf 162730942472230)) (node (lf 5436465227) (lf 8633995066380284166208) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7231799291609604079624) (lf 679987) (lf 679987)) (node (lf 1138746) (lf 7969876236634862157862) (lf 1138746) (lf 1138746))))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 101166881570864) (lf 1335429)) (node (lf 26941055131661) (lf 1008906382558543900) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8486421118188385828936) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093893) (lf 126453166161978) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515669) (lf 1116987273641295912) (lf 1515669) (lf 1515669)) (node (lf 1549287205854937160) (lf 1035953265466703962) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3326217) (lf 693631313126834188) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509573) (lf 10469720092) (lf 46731190509573) (lf 46731190509573)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1130494776270176282) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 909808493555925012) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 13422510152) (lf 14966841503) (lf 14966841503)) (node (lf 14564270217) (lf 954873077803057210) (lf 14564270217) (lf 14564270217)) (node (lf 1941613) (lf 107759991914564) (lf 1941613) (lf 1941613)) (node (lf 3285391) (lf 909811792493494298) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 111063426596938) (lf 1409392645)) (node (lf 15906218125) (lf 8412580074508629049372) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400632900) (lf 9150639012831959007304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206716307144792) (lf 909828288926007304) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187975) (lf 112156226453515) (lf 1187975) (lf 1187975)) (node (lf 135802505322663) (lf 123158993141800) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554312) (lf 1130485978969063432) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277077) (lf 7453277316283856453644) (lf 3277077) (lf 3277077))) (node (node (lf 84023517546408279781031942) (lf 15435874344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042054213) (lf 123156845772844) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 16845881376) (lf 1876195) (lf 1876195)) (node (lf 3457353) (lf 828753600967917590) (lf 3457353) (lf 3457353))) (node (node (lf 1859747) (lf 15034122324) (lf 1859747) (lf 1859747)) (node (lf 1053955576194228362) (lf 1117009263874179130) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 15906480301) (lf 1130534363252768862) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 12751257632) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 94567328481320) (lf 118759604551760) (lf 319495)) (node (lf 12819226791) (lf 8412634117704157593628) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 1035951073288568908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2105565) (lf 972852292208869384) (lf 2105565) (lf 2105565))) (node (node (lf 2214731789) (lf 1053958870366240852) (lf 2214731789) (lf 2214731789)) (node (lf 1414163272303001626) (lf 1117019159478976552) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 675621312663830548) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 105565330604086) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182341) (lf 7527136373262611120182) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941351) (lf 1130534359494672422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 882787995705966614) (lf 3490133) (lf 3490133))) (node (node (lf 88858040197222780681601030) (lf 15705309290) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 7527172407557188288576) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958065) (lf 7231790284410349322248) (lf 1958065) (lf 1958065)) (node (lf 9060024331) (lf 101166210400294) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 221195) (lf 918834388870463542) (lf 999906875724578884) (lf 221195)) (node (lf 11879686289) (lf 1053928081825939484) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 1053965472334954580) (lf 135804653084887) (lf 135804653084887)) (node (lf 3195139) (lf 828743704692031500) (lf 3195139) (lf 3195139))) (node (node (lf 3422724115) (lf 126458870685798) (lf 3422724115) (lf 3422724115)) (node (lf 864796144030826654) (lf 1116987273641410604) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269340830) (lf 138001461182484) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522861) (lf 747678906701889556) (lf 3522861) (lf 3522861))) (node (node (lf 120956816408724) (lf 1835066) (lf 120956816408724) (lf 120956816408724)) (node (lf 98531217821735768159698950) (lf 1026920777310224438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 58830516477995) (lf 1130534360165761072) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 7453232287984164061210) (lf 3514795) (lf 3514795))) (node (node (lf 58827026571307) (lf 1053928081825529884) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 1008923977160769600) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7969669054559328321544) (lf 2023635) (lf 2023635)) (node (lf 13422362635) (lf 909818389563260966) (lf 13422362635) (lf 13422362635)))))))
set_option maxRecDepth 524288 in
private def p34422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x216417e518399ea3524017914d1a6a05b48c98d730372357c125805f0066037c8ae807d0c9a03540cf819b078636fc68d8db52286040c2609182a32b1f043675193840e08c48c8c6590c9a09048c7c08904b646328a7c2070cb2193405e80c101860bf413d914f048246360dd8218a29f081c06080c305fa09ec6bf83032296031405e821b0cae193404d80f1077e36ec6a4831b19b636d48ae82b300b6020c6af824703ea453a8c5c7bf0e6546261fc80610322461e05d86ad0cfa46163a58412a307057c05d86cf1b1f1f043574207840e363a3c7c6570f1d460617e80d906060fd48bfc1a7017645f68a886d8a2f7021c0b151798cae0be41808255063545de30385fb00ca019c1648cb6a2eb0304141516380b603ac8ae82450102458c0cf8dbf228645be05d91678d5a459633e86d90351458e122830105fa0acc18186871abd45360cb913e8d0f07d4075915d034e1b7c343870704e543ae02f81df0dc619f434a80e722ba3404002806a9a03017c0fa813903be2cee3638b398f3e1b9a54ec13900d61b043df8694840f081c0678b38840f2a7416782070cda35cc32d82fd0182031c0cb82831afe087c67a829f009e05fc0524b39953a0acc6af82070cda35cc32680c304aa35fc10f8cf5009e01cc66d81f5125a080c4a04a9d840e19b46b9865b05f2452c65b8303061a35246bf915d01d6087c67a829f010a013c0528d0100e605a40bf8cdb032e44fc01d80f910bf069c42ec12110b71b6c17dc7c10d75081e17d885b1b1e0b3c65b8301040e030c42e485b85f6217c17e42fb85f6216a42fc2070186033c42ec25f04aa357c8a68d7e90b718142fd819f033636fc68d8daf092611cc59c4859861a363a336c64d011245922a7c08b21d50ea634486e885f7196c32b86050bf6067c0cd8dbf09de124c2878b3a840f18142fd8a9b05f6081c0cf8dbf09de124c54c42078c9a2a74549885f22ce35cc10282070a9e25542d0851910b2216c42e8a9b22c645bc17c82fd0546030c12f82551abe35fc0ef86e50d061ac41d480bb01c2039c67a8cdb008a01ca1d4d143075219b42c091738faa45c63e38794a2df363c181864d153a2a4c42f91671ae6081442c885d22c60c346bf916ba29e36ea17dc64d153a2a4c42f91671ae60814103885910b6217454d91630cb6195c0cd91571a6a055c4f68d49030205fc08382fb22d60c6c8b6c2b5028d45ae0cd825501e60c0406c82a3057a0fd46af8dbb03be03b48b4c6e901761a2435a42fb85f60be28b3c64d22cb096c10a5163a2ba35228b0c6a50d061af4090515f873636f28aec1870312062c69a8d1b22b7021c8ab51598362077a54fc2fb1a35153e2a78cb7153d455e0878166a2ab09b48a9c0bb0e0245463df86aca29f03bc13687010cfa1ab405d83f91b5d450e2028dae996f03340678300953f450c2a7914b196e453c12f82551abe35fc8a690ad153d45360fa914d19b5453e2a7914b05f2453466d89291b1e0c346bf81f5228a357a8a6c04900e5452e060914981860c028a3c06704be45160dc81eaa287153c17c82d51b1d36f603180768a9f36f42a786491b1d449e033825f037207b26dec95b0a9e1254346478f818603d4349c31b05f91a3630c8669215218e22a7c6930c9a1a342a78b548d1b195c2fd91268a9f1a4c2b78dbd163e158c5a986210a3619a43eb868d0f1e153c1c48dbaa283196c302835708b544fe0438166a15b186485646938c321a4a89ec2b31b1d0bee15a8d8e85f30bec06982f88d2719a43e886930f6232dc31d513b8c9a098c2ec913981aa0bf289bc3510e23138c22d46918d221c4289ac4a50c95070e0e181c50c1d442627391088d1f1a3c3dd51338f621a4c3e891318c3219aa889d1130e2544be3da868d0e4a0c1a896c5e504ca0c1a895c28f054144a6317912785a2192a892c1bd0069448e3498720a24310a4252911aa23f1894335511d8852139488dc13108b9446618482ad0e421c363e9870ca22f139c88ac5b70cc51eae3d585f88eb71edc3ad471b8ee61dfc38d476b8fa61daa889c7d30f61444626285f90ede1edc3d5510f88ee1d5c3b0c7d30ec14436140827901b1442e2ed8662a21302640c0510784b60842882c6250555440e00e803106c5440603180f500e543fe031839f00ed43f613790fb8dc61efc38050f98182031428040018012001400083f9071211ac1bb813b21ef1ce487ac79f0d8d43ce06580d1006943c6309853921df19543c287b70f9106f60de81bf0c1d43b6045864d19b243ae20583c2a1d318b427d50e78c9212fa872c40f01b1438e26f83eea1c30fdc20b50df80c601ca86ec1070269436e26f83f2a1b316fc33150d780c603d403a50d580c60e7403a50d38e6612463df874a891712442ff848aa1a3195c32d851289ff334c2608cd889f713fc06a84faa19f10bc21890caa19b195418387c50f8e1c8a865c1d3039a00d2864c605218f139c33150c58fa61f0a861c1c1042116162d183a70b094306308863b0a6a42fe3d987838f8e1e0a85ec2292177195437e87a50f9542e630290b78b7e42d626f8662a16713441d384c8a163043408b817ea15f184430c85610b8242b631d90ab8cd242a63d890a78fa61f42852c6110c3e18f2851c42b085a00d2850c287213f0b9c16e509d838209640f9509b83ba07da31cc6110c71) (ReplayFast.packedGroup 6 0xa7c16a882313d60c6491d8137050e196c2fd86570c9a181441282df0e261c743e987290f621f6c8529131092a11a4275848d0a1a3242412c65b0c9a0ba41758959124a08e40c248238c4a490c326914b196e0c349238087032e45340b18301003a208c41281690486098c0398207241e34ec8ab8cc9237a03948bf5247853e0a1c918865b0c9a05fc692892505d6338416f804f24021c5c66087b703ea1c3c15552458faa1db63e3876ca46b181c91a8d82a4870b9c921828705be1c7439487db06060be46c1923b026e0b5c88f924189d617ec326860513ae13bc4ef92411399490e326896ea48312a4246523f8f6e1ed291ec6b5017548ee6949239a2b6343a91bd15b1a4d1d663e38758a46b0a8490b8d26a46703d48d852318c9a2502917c3c31b2948b610c8d64a4570c346935123a2461c4a913c0870c9a489a914c1970601489e10b8215005e034c89f515b832a456a911c087244548960438039007633b467f9223821205ec0b25221850e0b7a67dc02f003a075235dc6bb0f821a5a582d21705412a66691857d1a5d1a4e349920e8f1f03043c744ff89fe3302349ca9904c633ec32b82650d252a6667d866d04ca17ec32b8605030e065c0cd819f233a0c6c17c849305462c146c28d8d24422a6c2778a98a4431014133826b1a1a349c2399219820647ea582cb07160a13bc6c651b9848a091c6a5514f881e140287ec05d1ae235a48dc8193229d33ee13290fd2366486414f8cfaa43f10146ab4cfb84c6196c0bf8cfb00ce0acc8a5830103d6031c00f80a519c2243a67dc65b02fe34dc68f8cfb02d6243a90ec19b056a0c0290cc2652366098c0cb91fea42f04248a64ce1a42e486466e816b19c148660b9816d19ed485e67c8d1d02e2338a87ed0fd241e098c02480630c9a01cc03b80c50ad217628b6c065033645b287ec66d243245348ce920f2336485c87e868703ea330432d8951128e055c487921b853e05fa87eccc703ea24a2343c263048e017c32681b10d0e0fd42ec854921fa472290cc6070c0a48640cd8197053e046290cd20f04c647fa90bd20f04c6061c8ff52159a86062c68a51ffa3fe0c028f9d1f31a0606246825213830e34e40c4818b1a46456c684521180be1acc37380bb0b96079a907c2652365483610480bb1b1e1bba376c7bf0dd947fe16782fca1ff012487f468386060be233ec05f049202ec35886830dca1ab433e870123fd482e044825b0c9a085410c821b035e1a1a8ffd1ff22b148260d8854d03cd469e8d39158a40f1ebc37252058dba480e3d78698a3e3017c0fa91f0a40303c403951ff85460be48fec30304e547ee02e80bb235204fa8fcc7d30e2547de19683f2a3eb035418051f38316063c68e47038dde1c0c13751f1807601aa8f7cd590a9a369a8f6c7c10d45454e8a9826ea3d70a8c8ac51e99a3e153469650c58bf2195486287a6a3cf1ab437680bb02b208328f2d1e10cd5478e308913123c3195486287d0a3bf013c05251dd8f821bba8d3d1a70dc9476e02f91c8a3b306240b680bb0126475e35687bf0d41467e02880a88e77196c022804703051a2e39e80bb0d161ada344c6e30dd219f434486950e76467a8eac68323a71ac405d51d181761ab4358867d0d061a5439b919fa33e01ba8e7c7af0e6d473602f80611aad472e0d78218a39306c40f051c78cae181c2fd82c906360be28e2c32308e60dfa8e1c02f0431470612d8218a37f021469d91578312062c69291571a1546f62038d76a37715f419184c1076146e607c8103229a348a8dbc103234946d60358005027146ce32c86570bc91c0e3e08702a363011c03951afa35202ea8d2d1a5017546b63d786c4a35711cc68651a98d8a469e3d786b0a34b1acc87a813884e302ec35a82710e131a2438451a3a34234cc0c98d02a343063c0c88d18a33f00241bc519d80fe0204691519b81de039c66a51998f7e1b028cbc05d22dd45ae035915d817645468a88694a29f11cc09f513d84be019c15981ea8da71e7c36950eb8cae03043494d5f861a2a7e15982f890b30a8c181826c8d0f091c02f80bb22aa1ac4181868305f21b9415181de840f21648a78207043608d411c804f1ae635fc04082450d0e03340c3819f033636fc68d8d492286017407580bb0d621a0c372913d1abe2a7c8aa915919eb0c0c15182f8953f07d40398cda8d0f216410382391afe08d46b982450102086c343816922f634d467a8a9f04be0c0417e82bd0606346c02e818f22d52a7e6a48859040e08e46bf90eb19b608d46b98d5f00be33d412280810436457454f82f9060645aa67ac859040e08e46bf804f229e44f46af81f519e944f6033825f037244f40f55193831e04e28b1c25f05911a1e3438d48a1d72164027806323251a1e8b180cf0d0e465c66d468790b2081c11a8d7322c6097c6af82391afe091454f82f906061a1a54fc859040e08e46bf81f5046a35cc0d88245054643ac54f519790b2013c8c9d14f00e509b613690fb03bd460e3df86e2a2c7216410382391afe08d46b9804f229e195c17e831b22c633d686f8cda90b333d4063885899eb33d410391911a92037c12a807d232635cc8c18859019a067c0cd81971b7e346c69a816d020601748a1915d22ce02ec1258d5f03d60a8c09c9165a2ca1b0242cc2072322095442c5183840e464412a918310b3)) (q (ReplayFast.packedGroup 6 0x23960c380d501a6193493881b1049602ec0f391bd0a9217646bf46d1860601a432d818111ca367403f865b00d2060402d81871b3a494436087bf0d2a1b1c3cf86e703c607d436287af0da2040c0b48cf902be13048a18d7d033e35d28a1c0d32461078e072818701aa034c02d864d153a01ac123824b049e001c93881e324c215242ec8d729b3b0394034818701a6367454e8247049634949308d229b3b01a406981f51b3933e60b480e5030e33e46aac79f0dbe06a267cc0e5026e1a6c6aa8cf89b3b48c46924d558dce1acc32d8069030203940c380d501a6031c02d864d007a35541df83df014636746d0821507f2359c12580ba9aab001c069914303ea35528a1c0e5030e0354069805b0c9a2a740f1824f0a9236542ec820699f3196c034818102fe016c03581f519f135569188d7899f3034c918829f238e35d2472c65b00d206040b480e5030e0354063805b0c9a347c03f810324a21b0436287bf0f5e1a54368815f11ca35641df83df1aae356c6aa838b007a01b2472c4c1016735740cf8d5280d3065c0598d53247206648ad925b24f2058c8a1806882c7196c2fd86570c0a02046b484730926143c4724069a4b6065c6b28197244a49e49179239032e061c06a80d3019a031c02d864d00d20594017803101f20f0c09c86c70f3e1ce40f68d950a9247146c9406980d2058c8be819702c64a640b4818700b602ec3568cf90f7e49ec36c821f035234ea94cc2451ae9058e0b49279247205442f68199032e456c0c3805b0cb617ec32b860502c64a1c67c80bb040a143c2498d93252f11cc5e14cf9a45e48e40c3805b0d5a1ac43df87af0db21b1409c80fb0352338c9118cf882c705a40cb865b0cae02340c2927b0436058c94ac29f062d49ee06e9279245e48e40cb818700b6024435287af0d8a49ec09e52798332065c6cc522fa45e066415180b31aba496c6b881510bda035406980cd018e19340f58033251e0f0c6df857d1b6548be05981971aa648bc8a1c409251e450a917d25b2472065c91787370e721ebc3cf86b10d8e359493c824d251e366a917d2950546065c06a80d3019a031c32681eb006648ba94ad25b054648e40a885ed01a6033402d92950afa07c42a491c51ad14a56151923901a6033402d81f10a9247149478daea5270e1c1bc52918a9207b2947c0d501a61934946c55b0bb102ce0cb915b0166343a8bec0e5233634ea059d17d032e02cc0fa8d74a397034c063864d22b2077c8dad1cb1a712a7602d91b50ef61ba40ef8011000e2a728dac05b0d3a1b248da528b8812450a8bec1510bda065c942830322f94a2692b8d38a50f03940748d44a4fb177c6a4517da2fa05442f68199032e061c06a80d3018e016c69f80e524ae3594914879f0d8e1b7c09c81a701f249f28bec1510bda06640cb818700b648e40598d3f1b3207d40ec80e51aea495c6b28081250a0c0c2ef8d9b081202ec8be81aca50b495c6b280d501a6031c32d86590c9a48c42ef8d9b0afa36548fbc3bf23ee0f0a91cc19724714a0e05d86ad0f7e1c04139528184360a0a93fc4051a2502ce0cb80d3018e016c32692251a7e039403586950d2e1efc3e086ad0d821a8c93c80b3048e092c6ba8d65244e498410c821b19da00bc048927d82d2059293cc197033236640c3805b24f233fc07d813b24f711cc6c95279832e34fc07281991b32061c02d922319da01f493bc0bb24eb0fec2028da8a453092c0d880810c9a1acc37380bb03ce15242e285d9228636fa6c7c255245119fe18f83f9002e02ec6c7867ea4e7041c15046f58ef61bd2938c64d1ac249be044918ca4db0ad464852578376495a935c7bf0e961062934c065033a12040a45267878635e2397c7af0e5d4996083916ca4c71c7c39e5261810a19341198214a3af475c05d525f8d5e02ea92ec3fb092302ec20c84910d591aee01d805b01ca05ac03686bb0241496e044863ca4b305a40b68ceba3be33aa92bc64d01122c12902d205034d44f60dc913ca4ab016c06e809100da494e90186a4a4a3040c09c4cb780ce32da927c1972493095417e5241904a07dc37587b8904b18444124163810e196c1298283018203cc0b1913f02120612185c2ed04d20c2a659c2e7060d2c1612882188c7b193492445ed8e2617b4167863c8e2b1f1c38a47b580b603940c581a7027246b436e463d9966456c38986070bf62c1416345ed9966456c38986070bf617b416382c9032e097c17e45ed8e2619344c2899505ce17b4183826505a227ac30890ad0b8246ca2f6c64d130a32cc8ad865b0cae1c8c39287270f8e1edc39487150f6a1f6c16f85ed0be219ac275924113d6277c31e924d892a1432919c063246533de3aa871f0d5532ce6598cf7053e349a923c6f50ef61aa2918c0f304720a0a8efc08501e608e48ef4cb39a4e491c6598cc100c6012403980c301820bf46944cb3a48e32cc38992310c9a0b444c2899513d60b9c69482b31a3e07d41838825249748fc39252478236491c38952498382096410c52478c0e0b3c150524384a607aa91ac63b22ff19543d987c70f891bae3d286eaa2a302ec8a8806ca2af0074022818502c9451606080cd23611a3e347875e996f094c8a24c91861a0be2389c64d130a1934389896e904b186431d4713a4861c4c32689948e271c4c91a48238c0e2c12389c6570c9a) (ReplayFast.packedGroup 6 0x35946ba8215043609ba35ac1e5033601a4694432983ca066c03483291a511716204928700d2061c06a80c700b619342e285ed24ae467454c80bb07861ac48f48d2d063a0cb43d78d2b0e6e4a4a2e2c1e5033634fc2049287030e016c03f80bb06521ab43df86a103ca066c03f80d3018e19346b2821524c2086c2e28cec86534a1c19446658a9a4a4a194c1e50c9a031c06a819b0812061c02d807f01761abc3e086cf0dde1d0c19483bf078a1ab43df874b1b2e364c1d7c38b08250ca603f8409030e193469f8d53237a32d46ca84c10afa2f3410483af07620b6416d86650651079605980c70c9a034c0f2918d1a110cae8b481e083cb02cc6718d1924fe341c0f280691a0601fc0c380d501a6016c326824b0656346c2ec854919620784374877b0d6a33aa658c1f50bbe342a195c0b31a0e092c6718d1924fe07940348d0300fe32c40c3805b0c9a34ec68a84c10afa2f3433282d905b6341407280bb0d5e1f0436786ef0e8608241d783b1065316ac0098329065643140b7815e9a7701a4681807f030e0354063805b0c9a0f0c689831d065a1534688838706f21cdc3d786b119d702ec0728d0499c702cc0cf88e5833a343a382c4071b51079606980c70c9a06bc0d882191a11078e36481e4816702cc0f18d3e8d9343ec13941e381662ce46a388e503c601a468e8ce30d921c14123824b1a7634e413e866c8e0b01a468e807f030e035406980c700b6193469e830d1a76039c6758d490bb2152413987050f5e1b940f091c9236933ae69d8409241619f469c4ce380d2347403f818700b607d469e8d3b2512338c64848e5816601a459c88e51a392ce60cf8d3e91cb01fc18181e30166061c02d8d4711ca07d459c82f91a764a24671c2a3250e092c93e8409236d2ce60c380c101a6016c8de8d750506495c91885df250a086c6b28ced1b36092c06e84092419239606980b31a8e0c0c0f180d5018e196c32c864d0d922394123824b1aea359410c9261006633b41e18d9707de36541e584c1157923968de807f030e0354069805b0c9a365c07483fb01761ac43d786e503c215242ec8d9b0a9a364a373c13108c11b463e387a90bf11b2608181e30166034c02d865b0cb20be415186d11a8613043648247049634ec69c926119c635141f783cb15791b2602d818723961ba43bd86c924a11b460c380d501a6031c32683c31a8200cc2398219027e34e4363824b167245620f1cd37016702cc36881e30dce23941518c911aa1239605986d103c601a468f80e5030e016c92887078d821efc36c81ac8dcf1b440cf80b303c60354069864d236617646ae81370cb617ec32b86050ad2356c2878d57092611cc1c58c2a83c7067c0728069030e0354063805b0c9a078c3738ceb0dba1b7c3d7879f0d021a6436286b30e0e239403581f503b2075c6928d7d00fe040c05d801708020c7493348e581ca061c02d8003000a04ec47281f503b235f405d847307f636a2472c8e51afa11cc6bb48e581ca2392675c0e5030e06b2472c24704e51b9e0f182a3033e32446c680691a4e01fc072818700b6495c92c8d6322ce092c93b41e380d2061c67c86e71a4a349c18681e28dcf061c67c80e500b601fc08192510f6a1b1c0b4816d0f3e078c35986e711ca0c3467546d1816601a40c386d11aa633e46948d7502061ed40b491c782da477c67646d181661b446a9517da4061c128a1c10300fe33940ae46d180d203940c380d300b6196c32b8d2900fe040c368816902fe06048a181a7009a0c6436e86df24c21ebc3cf8d650d321b143598751049604ec05d917d00da0dc46c9517d8182031c01e8d91047202a41e283df1b2e43846ca46d180d234a403f91bd01ca061c06080c700b645f46cb91c7006e00e401e8ced1b22029405391df04360f7c6ba8d9503ea091c1fb91548167039403481870182031c02d830301660a8c17c86d11a5201fc8a1917d237a365c8e38037007200f46768d91014e477c1ef8d751b2a07d412383f723ef457403851c780d234a4081807f01ca0354063805b0c9a01b434a87bf0cf6005c18e83c31b2a0c8c6c951bd81a6031c32681af036248b28a1c2a305f203940c3816903521b743d78699228645f66c9838b1b2d450e32d806903020a8c17c80e500b601c40fa91431ae9339636787c10db606a2368c30301660a8c17c8d5281670c0c0728069030e016c36881e31a3e01fc92886c10d8e1efc3cf86a10d2a1acc05980bb01ca0304063805b22fa01ac01b803919ca477c0528d4d046a46e28bec0691a3e01fc18180e50182034c1338d4d23be0a0c672821b0b8b00e48be40b3a43e02ca0f1c069030e0354063865b0cb219340f18cf90b8a34942f692570bbe34d48fb8a988b8b061c67c80e500b601fc92886c70f3e1acc37385c511c933e607281f5048e2a722e2c05b030e4944363879f0d821efc35081e30b8a33e26cec5490bb133e607280c101a6016c141821b237a367412785df19f146f603f80d3018e19340d780070432339c8bec16d0121367603f81870dce0354069864d03ce15242ec921119f3495c6b945c580b6061c92886c70f3e1bcc37386b300fe039406a80c101a619340d8824b0176079c2a482830bb2086c10492290b8a067c6cd41e381ca061c069805b1b3a01fc92886c10d8e1efc3cf86950d661b9c0f181f52462))) (q (q (ReplayFast.packedGroup 6 0x36d43648d6d049a4a2c0c8807f00b602cc05d86b581ca350a059c15b098236d43648d6d049a0644034805b0d621ebc36286e51b2a0c0417e82a30d6a02cc6ac4d0d9ab235e433ec1f50cf91b1e12d8d948d6b016c8ac81f51b0e0c346bc415b8c9a1ad40ad808b081a0efc1e18dad078a0c741968da5070e36e468883f901d219342ec8549082a434c529415b8d6a344435a8db902b61b246b886c71a0306246a34cf383ea082a363c64d0bb2152435a8db300d2366418086c71b5a23961fb805b06462392529c05b11cb0e2c1bc46c98c9a49ba0adc6b51b72032c0628dad1b3223946b8815b14a64682105c6c922b1056e03482fd07161ad46d980e902b601fc02d820b048a35f4671c30d1b19082e1fb820a8d8f0a8c6d983f701d201fc02d87370e721ebc3cf86b10d8e02ec1258d5d01670af492880b291cb19348c6420b81761ab435787bf0f821d2c3778415078a0e9c1e383cb04163694679889b8436467a35ac6b504c6090c06b80c9098219346c98d951b2e0efc1e286b68dd30e1c67146b580d2196c32c864d11ca176435a808b077e0f0c019802700420cb406c8d0d07e51ad632688e50bb2056c35a84c1032201a432d86571b2a1ba417e80b302062f0c59c850f11352f0e0348301054635e42ad82451ab206c46804b39a21a0c348bb48e582b6130432d85fb0cae18142068da70dd2124c05984730a1e2f0a35ac4c1032201fc034864d0d6a1764472808b077e1b3c1e183c51ade35946b4802705fa443435b8d610ab646e2472c0690c9a36546d88d6d05fa03a41fd80890c7a08546ac827d1af207d490546b58c9a032c206918d1ad9056e0ab815b11ca1ad459c8d1184c6366259ccd1900d2366418082fd05460c0c3da8d468d6b01fc3268b39011610341df83c51a22090c1318d970d6a364a688c6590c9a2ce4045840d077e196c1e1832d07e60084013803300d2176406c8d0d813633d62b181d496731304472815b02ae01a40598d9504c60c0417e82a306061ed46a148e591ca36641318a53a43a3632472c06511ca364c131806905fa487426086e90116103406c828121d5239626088e50c9a1ba4045840d077e0f14529824304c61adc6cb4a538cb2193426086e9011610341df865b07860cb41f983c500ca01a406c85d901e602642b48a531b2e48748754a5382ae0e2c35b820514a51ba66ca82630dd1239603280690cb6196432688e5011610341df86cf078635941968263243a0fcc06c80f321d523966b68d9504b61ba690e8d868d9f0224326825d043200cc20683c28d6f01fc35ac0e907164622034d28700d106866af8d6282ab496c6b141538d6e02ea059cd1909823452034c069033e054c6c9406982aa1ba405980690342357c0a98d8482ab054c0cd8d9282a701a4059925b233a061c02d86b51a82054c69a8d2322ce093405d41538d6a02cc92d864d02a605545e686cf033e35946cd92290afa3652367c1530c9a05545e688e51a821ad403480b324b646740c3805b0342346c10380bb0b861b3c5e591d10ad2040c5d0838b1a2d05560a988e5030e055467a819f1672450c6874cf591ca350435a80690166496c8ce818700b606841038cf5017609346b381031a1133d667a815591ca350435a8155238e067c6b38d0c82a7054c4728d410d6a01a4059925b233a061c02d8d110d9e02ec8dd8d1b8bf6193430284930342472c10346cf91ca1ba403480b324b646740c386af0f821b3c0af81031a36343a688c15311ca350435a80690166496c8ce818700b6056c68880bb1ace46ee0cf8dbb9aca09346cd4d678166496c034818701aa031c02d864d0342081c1268d091ae211cc26091b51ada1b1c1e1879f063a0cb439c8377070e359a688c1870d5a1efc36c8cf503522ce267ac6b10f5e1b1435687bf0db2239437480b300d2061c02d81a11abe34f468881a719ea4942688c8e51a8202cc06a80d3019a031c3268d19098234541e18dbb065a3442472cd410d6a01a4059925b233a061c02d8137033623946b28d9b049a02ec35787c10e8648a48dd8d94a45301a4059925b233a35040c3805b0d6a366c6b2824d0176035406980cd018e193490fc3c31b760cb46c8415382ae054c8e8d1c7033e1ad48e38207033602cc92d85fb0c9a18142498d0d239709346848d7108e617246444d0da38e066c37480b31abe3504034925b233a061c02d80bb0d621ebc3628d0d236a11cc6c651c782d21ba48e38d3ea2cf350435a80b300d2035406980cd018e19348b383c31b760cb469551bd88ae12fa8dac05b027545a600f81eca2cf02cc92d8069153317b454c8d34a1f715f41d84dbb8d621ebc39b831d0066016c1c3929106f1352615181ea9a831ad420383f91b7534ee6af8d8c9a37357c6864ceba4061d3a671c05b23a132c623991fa91cb23946cc47018d5a02ea374d1b30d6b4a3c05941e5a5323592059c1e5033602cc6a94329a33a348c0d8832a81671ad406a80d30c9a0ca42ec854903ca066c67180b3030e016c91d8d3f237a366403f80e524ea0cac0fa86e88d6b0ca40f2819b0d6a091c374c5df1ae91ad60f2819b1aa50ca60f2819b065217166cd824f1aa50ca60f2819b1b3607940cd8ce31b324a1c0f2819b0b8a0ca435a8d5301a61ba40fa92708dd310240c3805b00fe02ec35687bf0e02066c06980c70c9a) (ReplayFast.packedGroup 6 0xfec6d6427f84fe0362374d0fb075635941e58d1b19d90ee61bb837d063a0c8c68891ef1b690dee1c583f900fe016c6cc81910bbe171424841a180b61ba2059d28701660dec6d440b383420ee468091b3034202cc034850306f60ee46808d0d07fa496c232807f04a6338c18082a3057a2ecc689cd691a26093490c43b9816601a40d086570cb20ee467185e51a6f1404281865b0c0e17ec32b825505fa0c04289830d09020b22671c37b1b251cf605d91a902750ee61bd85df077235dc385c2471aad0ee60d085df06f6364c0f1c06900b6193413182fd0602176418182a30a9235dc6ab81f503c50dee0d083b906f634048d946e980da00241bb437b877246cc37483b9034219346a2873d07fe0dec1c38ce301160f0c1968da086f706841dc86e9016601a428184651a6e3514034805b0c9a17642a48d971ab635ec6a082fd03ea0dec181870a9a8b356c1238d7a8e7b1ba41dc80b300d20684281846500b619346cb826305fa176418185491a82356c6bd837f03ea1c2e39e82730e3e1c2a6a0c31d064634446d84d3784c6365a399c2610e651ba61dc80b300d20684281846523661b1e1c583f900b61ccc131868b06ee0c741918d111b290ee61dc86e90d8d2ece0a8818923e634fc582c2bd06011ba61dc825300d202cc0d085011a76496c281846500fe016c1fc838b0e6634343748d951ada0c041268d4305460af40c492191a291ba602d81a1016601a4281846507160fe4374473387f219342ec854917650ee60d080b300fe016c2ef8d0d080e0ee458287330e6e1ebc35880bb03123512399c40700d2140c232805b0e660c741918d1123de338c1be4d118c9a2f1604583c2960b093c6ad4733880e01a4281846500b60dfc2a68d5a877306842ef8d0d080e02cc034850308ca01fc02d838b0e660ee45e2854d160a093405d81891a6d2f1602d81a1016601a428184650bbe34341c58bc4960b19348f7854d01160f0c6a5803316092f162038bb38d160df21dcc4070c9a1ab435887bf0f5e1d2c39b841306ee0df41e2831d077247ba399c38b0342177c6868407016601a4281846500b61ba619183770d1749ac39941a18166195c32c840f0bca01a406b8d410166103c32b86590bca01a406b81a11b2e0bf41868d88834302cc20786570cb21794059840b0d1606846ca8d5f1b0d0686374868b0166103c68681a1049a0e2c1fa80d701a201fc02d857d176607b40d7926b23cd2ece326838b0ad22e9a374c3f500fe02cc2078d0d0342093402d81590d4702ec35687bf0e960e2c20c468b8166068420580d700d21a2c3518d9505fa0c346c346a38166103c2fd86030ac2343406b80690c9a15f45ec854d17891a2e059840f1a1a0684126840b07ea035c03f806900b6056405d86b10f5e1cdc3728d110362153447281e70dd236520d0c0b3081e195c32c81a10bc91726124824f1a9906862e4925b034235922e4c0b3081e343420583f501ae032c03f806900b6180c2fd85610d46358c5d98da51a36352c12785c924261a2a5d9c65b0cb202341e583ef1765358e3268d6d1b2a085413e82fc976719345d985c317611a8e1fa80d700fe01a40ab8d9b0d46369468d8d6505fa0c346b14da5a4ae339a6cdc0b30816495c6b646a380720f2c04986a30f821d341d74d7380ce094c06c415b8c9a0ff40ad8dae9acf0e442094d3b811619341e1832d004e0efc32c825301b203cc86d4d018c9a056a671c38b1b611e563ca87c70faa199a2e4c54d11ca35ba0adc261251902ce0ad80b31b5a172469d8d991a0219966df8ce3049a101c03f805b036219942a68d67065517260598d710b9236626b3c1f51af934ee0748db89a3709449304ce39aba34ec8d9466580d2095467182fc8b9319348c740b3a50e056c8d9815b251601fc0c885c901661994686824d00b602ec35887af0e6e1ab43df874b04a6359c363cd970d6f357c6c446658d6e199407380e91b2e09546bd466582b602cc35b808b0c9a035c1e1832d063a090c945819100fe016c05d86b10f5e1cdc3328255236519960ad8d0d00b6364c6a986651b211ade94385c902b6343412680b32516064403f805b01761ab435887bf0f5e1d2c68d8d730dca1cdc35b86c69ae734346c98d570cfa35da68dc15b251601fc0c885c91a1a093402d80bb0d621ebc37287370d5a1efc3a580b31a36359e03486b71a83364c17e830d1b09346e3638da89a2301a45e2cd531a360bf2374c2a306011b1e126806900b6356c6cb81b10a9a0c0415181e68d6f016c1c5808b0c9a13bc1bb8413063a0f141e045c98c9a056c945819100fe01a42fd86051a1a1adc92d8d691aca097c18082fd0d8e0a8c15e83031a12124c69c810308e61ed48fd81570b922f1235bc15b1a1a02cc045928b032201fc32686b71a22035c121825b04a20f0c6c98d531aea0cb42a680e703ea1ba46c84d118d6e34440594d1b861a3542688c64d01164632686c2071b351ade0ad928b032201fc02d8d731a96359412786b70d8e475468646b782b635cc6a5824f1ad202cc045864d01ae0efc1e286b69a1b1b140348301054643f4684921d1ac51ade35b8d6e99e3039c0748d7a8d8f039c06e80e91ade35ec9308cf08d6b00e404a40b38982056c945819100fe36d405986c71ada365412f82550d6a3432363c0b309821b1a059c15b0982)) (q (ReplayFast.packedGroup 6 0x11942818d98875f016c35686b10f7e1ebc3a586c5075e345c6a28db88dd3103468046b7816601a402d840d0d9e3444018832d227e34ac6928d2d1a3e467401e838701ce07d403786950f7e1ab405d83f91a611a2e6bc8d610afa35fa343c08700d2059c0848d6119fa47c46a546658ab607b2248c0b30bda01a402d864d0bbe34a491d8d0d010e059c912803109220204126857d1b2a0f0c6c983f508164a1c6cb8d990716064c8a84491817209446b2420b8cb6082a238c0b3153111b668487b51a7109b6238846d2189082e043917b02ce008c08480d901e606120add18b0d2902e605980690c9a34a46b280872386059a059c0b301ce03a46bd80b90166039468d41559aa6343430185fb0c9a15846c9854d194902e605980e91b2d02ce24881550172056c105826d0c9a0fd405b80b300fe35ec6808d5b03ea1a1c551820315a909b61368d7a82b705540ad91b28b8b016c0fa86b684db35bc12d826c82b7082c0ad80b900d2098c18085c5048a1994151807f1ab60af46808d171b521ba4081818f196119960ad85c5048a01a4105863d84c60c0415182fd0606172602d8cf28b8b082c131815b017209b6034830105460bf4181805b0c9a35bc044863d0cda08646ad821b035e07d4123826c892305548d9420b8172365a0adc0b902aa35ea05cc15504160fd405c83f907fa36bc0ad81e307f2364a105c1550cae19642f2820b00d2124413183010b8a0acc6c245c582aa35dc2e2870b03c51716034826306020a8c03f805b081e355c6d681f5048e064490580bb234e35a2248cd930417055432b86590bca082c1c580b30c9a170424882630bb215a42b18567186230cc30990ac8923082c6808069092234dc28184650d8d12461c5815500fe016c2e2929901761ab43df86950922354c0fa80708b8b12442e282471aa51716105807f00b6193405d8d650d9e09746ce868a892305546ba420b82aa195c32c85e50416035c034840f092234dc58291a089231034207820b24b6035c1c58155016601a402d85fb0c9a1814248830105460af424985c50cca09142e48c89040a2f022e4cd7d08e6342a2e2cd711ada342419190fd08e61b2c931837689230e2c0aa807f00b6171494c84908b8b082c92d8d648417055432b8659041617921bdc5c50b92081a105c0d702aa01a402d840f06f602d40c88d371aba35f417e830103ea0c0c15186b7041635c235bc0d70196193410c8215035e086c136437b82aa0dec0fe86650d4746e41258d4c8ccb01fc02d86a286f7035c034837b05fa0c0c065815500fe19348c6805b1ac2352c12381f525050dee06b80cb0c9a0dec8c68d6486f7103406280cb0716055403f805b253202ec35687bf0e9610541e28d531b2a35d41e583c703ea454c676889b1b210556034837b02aa19946d4866507ea0ffc2028db91b6234ec280466587ea0fe41fb8ce30a0234ec6d3415582aa0dec35b86648dd3103c6dc46659b2e05561bd825300d22ecc332837b04a6496c03f80690dd20c0415182bd02aa1cdc68082070e0a140c2328d128e0b01fc02d8d710e0a09348d741558dd20dec332807f00b60e2c0aa87370e66081c12684908e67357c3998d8c8e6f1ba40aa837b00d2094c17e86650166196c32b864d09d6143c5e38b3904fa23d410188728dd31ba46c94733871601a402d850308ca1cca374c66506f6094c92d8067016601fc02d864d0bbe36ec05d86af0f821d0c6b28d0d1a1e3654045921e8ccb0dec3748d5f0cca3612382c05b0e091996374837b00d2094c18082bd05fa0c0c5d98d5f24b602cc03f805b19be081c39b86650816055412680bb0d5a1abc3df87c10db21d0c68781ad1a85343e19190fa82ab0dec6af81548ccb19946b84737871602cc03f805b0bf618142758d0f0926093405d86b10f5e1cdc8d5864d1ac5337e374837b1abe103c6c686e906f601a41298301057a103c32b865b0a1e2ecc92d80b300fe016c3268d0f19be02ec5e382051935337e20686e906f601a41298301057a2ecc02d86b10f5e1b1466f8d1502063516239813a99bf1ac43d787370d5e1f043a1838b0dd20dec034825306020af417e80c50196019c059807f00b60c8c47283770756152423983c5079645a466f827d0151343e30285fb0926195c32d850f1a1211cc64246e99b26177c1bd80b300fe01a402d838b1b12063c69b8d0d1a1e102c6ca83230dd21d143d787371a8936261bd925b0bbe36ec059807f00b602ec6c486af0f821d0c6cc8d0d0816365419186e89b130e2c2ef837b016601fc034805b01761ac43d787371a1a36246a2cd451b05362627585fb0c9a18142498d0f08e6358e64485c306f9351612980670572490c0f8802f0a92053c232837c9a6f06446cc4705a4a23462345c6b10f5e1cdc4728d9486f701a41bd868b1a6e177c38282069a6f0fd41fc8d3719c534f630890ac9a3701a412a82fd061a34f2345c37b00d2095417e830d0d16062469e468b8bbe0dec103825500d20bf41868d5100d20dec12a82fd061a0c0c03f805b049e02ec35687bf1a7a1b6492c81a68773092c8ac437b9b2e346c6a9837b00d2351428185df08ca364c1c5868b07713516059807f081e102c6c98d0d1b2a153419188e50dd21cd46a0c7c10e85346e1fc83fd0bbe36ba1dfc08b077d0ee602d838b07710dee1bd8d9299c7) (q (ReplayFast.packedGroup 6 0x1bba057d257015d08163df86cc815f07fc034832880e702bc0348ccd079209b4031865b00e648040608204879304248a2913e878703ec09c4329998e177c2be8cda85b701a4665426d808e021c32d9156840b06148bd41e580ba017c68340af815e34a20f1c1b904c205560338664815f36540aa925b1aca467419481e31a1a15f469f8069199a019c057820483c71c2c69f81891aea03ac92d81e51b26018405d86b30f3e1de435787c10e860c8c6b28cb50cae196c6cb8d01081e143c6cc84c103c60eac5e384f50af615fc1e482d905b609b21d7c1b903a90ca66ca815524b635942ef8d0d0afa01a466680f51a7e019c32d86570cb219346cb8205008a01d41cf839d0a260fa46c883c718c10c163e086af016602ea0aacd2902aa36548d98d831aa60ca4182437b80c6012403a4329881e195c18c8069199a018c326837b01a603042ec804906510dee32d86070bf6195c28085030a2612a424082cd05ad0c1669f818900fe35d4075805f048e366420080bb0d661e7c3bc86ad0f7e1ddc26085c10cae0c6465a865b1b2e143c0f18c01178e13d418286230cd21f443ea87d30f8e1f0c3d4837b1aca0974364437b8af615fc16d86550bf205bc1e4841f09b50ca62b48074857b03bc1fd80ba84171acc05d4207808a018c90042059b2e365432d86590c9a33b41f78181079605b453141ff809244020b3c045220105560348ccd02aa02243268251043203d4012801f00e502568eb809482ab35942ef8a990bf601a4301864d0ac233346ca8d531b26343403180f50a9a15f40b3815483c7196c32b864d0a1e326a0b3cbd902ae2a3c39d8072817301a466640b380d2330c0768cd480f3012c03c40af808a4802034c069017207fc057825f05fa0c0418182a3057a02cc0b391f30652102c105416781660dec05740b3817202bc034825f06020acc41180b9015e01a412f8301057a496c0ff91a30e6e11c2057c0b900d219340f1808b015e059c01883c301ae102c17e830106060a8c19440af83c6022c1d781ff015e02d405c80b300d2193468f8d25040a348c12d82fd0602086418182a3006617141e14205875e02cc6928d1f03ea34b40ff80b7015e02d405c805b040a081c8f491c90d120e2c698420583fe02bc05a80b900d218f20f1c0b900d21934102808702ce00bc8e0820522b602e40f1846d040d172609084918f3e1afa236c1ff016617b4909857d2429078e05c921700d245ec1d781ff015e02d432d826305fa0c0418182a3242606148df8329081e140c0f184650d8e17246ad4329810e01a40b380f922f605a48ad81ff06521ed40c98d46865334140c68d18840b0ebc0ff80af016a02e4059806900b6193468f8d2503ea0814044866d04b6086410d82fd060206bc42c4205816607fc05780b5017201a4238863d1a4507fe0ff9287040a0ca41bdc6e923650ca605c81ff250e0814034825f06020af415182fd0606496c045832922f6059c351820b02d203e4206846d049a081a194c06901724a1c33e820583fe022c034864d075e08140b380310786035c1fa840d06f61ac2102c1ff075e02e4059805b0c0617ec68f8d2d1a4a07d412386b7040e1584203854d0652218c90541ffa50e02e4248806904be0c0415e82b305fa496c32b868b06361b04043806902ce03e48bd816901720c0415182fd060602cc2f6846d040a07fc13e89468d8302e403482fd016617b42388d23048a08140ff8d250d822ce413e886a8d83340c32d85fb0cae18142078d330926143c94b8d2c8d1702e4248806904be0c0415982fd0cae1a2c18d86a3810e01a40b380f9005e45ec0b480b904be0c0415e82a305fa0c0c92d806700b6082c23680c507ea02048c080bb0e0a3412345c0b9092201a433ec25f06020acc0598d26892302e430385fb092219f48ad8cf10d0f493c6c7830d059119f607280b31a39124605c80690c0e17ec326849104860bf41808303054619f4043915b22f6059c1648169005e03e418682190d4611b233ec0b900d2090c17e80b31a3e091c9158d24892302e4034864d0922021c0b3802f238219f405c80b30bda1a1c2e382068d0f19f41fa8491010e01a40b380f922f605a405c915b075e193413185d905fa0c0418182a308da078c1ff8bc31a2919f624880b90d62096c33e8081010635b233ec0b30bda0ebc05c84910d62096c131868b040e016c05d86ad0f7e1a54343857d0cfa3562358c08700d2059c07c802f22f605a48ad80b900b6193417e830104320c0c151846d010202ec35686b10f7e1ebc36c86c5034e04e46824491875e02cc6928d2f1a3e12441fb8d30892307d40598d2f010602e4034805b0176482c35884711a461ebc13186e523d60c021d7c0b9016601a430385fb04aa0bf4180830d246e0b2205cc0b300d2016c32684911a5248ec043915b02ce33c4017803101f21b046ca83c30782364c06b83f5081a102c1e280b9043236ec6cc808103260ebc05d46c1816648ec694808700d2059c07c8023005e124467885ed01061b046a9925b1aca07942be8d0d04c21c2c39981931b321cde2078d008e67016c38280ba8e170ffc6c9470580b61ac43d786c51a9204e2360c0b324761b040c58d3e8d8312446ba80b3247634a4043806902ce042467f8cf123e21a543df86c10d5a091c04180f900b602ec09d83f50802) (ReplayFast.packedGroup 6 0x466435c4c8987923dfa5ecc473027d2f0e21e812287730dd41e4863d053e0ee254cc3f91cb5217642e81a88d07062437986df0d051f3e1fa8f2707f60ff47948f2b033e1f3a1dcca9901e20304061830105460ad41dc8dfa8e131c248fe8bd8953306c41228a990412086c0278a8f01492a6607581890362091437886f3240e1b7c0ef82a3040e378c0b586838d06069a31ec3c9036209145828a991d5a3ee410f80e104121bd4354829f0c792a660fa8a9896730a8c8fd4b05879206c459c80e717862c125ecc1b12306077c15182f697872f0c14f8fb897872ce402783c9036209141ba8ef901fa19f401d86950d2e460c37682fb03be0824151821b024205a45e0d14b01492ece02490de88e31c042384b3996722ecc07080ef1dad2ece59c820701de399259cc3c903622a64582cead043e1c0a31ecead0c7a3be401f80909533081c70a4a8f8152139c0bf4a5384c60bf244dc5b10cc5218e0d88703848a1c0c10447d1a1de14ca1dcc3b916761cea3e7c26301b10f261ba8fab0fa20f2471147638a8e0d9a1e4cfe10f9e0f222fcc7630bf1216635c81208f9f1aec3e78ffe8fa33f8412280eb040e3ad410f816d0092062404087d124ca451486f8f43018601747ff88230122001c10491dd24be0fe47fc48238206062435286a7235a1b7c09c81a705461f4e18182f68fa303ac75a821f02da3c0407e803f22c202423e7c38b1ff11f36048924704111f2e32a872706110cbe198832f0c1d1f26027823f07ce02a23e3c26305fd1f1602390de85970b2c0a442738d3a1c2413947c3853e3c1a165c63505890b0e161860105950af607782bc8f8306448cb409580fa0252195c05f06551efe12792108f6f037c8ec468980c21a223dac0e91acd1ebe1fd841882c713ac0b147ad80c248223d5c40123891aee07e86ba8f4f01f492a43c383160f0a3d2c18b23691e8e0c58cf88f430fe452946b580fa1ad227fc06909fd01be02d806e80d7016c035406d80b601b2038c05b00e114de309853682bb01fc0ae41df80be077a104c0810411057e03f815e86f301841bc409180fa02421d6c08307590dde030837686ff01841bf437d80c20df20f3c05f03cd078602f81e0827f017409f413b80ba04ea09ec05d027904e602e81388757020c1d5409380fa024a221c6150885111e30a8446888b185422244418c2a1102106c08104190ec604183b08c77184431d463f8c2218fa21fc615087d14e630985388a67184c29945358c2614d23cfc06523611e163db87aa8e1f1edc387477f8f6e1e123b3c7c70f4d1bee3e386fa8d031ebc34047298f5e1d9a35ec7af0d791c063df87008cf71efc33d47278e521c9a38ec7290e391bfe39486fe8daf1ca436b47738efe1dca3b1c77f0ec51d7e3bf875e8e831dfc3a047998f4a1e623c8c7a50f211d263d287488e7f1e9439f47878f4a1e1a342c7d30d091e4e3e987928f1b1f4c3c6471f8e3e1e8a3bec71f0ef91d5638f87548e631c7c398477b8ef61e823b4c79f0ed11b7e3cf86de8e5b1f0439646558f9e19523d4c7cd0ca91e9e3e286548ef31f0c32a47778f9619523a1c7c90ca917e63d685f88d0b1e9c2fc40178d0a005a340c681002d19ee33d80168d33016c0c480e703ea00ec0b586988773017c1dc473b820601748c9473780ce490a399c4e522411c2e31691348e0b022488343bb81160eea056c085015902a604280a883d7019c0f543bd81160ef21e0c08b0781165e326859683e7019c0f941ef80ce07ba0f6c06703d907c603381f08433022410c421181120842109c0890425085604482148dfb022486142178112085a2cdc64d0b35051e0328146829b01940a6414f80ca053a053c085014d029604280a481570214055414b80ca052a0a4c0650291166632685988b3b19342ce45958c9a165203ac06300e90586043816082cb021c0b240af874602ba377c04921ad1ba6033909c8dcb01a466d46e380d23362366c06919ad1b260348cd48d8f01a466946c580d23342360c069199d1afe0348cc88d6f01a466346b380d23312358c06919851abe0348cbe8d5b01a465e45ed80d232e22e2c06919810dd61ba8fed204a3e44809805f048e01fc0d88fc1031203ac2e290251f823e442f68e4b0d463c5c14f903e8d4703ac0c4816b0af647c234cd20500d51a2e29480348d0f1e9437e467d81ce47c2332c679216901de0328077020e45140a340779d723ebc0758f8300fe017c783803f00ee0e7480c9017202a0fe41e991d881771abc05d8f9f07f23e6231ec63d02da05ac743463d9d5a05c477c45ed808a0194900437586ea3fb48128f9120263d5c02f824700fe063c0d88fc101d6081c2e2cecf043e082437787c10d5e02ec83a846d87f241ba1bacfed204a3e448098e4b1eae40fc236837509b515fe0c780e70af71a643d786dd03510dd608180e7036201fc0fa824700be00ec8f886950f7e19ec37191e7002e07841ba906e88db039c7e0846d02d6136e14f8f16857b0af41fd86ad0f7e11c63a5841688db040c0c7807f19ca057a1e4c29f1e010ca614f8f0a860b05b47d5426d8b660902057c0730c0e17ec057915b0d0d02be1368073015e45dc07a860723620a82136c2db015f495c0ff80af00e6095418682fd033e030493691f303ca020c0348cc519b2331c200824b03620a0c10d8209060a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc0b88faf01223554353436f806e404a187c677062d00de182805f00020204125882306de00dc1878ea100723e2c7bb8f9f08da01b434a926d0bbe3cd47d1818b0e050c3e01b8f8b057b09541869230806f00dc0c48fb9006e061c12a830d197e32c201bc24b0362020402f830f0c7a3b1c01c8fb920b205b466980372092086c02b854703aa00cc15e91d30f6e480c1e2806d07020d9231ec6a901820c349244411882218f2354c30d04aa0204141821b04121bc48ee86f52406497c3548cd700721ad401b806d082205b47e74cd78bbe3b5c66ac3fd1db51a861fd870089b701940cd80d8861f03cc12a8069061d0dbe1b78f9088db3e7c1c58f9886df208c182800106de03cc3508ecf1f8241d4125805f207e11b426d4cd380720e441e9806d10b3494c049446d82da00e404080fd10b211b4380436f8d420dba668c39500da1a0634f875508310dbe4118305049606c402f800119a240fc76784db0072020407e85df20ee41d41fe923d23a61dec90186810b9e01b41b7906e99a301a48ef804f0472333e05484e70b6e332a666c19d028d332e2f18662999316c42cd4823860a00043e688231c0e03d46648f3519863e2a664cccb01ea095412581b10102017c66482830436082437891dd235a497c6668fa1033e48cc7bb8eed05ee0a8c1e14ccd87f63e7a665c18b1eed33261868f8a9047208c06080f504aa0bf41868e3e95330c3417b482383fe208c6fd926d1c7d208e71f830d031e095412581b10102017c54c882324bd2a6654c8e64998b07541b6c5ad06d9330e8b68cc1803a437a65fc2b505ed32c60c4818f1e71208e14191dd043608223e6c00103fe392a36dc25705051a860c48fc0860b00047ea8cbf00023fb46608255196200047bf86db1c461f3475a8fed1f5633040c4830504aa037401c805b00fe177c80182830436024435088230e0133061868fe0997f09342ef9002997309348e9482387fa3ffa3e6cd59000203cc7f68255061f477c027830e8e070ff438046ed89c6198a36dc1ff00010c3e11c923101520c3c88b4375833e0dd2351c5230b351a762518429226d1a0e18f8376843b174c06c40018002087480e463d8352024c8f686da843b000410e900c8aff0cbc1b344ed89aa19521e4c2c10576183a1bac26321c90db628f859a865316b42cd421d80023e2c1e481b1048e087410f82090dea0384040805f000218f40c4923d20b20af61fc9050843b00047c580011d8e18f41e4800106ea081c71f8189043a0db40fa80eb1ea2066c15e80c306510af60fa81b1048e017c82c8107009a03ac0408703043602940548169078a0af482e84ed24d2416a276c3950af601c21b6c1f501d60db406180c10653416419480eb048e1a721b6c21d009a07d407590590dda086c05281690afe0ca6038838b20a108763518f1280030dd410e80011fb23e1c8048ebf1f6613b47198329049606c40b6803901be062403f805f01fa216433d836d0e01069e06f86970d3647b436f8093034e1344866436d8d760db481744ed853e3afc7c38fb302da037c785803f1fb2092c0c480fd009201fc02f885923320814380815f0d0613b409d8f4b0336452486f44ed87ea119427690370d73067c281468385460ad409c8f4a81771ae40904037807203743e64001843a0dd41e4805f048e32e407580011f063a8404081b1043e08248ee80371dda499479a818b017500de0758173007e32fa000c001006e3ae401c816d03ea062407580778af601aa01bc247036200dc01c8cc0806f1a8c14f8e86800300047158247006e3d1c15a916d003a01da01bc0011d7238ac34180370082332480a468380023ae471580eb009240640b690df1b7a030c060839d1046405433fc3d3012500060d8818901d6091c02f867f00023314341821f02da0824379cd550de51a0e01b8e9324ca332a000c05f048e06c433f80eb19861a0c0c48ed721fe3b640008ed499973a1c0218ed319930e746de4cc789c6117233fc18900fe03ac6608dcf00923b5c6638e9322da36f407c867e998f3b5c024818900fe040c6de867f873a3b4c33f8ed4998b373c6fd803f24ca378a661c0eb1b9e1a0e10f816d0d060822660c0eb02da32fe10f87cc99733ddc31e8fae9913192416b43c99efe0f247ea421d840e08747ec8f87201238cc7d9903301ca062403f824b00be322465c803b065132f687a8016997301b434a870107f240ba644c38b205d0876103821d1faa38ac3e1901901ce3e0c03f824700be3ebc0c4867d0d2a32243804cb5818632c606082fc99130fe480b423f847e198a341c6f10d0646b4151873a960b47e43bc421d86ea087406180c123fd1f3e16783008e1f00cc1b247098a7e075234ec6950e121a72376c0eb10c5087664481b100be09140408207043a07d47038e65009e18f40c480ef15321c0491e86d90dea082410d8269014a05a40d543b9837a075210ecc89040e0ee4703821d053e3bb210ec1b1048a00ec33e86950d2e460c37682fb009e077c8ed8209041a18a410d821d050e029416f81690e2e048438780fb05590ee65828c8906ea0ee4027829f0f9d2a3e32484ba8f9f062407581b100be091404080850fda32c448687cf0412086c54747cf80be1bc48ee920324be19f43e74cb183120204042816902d602943e7821b24192c165828f768d73) (ReplayFast.packedGroup 6 0x233442086111182234446f84d91dda22f246fc2871b51234610185a5050e0ba404280290036022426b8b051d6e05c409a8f0491831fd475c8817119a210404280871182237c47d88bd011e3a640ab88d691831fd475c8817119a2104042808711823bb4468808f11ea3a62460c7f5102e233442084d711f616b4143861f05d2184404580890b32166c2e08515118216ac6dc48fb81160214662484191f62102662c5b107dd23ee756867711f63bb441e48fb850e184426a8d391b522152466c7f51daa1fd475c881711f6137c46688d111ea3b9a466c08b003602240158cc49183233445e90c50842230247dc4cd0cc20a1c30f82e90c22022c044884f11b223b421081571d6a24041b6859b11f614542d490c49d6b0a1c17485a51d693c063af843e90a7022c04485a50b5221541b688529df3139c1f74ef38b562332778c5c10cd13b9e0458085010e3a647c583cb1f193ae675c8ee69ddb16dc75848798caa1c749104877811602242d385a310ee0db443c4ee79dc61fd2772c4ad08b53b8e042808904fa38ca76ec66104813ae675c87f68307021404384e50262060a753c085010e3a9a76dc631091d338e24c8ce29db313742508d069daf1dec91e4ed5850e1334769c6111b513b3e00d81d49d8309942f24ebf8c2217048564eb9902e086c045801b011200ac75c820303aa0db44134eb9853e38ac3f44eb584062c12758c08b010a0fba752c5190a6938ae0448e2b1d4a05b40b88ef09d4b38ac04280891cf605ac7524ead8192031c045830100e523d647a8854902f021404388171d4f13840c04ea18e8648fc31f48cd811602242d285a911993a6e21084409d2700a400d81349c970a7c0c14d218aaa183a582c089010e0b8c6908b049c6716e41204e2b810a02240438e971eda05cc7714db9a3c219a26d4c2e91b512336468836d119923d60ab88f49b6b02140438db51b71381e30f8e069b6b36d477981711d4d36e66dc8f709c4702140438f6f1d3205cc7724e07855a18e4348c6910f79223604580890b4a16a4447836d11191a3e34784409bf718b43254dbf8052031c0a34dbb8c22338a6dccee702e63a6a6dac16b02da3a026d9c1711d6136c612c81c103d936be56581b919e92b2e1298da6957701440544ab395962aec19e8ab288ef17bc2f984769b5b16942e187670faa36626d4c5a504061de48fc82dc8393071c0e4860e9b4f06e40f64da582061cf26d0c08308021c026cec3c707a63b3a119c0f3046602a26cdc19702c1366631086689b2f137c1ee86629b2b41341c8905e9b2709441188d91837608426c7d0bf0c753636032848a9b1313842508d858852446a464c5190a6522de02b857e915b22dc456833f119122de1a0833b116d35fe1e583c71d051cee39d837699ab491426242af8b3a16c41dd42a9855217c4157440399aa3b742018ed69afb00e41e580929af713041d54cd587ee33526bcc255050535de12a82fe9787010c5e14d758b62165a6b7c25f03d535ae07d81031ce91cf602e873c9ad3015c01a4d678a4a18cc3074d65832a043c0a7413d831646bc09e4d63832e096c17b4d618942129c1b1423d847a357e07980a89abb4294854866a9ab7139c05181849ab309541804b93944e0bbc5c94d578a2e14d26aac78d0f01354e33986629a9b13743314d4b89ba337a6a4c4dd08b5351e13e831a9a8b0d442314d438212058269fc5fb0cc534962d38d249a770b9c1704d398b5a198a69bc5b90cc534ce3bf879686d73444331436186c200841b54d318cde198a695c6710cc534a63d988249a4f1d643c185330be610fa692c34107b1132e27784ca9a3b16d43314d1b8b82199a68cc35b08c1345e31a84929a2b18d41634d138852117a687c35708c5343633a85129a171ddc3cc85869a0f10a422e46f98f261be2682c7b30c7d340e33a866299ff147c2ca4cfd8cf20c5a67cc25b05f933ce3d9863899e319dc331427f825e118213bc27704fd33662678cd899db492c1844ce5899a198a671d17f0c71337e33c866299b70a1c1724cd98842132266bd1d3001a0782661c085030132fe02880a699630efc5e2832d21b5208e07480dd01ce3b023e6c37902b601ba3d5c05d08e61eac87b813e8f87148c2ca47a789c206123b7c03d070e0de439dc15b00d91c0e02280a68deb065408781608d5316fc1f8451180ae0754019813106d1142e288865f0a151a9e08a81608d1703d431ec04b21a914b60ca814688db075414882a0882301241cf807486df14ac3454305860a0fec2029086860b42541fc9088857b14b4307420589ca198a0b3c4e7015100de26f83e8800300dc00080e901ca3f3a000c0370002059c3e641a78852116a0b3c167034e037c0768ed6834f3ab40718fce82cf081c15e8e3e82bb1e143b784c281770c443314037860a000401b816706de40343e180bb24da3d1a05dc15d061a09549188eb920323e0c0b880fd017601fc02f818f0e760a8c0ec8faf0822086c14180c105ed05767c18d6b04ca18f478392651e8e063c08182bd1d7200e403586950d2e08148f6846d0122024c0ae815f05d216ac0d38fae8c7b00ec035869705f63e0c07e812102d63eba208c0390f4e024420891d6817700e405d446d82da3eba0b3c0371f060004715836f201a095407a830d198648cc0b382831e8e3c1c75c821b031e)) (q (ReplayFast.packedGroup 6 0x1a41c08027003223fc3b088f7209523fe14f81b490333f141c58fc68ec3115c1b383630b763a4223bc477053e415a23bc3810716421422b8762836b204c0da80631bc23c841ca8391120223fc7918f110c9220ac23b8807101e209426787b30eb2111a23bced906b6202c40c861d0c721ecc3d887830ec211dc29b48ff920223ae1c087e3804e0064153c54706c906d64098381036a0e1c1c582a71e5e0c9e06880cd0a050c962b188cc854f3b646ef41b580c606d4153881309523b9a153c1b500c637a40318ed708ca018c35683811bce11ec23f82a71db214142838ed4854f018c1c089031bca24041fc8325064e0a9c2a4846f8a8e15d2153c7e5054e23fa193c06301da375a192c06500c6374c0c58dd6854f018c34280671bb201946e98cbb0d5a016415282a71bd60a1469041b580c6019c6ec80651ba6377406880591bae062c7768de71bca24041fc838301da1924192837308de11d40da8685064e01f40418dc1111e378a342c06300ce376412782471bd6177c6ed43278316082c91e86df07520c9a0dac0631bce377432480671bb232ec0da81b30f021ec42a385370c722422193c18b03ce0a8c16b8303035906ce0da81b30d090c9603180671bb201946e98cbb00b21f8c47582a500c632ec85642a7a3a6473c1bf8013064e0c948fd82a71e090a962a6824f23a6473c1bf8013064e0c948fd82a7054a3c1631c86850f613bb6235880a9dcf379c76bc3891bc93b566f2890111da198a75ac739239e43d48e9800b02753a7e280848a9d3314642d085349d2f18242fe848e9d23008c00c90c702691d0631f83970e821eea715c5e119951ede03f87b69c47145c2994ddf8ec63c6a6ead0531b8b0e1c8254763804e00643b14dbf9b7e3dd40b88eaa9b7f05cc0b58e9e9a3310a42718d189b5b18643334da9a26618fa6d2c5bf01460fca373c4e50dcd32f6068802719790eae19183aa9a97063c6d24cf599c6375c6e0816d1ba9338e6718dc702e23802671c17302d63712662c027003216dc2a18364997b16dc2d683bc967723dc71e47cd802a001c3e64b058b5214e2480c901120b0e2c1c88f189203018c47dcde10706377a47bc38b0722411a47ac56d06cd23c634a918b06ed23b601380190a860d9a474c5bd0cc5238e20f843e8edf0c7c3b7426fa2fa09ba46fc72d068504fe0f38b3b027d23662d783bc91af0c1c39387da91a71394273836291a308c414148cd903e1ff41b9880a918f07d43f641a18d361ce41c581a08d131a240f048c1831e446245ec31f070a0dda440c045110122d6025915e913f1cbc3a24891818a030c2ec488f87be223619683ba8e8f0eb42e7877b0e8d222602e81932479220e21783350c1d2206078807490ff082437b871f0b9d21f676b85ce90f71ddc3cc858090e71e643b8486b82920b32430c06703da00ac06c48578f661e0c299485589a60a1c0ab911090a710a4427c6350c1d205e2d38816908b011c6de484188560d9241ec33f119120d6270850e902f0cf429947958f2a1602408c661030205fc02680a8901b18d424447f58b7e028c12047e18b520bb4134822e8eaf014405646a38116022435146d78b861542111cfd31fc215f47f441799dc601ee75c807b10fa032400d802b03d621840bc81dd19ea227a0bcc86b0116021400d808900563f4c7598fe1043e3f5c2f081d50a8e0fb47f18fdd078e224203dc17900f61fd475387e91d7219e408f8ea70196031c043881102ae1b5c32582230a063e3c3ab820309de23a23abc089010e3e0236bc029003612bc09a8e228447022c04485fd065101ee0bc8ea700f63ae443d88571082088a1d2c4df0cf2226a111c085010e234c04788f702ae3a620bcc07b02f22412100c02b03a905e675c8085005a006c3398201074a060c1118dfb095612540bc836311b222d447688c7099e108419d843f1d8a1d5c3b584c30796412a111c22310190e9610082231d7219cc36b870b074a211236bc84f0192031c014801b026a0c046da43a58196031c04388e309fa0e92100c2231d721b5c3f088110ce60804045808701120004014801b0982205c09a8e2310aa0db423647e18ce61f8440bc70b10191f863fa82030052006c09a8e2b109d1b5e36b87e109ce13942668eb90ace0324063808b060240fc480881710e6235c47882e90c2a36b240bc3a7118d1b5e3f086611d7219cc06480c7011602242cc85df0dad1f863398ead0cc63ae406480c70bc21b5e1808314895712ac6fd417989ce05e2111c4651d72032c06480c709fa0c041119044874b055c7c7422389de23b2100c0c9005607aa0bcc08b010a05e41cc83ea82f3022c042802d003615b41b383ea82ef1834150411f895237ea03dceb91d5a36fc3fa8817044620d4444883d00f6220a08ec61d19c501ee44084d7111a1f841748611010a01ec044808702ae19543bc86d70ed63364420887f011e0e9474b8e9102f205dc100811f023a32f41e1484189be3bb241ec67909ba220c0ab80850112021c7c08e990406023c447889b10fd088e7568eb90fea205c420883d117a088c6a588ec844718440428089010e134c0ab828705d23e0474c822310a522f63fa8817108220f414382e90c22167c40884d302ae214e32a871d05bd20f6427884909ba214c30f82e90c223bb441e84d1246921063fa8eb9102e) (q (ReplayFast.packedGroup 6 0x2d47d880910472018c36280bf0032333c052409180763aac06e87e710ba1a94048821b019e02fc141830d1f7d21763f380651e6e03ec01d83810d7a048c21a87631f8a0e447e547e7819a008c0b481611b7d02d6193807700ce231c7d44077812a0c9c01d838100ce01940728ddd0fce01dc05a80b703163d3c7a08f611e920e441ca867d03ea3d747b186950d2e1a7c324918305f61d5442e84350246004407f81df1c0e20aa42ec02700323b9c1b14077864e0254072803b00ce21747fd903103ea01da42ec327012a039401d838100ce01941c881a90dba480c35e88d30cfa3d0442e8ff291a701948148f4910bb1d8c07d843502451f9e6f1832707221f9c6ee809501ca00ec1c088d301f6062c42e48d380c61b14032802700323d744698e2a9bc71f9c193809520a6378c18690709bc7046c6f18381019e02fc14185b900c61b143248ccb09c2139425f4de380c61b141c080cf017e009c00c908d0bc20e4c1418ccb20f6356c27283628fcf1f9c6eec095019a008c0b4816b1bba05847cd4ddd804605a40668095064e0e440b08ddc9bc3114c1b14ddd82d605a407280630d8a02fc033806500b200646df8f7d1e663e54053818b07ca0f7c1f38f991996020c1fb8f850cfa091c8ae4cbda4a619f2193c06300ca37e404a83271c26062c07d813b235a1b7472e80ed035205a4076806300ca37e40c580fb027646b436e80cd004606a40b0816b1c092a3e0b980df0125200e31a82cc864f018c0328df908ca200c72f8469064e398247fc0270032137447f480380c6204c2328e3d151e137433a80631cba1b141c086630b6e200c6628cbd1ca20f1c72d4a8f87022a3a6ebc4bf097a138c2148460812b025440948e19c22385c1c18e12854b091c23841b59b36380a04ac2a5012a06d44708dd389d611ea470c02300321374270813511c1367e03280631bee24061c18dfc91c3018c4808de489ff13ac06880cd00ca018c01380230c0a17ec3578d11227e124c23984ff11c123b67108e1f07063892211d0c909ce1182152c42307220a94829829f1e41108e152809511da06d41c08813208e192483d83fb1e3201947ae84eb0846119425d845508f5110e39f882b0f7218fa211c80b0326125425484a11056201c31f87b30eb2110c2118421027613d43be86ca854b0e2c1c38095036a0194152880b08e63d7a152c1b508ca0e2c1c38405012a23b424a806700ca412c7af8d9f1fea19240c98fc700b203943ee82a510551a16270847b8cea143a04ac381004e00641538ddd11da06d4275838100ca025422b8649097611ec30285fb092511ee1c08ddd11da11ec04a441780ca018c0c681931bdd025620b80631bca06d46f08417012a1a14239819309be10140338de31ba63a241ef8f031e1a375c7934dd3880a0f1426f86850326378c6e98f0c9bc7018c3568e2a8d0b01947704095882e37840da8065012a11cc7704095882e018c35681b51bc210146ee88ed00ce01943428ee11e06064c04a8e8907ca0f7c1f38f2719963c346ebc08300b232ea04ac0630d5a0e041e2803901ba374c78685e11bae02ec0338f03019e02fc02c82830bbe086c798824f0129375e22990e69ba7037401c80671e06016400c8025048e025410d854703a91a160318de4882f37841c581b5078a1014031868500ca374c0c980d100b2375c07684170e9636843808de300fa223c6e04de1836a37a479080631bc23b540328edf03260fec074838100b2009c00c8e9b02a61d542a383651dcf0f1420b4ed78eaa105a76ac0671dfe091c1278f090bbe3c9274dc0d100fa020c742888f1e3d37a603186c51bba23b41c080270032115c1b1847b88f619d46f44e9184064282732c6090bfa124a6f4d1bd0c8e11ea6eec8ed00c6379c22b8ddd1e220e2c78a4de787021d8a6edc60d0c02124a6ecc61d0c7123b645d829f11d90bfe06780cd0cf20bfa65dc0e703ea091c380873d0d2a001403542a5854a1a32476c8ed19763c8c1ca8f2099770e341c58f2c91db018c7738de0917723b445d838d11b70e2c82f48bba0aa11de1ca9052836b0e040da881308ee22ec46d838b070e0e346ec8cbb2105376645d88db102611dc6ec432b83620caa6ecc675071a0e1c1c580690702376484148db836a204c23b88bb0cea236c1ca829f20a5236e0348381211a0e446ed907c917711dc40981b50702018c45d88db1bd2397c72e838f1bce39426f4c0631176236c1c08de91cd20e0c6f38e569bd719d46ec4de980c622ec46d838107120e1472a8de78cea376a6efd1331049376e65d8dd9998a198a65dc0270032116447fc4df06c523b60318e3d1c860e2472048db81a2033403286050bf6123c28148ad80c622b435f48bb80c639bc73083891cd51d862f0866288f7115c46d447788ee204c0da838100c6009c00c88ff08f61b8c73583831cb2115c1b188bb0cea3a4223dc1b5102611dc47f83810a0e11ec1c18063004e006414f82db0ec238ea46dce911177115c47648ad81a2019c03180271a2214ee05786c688ff39941e78dd088f711dc03181b51026390423d84a1064d11ee03186490d92141c28283810976198c14d847f08f623b43078e550a7616dc45688bb067a236a47fc47711fe06d2484c4cf1d3523fe031829f1c7911de0da847707220ce414f8dd488ef204c0da84770a0e) (ReplayFast.packedGroup 6 0x84c06b83bc900f153434447ed8be613223f2c0c3018a084c01983bc8fc715342b088208fbb12b428447d3a47e18ea3e6c4af0c951f2619c8d488ec7128c22d47478df608aa3a0c5a91aad1cfe12981f08e0706e40f742af855e165a344c7cd0d111b0e20786b5833e140233ecb9305ce0bac51c4647899e135c26a8a5a8a87246c48b849d124d14ce4698db31ef111d626e845c888726f4269891a88730d0419f8ab0882f03c438143dd808e43721cbc2310a8e0dc60dd81d486d7149c01a42ff8cee1792153c40b0a010a96087916c8367138433a8d3682cf041c1588146816b17f430186090386094c0f6409581ea1042048c5a70a6501de30d851710ae18ea02cc5a72181006605f801902ce029200bc06500ee005c02c8091071a0e2c7b4409180ca018c6ff83891bf901660328063002e01dc02c8def0716019479d40598366019403180170d5e01dc04a8067016a00ec1c582a5078a01640488f451d2a38ac5478cbd1e99024627183810ec6024202cc2a50702016445d809080b303941c5806500c61abc06880cd00ce01640488f4507ce0f7c6658f671e9a020c1ff82470cfa1a54380818d0a023daa152c381004e00641538090816b06cc00b8077012a046c1c0806500c6009c00c80b51b8605cc152809106c6212c2298184854b025400b806500c602d46e181730366046c42581f989ce061205ac063002e01940338df103661abc05a8077070202446fe88bb07f2192471589031be6091c47583c50fca03b402c8471082e377a0d9c01700ee0e040488cc500ee005c048806500c60e0447f86af1a0502460328d9f070e0e2c7af401780ee024400b83871032204c17f8077002e0e1c1c5809100ce3fd404a806900b2062c1b881b3205642142f085050fa506d627184608367025400b8077070e0bfc24a80fb0236101423987e7101606d436584a9100e1df441584f5054a18fa092c3831cd5005e40982ff016a005c324882a802f024417f849500ee025408d838100ce18dc00b880b119a12ec239847509ba118431c85ff0c121ec42b090a71a35005e17f8495012a01dc08d8ed9100e18fc3d98759002e0e0c1b5401785fe125431f87b90e7e1ec404a811b1db2201c30887dd01f601dc033806300b20e5c18f80430872186471290a70366005c87a87e70cd5024617f8495016a0ce40fc864910561d0417f80b50c920254048818b01f60e0401d83dd097a12fc232843502761b0c17d812487bb0e0447f80691bd502461c0802700320f742a182ff016a19240fc8339092a0244221839681230bfc2298095012201da2a1c56306cd0f7617f80b50c920ce424a8077012a046c1c0882b119a207c232861b0c721ecc3ac8813036a201c1b5c80f064b133c210843e854b1ecc2678421118d07e61c082ff00ee009c00c881303f20d946b0832483f30bfc05a8649078a02541b580ed031601dc1fc80fb070207e41ad84bb08ca04ec76b86ca83f302541b582ff016a192441583c50702204c076818b00ee0fe41c584950236009c00c8367036a11d431c87b90dd61f7402c87ed03f60a940fc436b80ee0fe41c5838105fe025405a811b00ce018c00c802506d60f7470486b11b8e192445d8e2b097a12fc70682470fc60f141ef83e71a32385419181d50aea198c11a85490bba382c70d857d0e8d0f761b580770702009c00c82a700c60e2c6e383e7070223fc03186b11a050dae17f8de706d6114c475808d070233141f7436b85fe025403b80b51bce114c1c080fb023603440138d1106d60f74071808d00fa0fe41c5838100ce019403180230cc6191c25e84651c1206147158e0d048e19dc64482a30c6a0a3c8fd82cd031e366c70043dd81a2009c00c83dd11b20d921b5c2ff1bce009c229838100321ad41b285430cea009c068836a8d6b009c0688d110cea365a248c18b01d61cf21b8c18b01ca03ec33e81f5048e1a54901919923061e941b9837119ad02461c08387071603ec40c84911d5e037401d8027003200942a3809106ca075435e83c504361a9435a449180ce3eb401d8069017e02443e4849119961a6c33e8fb4918f1d6421f47d38a0e198a17fc3810fa601dc17f838b071a0e1c84188ff00d2231c7159038918f019c463900491a705cc0b58ea28fa71f4c03b82ff07160e3406880cd101611cc27e909885ff0bfc40947d381a203340328e9e85ff01dc17f83850712018c72a809508d6046c1c087d31056202c01380191db223d23e9c07705fe0254235811b093a202c76c880685ff01dc03182ff07f239a217fc063012a38643e982a31c9e018c03b83811cd20e0c72b881311fe0bfc28947d38fba062c03180fb00b21f4c8d280ed1cd11f4e03380631c4e091c1278e370bbe39c21e1c5ff0c1a0b320daced9101502d605a80631c8201dc1fc809500ca37d406780cd00b2383c3ee818b01da06d48d683c31c720a8c469820b0dbe1f4c0d648d380c6019c70e81d90fd906d603180651bea062c01186dd035205a40b581b51c7122ee013801907ca378205ac0770716025403182db0702019c00c8025016a22ec6ea8fe30cfa407c3b1854708a6075411d8cca816b02d404a8077071601947a980fb0d2e0bec01d838101212176832905d0afa40423f3c193064f11cc09d40b580ee0e1c1c5904a81231d8c21a812480ef0c9c04a80771f6e)))) (q (q (ReplayFast.packedGroup 6 0x4442474cab95b6077465547d78fae36b27ecc5b30c9a3f562708cde9f9f26f424c89c69f8f18646c74fc58c32184c6c7843b151d3f064e1849913993d767ae89c4996332c48714fbf87de32c665883b30a9d3ed64a7849d12953ece4e1849d134d26ee24e89ba9ebf0cfc4644f5d9352125c4e74df79ebe37dc1c58f5c999b123c66684889f6313841a8913708563ebc32e83e90a9e142a7d7c4e10a253eb61d390968cd7276426889b88b0314642c046238c4619aa7d5c57305ad3ea61d38c509f4704c47a14fa18c323a927cfc4e11f37129c68645eb8bd60c927ccc4eb0a153e562708f329f2312cc6864f8789a226aa3b5c76b0ef13cc6798822e96f7188c3128b7a9f0b0b5418b4c5b818a140a625cc5b099e13446254c5b98f2135462d4f83867e2c127bfc33d160931c6210842518e13df62678c969ef3139422e4f7796ea133c5be4f039e463c0a7bac677221a0c6a77fc4d11dfd1496318860f06d714941b54f718b6e0d441f4466ba14e13bc3354f6f8c3e3d5a7b6c34b08c13dae02b83651ed300cc0ea4f678bee13127b1c7550dc13d5e28c85a121813d4e2308f51867214e2752c5a11d493d3e2518d069e9b015c1dc4f4b8b6e0fca7a4c6fb0e453d1e21785251ce133de67b84128d1f1a3c31f4d2d9a5a160a752c639217e3a927a2c49913913d0e16b82a09e830d0419f8c1a8bd717ac40f4f3785a23cda66ac623084a13bc66a866a9e772afc2688ad09e7312946834f3782620a8279ac4e71e6716dc69845838a32160a464d0ef11913cc637f878a9e5f07742a84b51881613f2439c8730b01111622285eb11912ca65948b509e570d0419285eb0a713ca62758dde9e2b3c544d04f27885e432a792c42f066d3c8e20583be9e3f10bc3074f1987460ce41f44f1785f61cd23b5c76b09893c5624b89c89bff05440bf42138376084a639cdff18e53c4e19d8324966f3c4c2d585a3166d3c4e62485a516413c3621090b298e7310c2688c729e173c2c2d185a5164d3c2e63085ab16953c2624e89a09927133c64e4c6b84d20c1a3fec4cf1801005e00b87fc986f31ac6498c3698d731ac640849b184d324e24c849d185530de61b849719253c1e25e845a9e0b268424d89c89e070efc691cd230925084e128821296f3187430f8b789e03048c42d81a89dff1de43b590b29ddb43cc063850096ab01748db4b2f96aa168c2d28b2e96ab2d542d58c669d9b417482783cf1d993b9e2da8d3091af235c3344ee589de36b2770c429094a116a76fc32d07811fb621487ec9daf01340524e6ba10a423c1c38e6a95172a2c2d48a148fdb12943f64ed58c66149c3074ec189de324a751c6090bfe3a8a755c4e3013e0d741f94ea383d21582646c4ef19193a7e1968e9b80aa0d923e9c7d318c53a563088ea09ce318c43074e5b8b4216945084dfd8b4237f2712cbf109b228f2710c4d913f5317662e84d91505387e02b805308c1386e13490cc9b33170c63191731b3138562d185a118892ce62dc8b3894d731cc2698a6a9c2717047604d8f8b42363c464483d8b521d9a3c4c33f107a3c043c44e11883e322a702c4d71c09383e239873c9c1b133c26a8c549c1737541df4e09899e326a702c4cf14f11c963bf87249c07015c1b34d278682349a6ffc4cf09aa314a6fec5a5161537d60478ecc9be7137c2844447888e1e226f8c4d50eed37ae28b861b218137a631982c89bcf12748524de38c3618ea6f0c5c10bc9377602780ac96a7318c5a94c398ace15cc61c4b298b422ca26eac0d7018a3752631c51b0b8616025a8cb510b52169c5964b5196a216ac6314b298b4a168c5944dd5850636926e3c04f014d370e2d185a118c9111e3af84469b67349c6824da5881a17926cfc5a10ecd365e87785349ac3098c2f2487b8a32168443d4d5d8936268a6a3c6310ac134d60ab8a4e9a5f188c27791e484ff138c1ae827e9a5b1e5c3bf88c89a4703540a34d1f805e00c410c80d71789346e06980d51a3503461a98856804f009c0684d0b8c4a19a2068c0d117891fb631684888bd71d7c3c445e9881a097468d45878fda17a42f5858710e613223f6c7791a161dac3f64d1b843200cc5e247d797261f5a3e9c6190fa61e5a68bd0df074133fe218860e991f13bc6474cd78862050c68b4cd39b2a390a667c40d05fd162628d85c30b111e1638b82870f09332e02b83f2998b0d541f94cbd99da42925c9d23f10492ce613e82fe951f1d9c694413d80ba04f252dc5191207186486048d98c26236247fc1c104b2086247ac1dd248123ae2e18bd091b3168428c8d0a91a718946ae41a181d20682466c0e503511eae0c987aa907b168441e467f81c619fa265c4250995231e0718cd28f5f03b43d74163826e058a3d6c24d0f5922ee26e8ee4872f015c1cb42a783320a9a456c19902c121de01f8a8e90af139c6d2484b8cee351a40fc5a111911f1e0cf87c68a5b043c29647e380d243b2367c07f010634bc69680811a46496c68f86cf1a6a180c2fd87e289ff0594018864d22f603545e2819700e50096012864d019e086401180cd227e467403280630d5e171408186c5004e03445e286c707fe22b403386b3048e13fc371850308ca063c039919b16720c023f2c5af19fd02d62ab80b4823f19c408f46fd8b5621da2c5c2590df908de2c583e3046e1f94054801f0042) (ReplayFast.packedGroup 6 0x2cdc47584bf0fa6410a59bc66d154e138432d801905320a7c0be913f0a7e0b5c82889e12006377a553c0d322e91f4e65a8d788db7224436d4693818a0a0a336c0190cee19b42708aa68cdb00643e9867709ca2a9a10fc66d0d26087c35b467f808219fa3e9c0190fa619dc55342178376085a553c181030a485c94a48eba032278478488eb176d1f4e0e884e7099a19dc00c85b50fa6278480c8f09176e23ac18d8319053e0b3c0be81971ac20c02475c2e90c2209945a98fb3166e080c85e47d389ce133433b88eb0636278425f87d291d7139c26684bf13c219dc2da86190c7e1ec485388eb061a378433448eb8cee0c643e9cb530ac6177c7858aa711d62f445e983a30fa52d4e6c98b4d8b6a147c2ef859695db322c7d48c9495b7400473381f5206900960128181030a021c25a8109242e01540398acd865a00d2554cba3093a2eda553c6110c7e3a843d9875905d22ccc5938b171e262cfa475cbad178e23ac7d68bd28f9f023413191f4804f03ec09d40198b6a021401386770f9e00646818025106a434425d84f909ee44347ba831905fe0b3c550c26306011f3e2da84e50262198c302854708c100660138881039a074402786770b6a0064331864d042e1adc25f86cd13c240647d9820305b619dc2da8663053e151c35686c1087a25e200cc677010a139c00c80a90186030406280f31eea1f3c18c48839f923fdc72b902d1e3a1a647cb430588020c12390c0b3230d096e12d82188e3315f410444b5806600bc89f914d01aa0ed6688807285f70ccc1dd40278b6a151c01384e50262118423186050852340c25e42e385920b140cd8148856f1e648288f26845b0bb463541219c8640840fa8fe4804f151c44085b5004e340c0908221853e0b6a090c6c10d5a010c36484e102d202cc0bf915b0d8a1abc1fc838301f6106409082fb0e99033e0608c5a817f097c0f6408d84c61762013c1d1019e073405f82b70a8e158c2da853f0132139c0278085011a0fa41d18bc5004e035c20690f3206e0a0c0f685e50cae0884607822d16122e5c1018c0c8443049c15082e301ae0a0c1108ada85c730dc218879905ad088606b80d505fa22040468acd21620544087860f0c2e0b8c4418b4d0e4209a41108aa90e322a82171c881011a220c55342af88e6352a05fc04f019e0adc0e88563010a16d405480bf018203140798cb5112214042f2865f2196049c0bf810f096a12542458c36819f0adc0e88085011a16d4326851f009e213c1d18aed09ce0ed40e690c70bba0abc0fe8211019e432c56d8c0f045b049c4128b970f661bec38a876d16120ba4116864f1bfe0ba417185f70992300257fc2e706112b6e093808d02fe05445a98adb179e2bfc5df8aa905da336413487710d0e089a56dc2e7169a41bc56d4b53811a20943d986fb0e2a34ec57b82ed044e09a44964883854612fc4414aed815203141dd484f8a3e16d43f2859b0376413a3edc2e724411e66147884e8e330b9c91087190d0e1e6465687db16a5220e7f890271c9e3f0c3d18f5a8fb7080c11642cb85960b0a15bc1d10ac60adc3ed88832012023480c89e105da20947d98d3d0f66169437d822d040623aa441c52100660edc8328cc88fb70adc61b842f201200cc0e880210b6a14840188563015231cc06180c1018a03cc65a8211227e14043ed88910bca197c0bf829f2066278417686111f66169454747db986e12542cb85c10912185c69e8669169a1f6c176872718d62b6a15bc5b51102074401885470a42158c4418b8b09ce3d541f48333056e139c1f48d81159a44fc0ca84b5a01612d2553c8251a7a1ecc3de87150e4e2a9c32988eb24423dda553c61115da0bb43908ea118d6169411082e1154d2bb6308902505ce48841708ea10af22bb27aac5e30cc612fc36642b785f24174151828f097e183c15f82b705823d52805c4bf091536061538acc9717008401880a9018203cc65a8891227e179432f8acd82fe0a7c25f9042910716d42a3888309ce0edc1f448838066074401085b50a42158c05480c3018203140798cb5042214042cb836d0b82220c25ac4b5200641e2441c8831a7a303a441cc730c9a2e2c44186170cd234f43ea87db0eb21c9c5a682ed18d62b3455c8ac50676415a5c5c299051e34f45a68b8b05da1f546c0900b203608843b34e35a1562092708ce3520560e1c8184c7198e2384463c4fbd9b4a0efa7aacf551c8640847f287a31f792f6e865903717b5422631990170c1d2f6e09382a08e430bb484483070e461c8437d8715214e08bc5c585a517b648845c6508985da44bc31c5087807601b2842c5ab045d41de0c5873ca0df31ac89182e0a0cb16d410b904f0fc9417e16481130c1d417632b913b0bc9415e56b83251599414631a8cfea09f166c2ea8210a08f049c01a503785220a4c01a5033897e40648215017852a405a817c5dd2026198a812cafb0b862bf280fc48308fa183a80ccfb513c1405e14b8034a02b09840f65013a27601ca65dc05f19752f762d187d291d723ac5e94bdb97ba170c5ed501185ce32f2806c4e5214600d4094845c9a07138468148038d86140427d819d10053be60518ef8a013303c5fe849d17c92e2e68586690c422e2a801c9d109de27227ffc4e11a55042e085810d0c1d2dee30c8b7a8d53139c3544ff9850e3fb60ee91049b5b)) (q (ReplayFast.packedGroup 6 0x457627383e8a2b315842ba515787f20e2420c515181f63ad23d6c2a30f5940c61e3903099a303a466851498e7a0fb48a2c01306ed450e0cc917aa26b0bbc1738a228fc305d43f0513385da0bbc50343db87b642b2623c4d709b2311a77fc5a31dfd44be2148e7084571a1c1154441883e126422051138b7644ba777d0a5222642826a6c6751a9914ce2998eee9a1b12b4686512f89c60d6c1f84873895a11d2136c085011209b2261c3a70b4621cc261487b8c2621ea891c5bf218d1c6e38d84c8a243032406382fc9c6702140448e32898b10942624eeb83a2303a6dfcdbf1dd50ca604580890651446e0b681a89a8b12c46a24d318b7234c25dac5a309b21d9a513cbb509a6133c5134bb59452135c5da5119978e134c5155117947a134c600511189b228aa887c40d07750db6044808b06d9441e07980a699372a1c2698c9aa20b07fc18d50bfa17e14da881d18b0ec9056e0ad8f968e57462c39550fd8a2e1f4287dc0e90f4923262d088c899db187c6764f7580863dd2876c5b321d7148c2cb4f2f8c523cba873c2e7219936b66d68ccca1cb0b14164819b20be214c0a44c5b85d2316a387c01f0e1d438e02680ac9e7b138c1ad845a9b03360401a46918c3e3cf434888249e7b077478f4191831e06240c88f3c9c2f039c07580ef1c2d37be0c781891bdd3c0607d818b1e0140962729024913f0c841d6889f0689322e0228c8aa1af0ed41968072a1ab015422d50d391c6107c88750c5850e0b726a5c5231a953dce27284608ec710a43b147c38ba21f0a403c407100d3bee12e82189d53138c2314e9d8c2a135c3b341719d3a05c40b58ea89d3b3a740b98f729dd73bac7424eef9d163bbc0b68efa9dd73bdc0b68eea917315f445c50c3853e0c6a85ec02d06c942ce081813a8393072410850b1832e45ea856c40b111905560e08154a1570cc41b250a98aae183a84ec4ff0b894266235849ea12f00e40364b698c3e18745b45095811e256a398c01d00620d92383c18b0e0e04e2355c7310d55423e2d98ffea0f319c4289506f81da06a2832ca1f13f607745424259838209640f55063820e45140a3505d8186437a0cac10f0329416e1d79057851e0b3c02982a0a0a30e2420944798b5e11e2826c107029540d613081f0a067066c0a6503187ee1052347c41f09321a3a817c1312255199e30d85c30ccd40b620583baa0570bbc1844f37851e3cda813c4e307e54096851845a8ba736942e98594a043174c2cb47d98f221f6280cc431091d403e167912aa0170bac3b350098c220bac26c8a8ea00314643c385349fef09f47f8c67706313f262a784889f87015c5664fbf8e3613127d6ccaf0b4e319a0b0c17b02c1009e0c98469004d22f620288bc9f530fe423588bc9f2f0ffc1918376919b06344664f77821e22b25ecc19317b13dd618f8385087a0d0a7b8c021077511e628f8596884f03ec21384789eb71c5416e4f55a1de0242793c4d71b753c7e14382aa83430fe40d0430589d60c126a5c5ad1a951aa605186a88b0316842c045838b42160a78ec4e31ee1381633c883494d7381453545e98b2217a275ac05d234923060c488c08f8301fc3e043ed80ba3ad21f5c3ed0cc20faa789c18b004d1e961c8803d00d91cee0d0838b21ea1e9400980050e7520f6309883c84f7184c3b3427584f609d406c4f0b82a204c40bf4ecb89a21d0a760c055220604d2750c04700e9392e3c185389c1701541b14dd585260a82676cced0c7536562cb858b0ac1330e0438cc287e3021404583f08983050c16443ab880213041d54d81a02e414267fc087010a05f2645c0f1015130de30585fd058d157e2af860e97b713ac286401983a20062554cec119390336043913f019a00d2475c6351e3d1f4e44885e48cdb074c5ed40198ac600621a6c1850302049c645421f851e359a00ccd81069a125447580190b6a087c3e9866d13c11f4e33a8d030c9a3efc284466d869a23ac3368019201220943d987151baa20943d987150b6a147c5548d3d0b8206042cb8151186d087e33680190b6a33fc4f086751a0619340e98e0b1b7a01cc2f687d3043e1afa67fc8eb0cda16d46ca86751a06193467f4d95869a19b46ca4dd58302054480c8f091f662edc1018d3a9b2b4024639861120323c241768a8f0b5626aa606c5d5181a179262dc20304510d362b185b518b619d433680191b2a436c871834d1baa34448634d959b2a16d462d867511d619b467fce0b19fd37fe35f821f0bd933fe2da8675205e33fc2f24d9598b616d43268d0298b7316c6c0c8eb026200640c24d79869e10ac2304d4b8ba2165a67fc5e30fa601cc3314cc98b5616945fb4cad8c6233fa645c0870069316e2da88eb0032316c2a383f11916085c3368563205e12fc656829f108a416c826900f1d96418c72183cf0afa36546104cad803223ac0c24c5b91d600642da8cad003223ac645866d078200c425f83bf01ae035417e8c5a959b022c5664c8b91d616d400c8c8b195b151c1f94c8b8a3e16d4475864d0cc617742cb87e500320734382821101a6035c25f83bb0062316e821913f1c9530de0fe8d3a981f02f406482828d27035c3494c0d84a2095c2cb4bd384a208425dfc1dd18092e2e75f85e4966f012c6de48eb91d6138432f85b50bca170469e89e0832b06540a448eb89ce138427284cd0cda) (q (ReplayFast.packedGroup 6 0x1bc87f8e8a80df0fe40c5838908d601bc007914880df0e2403740639cee465c03180951d1d018e7448e770642018c07c40958dde1a2c7418e891cee3a143d680951d1a46fc74340f9a31e3a1a031c40d04ae018a006ce7f001a45b4740406f831611ac1f6404b9d0a39e4123806123520fd4062800d064207e4747840d081e3a1c74680830646012c8cf923d0e02474c1d48695239e0ddc8c1846705463a2c03784111b8102c60fa8d6b240601c202ec2610ab62182011c18d1b4100367428f771cee008c74791a50abe00340898e73016203e483b40238abe003474281131ce600740118e7d1d1239dc39d91011b81008e7428a990ea639e2006c55f022639cc0068015831639da006ca991cf23a14740800d04aa098c73e87531d1d0036232800d022639cc54c8e79002a39fc1518e811d0a11ac745805d01620c848e99203004604540ef81f5080d045654c8e79029a39d40898e7300ba02c4017832b1cf61c146b18d9304360c0c8aa8e7c804707741b98071080d00560898e7308ca02c407c80151d1e469475a4015822a2a6473c8e85022639cc02e80b10a9a00348e991cf240e1d4c0f38e7d002a0de4744838b03fe3702006c00d1d1a008c014832101063a1c205905e822b0034746832101ae140a006c02f001a39e4740825f2346003473c8e8104be044c73981931d0a11cc0a68e75022e045405880f9005e33745ec86cb24c6157c8fd80810106003c73d8e8706fe152447f81f30b260afc307400d801a1cf4740400d9d0a0abc747854d022639cc0c98473016203e42af800d23f51cf639e8e7d23820c848ce42afa34a157c157473d822639cc0c98e8508e602c407c8d6b21523a3c39e91a5805e02040418e7b1d0e1f1e2c88efa855f044c73980b103263a1423980f90e790536157814c880f43fc6e042af880e3a3c0898e73031e01fc74280b101f2157c74483f91cfe0abc75a8e8d05461f1c740414da34a3a04151814d06420c028d2ce851eee39f47408d6b080e3a3c0898e73031e01fc74280b101f247ec23284731d1a103c35c505f819e03620a6c14d080f2a6473c8e8520be47047428a991cf2101c82fc7531cf9101e73f8e81234a3a1420381131ce6063c03f80b101f20a8c2af8eb4953300bc740825f22fa07aa0efca991cf901be037800703bd044e82f8113029b3a3c1318e808227417c08991c11cf9044e8548e791cfe0444089802f057205340f750a98ea63a1282fce8106420c0415a8e7e8e0f102c743455fa3523a220a6ccdd0642053431890a8816302c4121802f03d646c4058404b8716012c6e0455d8aba157a058ce79049639ec1238e7d1d02093c74780b1048603e4017832119ba0c0417e821905460a5c73b8303061a163c82f82c10e0e39ca2c6c58d1789472e1fd8cd0a393063492e51c7852a3a8c76a51c580da470e1c58e848f431e8474247ad9d0a1eb4742831f07f20e041bc91cf0e9e1eba8dfc08b0642102c8df80632383095474051bf8bbe3a3c7428e831b8246fc3d6c5490f5946fe1fc91a90edd46961908a98a3130394036437da33e101c126808123120df43d6c54d159639e21bec081049a101c8c48061235248f41d4815324c60e2c19091a506fa39cc2328acb1cf21eb40a6518980c246a491e83a902a6498c1c583210a921e848d2837d002a39cc232814d0546079c8c44719849a1c621f6c3ed06ed0c861908e84a3771d543d751b78eaa104a8dace7d0bbe3a3a8d4c0ed1ced0c8619091a8a35f01b40048378864f0e0c3414321864211cc8d743219d1239dc1fc80ed0e7637041908e8b01821042190ce771d1203b419083271d0135ae0758e76864f061c0cd8197033e39cc6b583271d1946c673f82b31d0146be746819f1d0146ae1868e80a35339cc0cd8e80a34f137423051a588e60df28d1c2a303d5053e0cd814e8643455c3aa86ca827f0fdc19083ac801b002c006813ea3433a241fc8e848f8f0c343e3518388ca11cc8c1519f831a39da8cec2a3153239fa8cbc08b1d0e3a248c7c0951d09018e03180f501b1462673f82b91cf135a61978d68812b012c076806107ee020c04a8e7d02aa46243a791d3031a062c0c48e8d1ce639d4087915724d23a2a04ad18f1d1a1a2c6bf8e8301ea03b41fb809521be3a2c00e90510e9e473c7cb8fa908ca39cc8c9c19d0291463e3458d7f01da0fdc209874f239e3e5c23380951d1546268e78f9708ca46240c581891ce6065473a518982aa018404183f701da1c043a5918901da46368ab8e8aa3133a141fb874b116a3a0c6bf8383082505561218245048e092473d8e7902aa3a3a025c3831d06012c1c08dbca307053c739518181d201ba468c5910bb121fe126887e84a30944468517d856639fa195c0810655420e1518d219cf6358c73a47539d1207e6127854d080e03bc4038dc121fe3a2c73b915707121d3c3a991cf0ef60de41be85cf063a0c8c69084670aee3a1c746840b03f20ef2403c0ef049e07d41c588069eef0fe474441f9831606247398e7503f23dda690c3231d0e0c7c741800f049203bc1fc806102a6461c3aa83c51a4242b47464d218f5e39da2acc5591a41395e8be8e570716420a8bec383070e39a2784c9e11e1226fa8bbd12b22eb014c09a517392aa45a62d589b2a2cf169c4a651618a2e154a8afd0171a2912360a286350919) (ReplayFast.packedGroup 6 0x10a46a4477982320daa2f8c77923ca47e42f88df28dd3182c4784261992618fa0f9c6e903e6098423c414f8222053a73bc4e3222936be0c48dae9a4f169c69346d78c421b5a73ac0ed22ad316e2d28c5a9ce7186c8b045d38b5a174a738c4ad1f6104fe1e3813e864f0fe41934e5f89c63db26ffd1911bfd35162718d44806f16dc01b4e5d8c9a423a72bc0dd212d22f623388bc9cab19345e647c38b5a1f0a729c5a11f89047630a811c9ca316b48274803881e200a715c5a71e5537ce17382de981b16b460649bb93763d72696c5a11a590a5614a8ed4999f16dc6674dc180a644926d7c0df223536860c790b29aff014419683df06c9085612e85910429077e0ef8e57071a0e241c28e5483bf077c6bf8393071e39726bfd07b072a39420efc1df20f92cee59d90529af704bc094836a84bf19d46f941f184be07c20b3c4a502ce1c2a6b9c5b9040918ae31583730a2e07742a94d6b867e434a6b1c4e50ec517262e4820a9a7319e47d7476b89a6055c3b54d2789aa349a690c63108521222547c611151d341e28b8f2e99bb16e466f4cbb8c26145c2d390ef102d324e9258afe990319d426f850e83bf077c84641e18cee07825ecc2cb028d2d462d085a9161d1b5e28d86d6958306346d44ab785e2023c26c90bb045d0bee17d860e956715bc00c49bb9566126c4dd4ab3933612644ce4a9d9e2a26fa54cc0812419288628e8e7091ff123c0838ccc91e30b1c164825f0129239612f81f286630d94321832e82cf10a4683845b00aa0d940188331065a1224247819d22da051c0b3807310a50ade14782b68da30a1c36848b98ce60b5425546ab80820d0c355809290ff14542f78ef10b2d216e8868ff0900f0a3c30747a58f4a1f960c0921703091f7e33b837c8fab0a7c164473b87f21cea3d6c18b03511e9627086c28f4316847af476f8ce63e123a9c55b20691d1689887d50e2a1db47b382de8e7b1cf450282e714051cf617682e914410abe20582ae8e0f39541e58e52887310e43838ac08e33007c01781348e0f2acc21c833b156d1bc602a857e887310e455946cb87a60f3c83a46bd880a119c1bb9103093d1a86837885b17851a2e2008d7a8227044c1fc88f08d13016c0fa824722d511161a084448b3b13dc28545938cde1c2a2afc04d014d153633a837c882316ac2d38b40880f01246de43db9e6214d21d8c2eb1b750ea62718f32872f16dc33a90b486ff169c2d08c5886fb193469c421d8baa0872048c34101210d761ae81b48657197c1f94321851e34540e7814300690afe14782cf201e0c5416280531b5d0abe1968bc484e70bbc1738a2884af135c525425383f22782106c19916a107e67a289be83d740542cb41e781a607b20f0c27d0629077e72b83911cbd019e2d687e52156165202ec06700b9070e2148f3c82c30d44754414d8b8211e2091c6bd024504e6101828705d20b7208ac5ff02623d447b940b589ca3c1a058c4bd08b901be176883c80d700d4851834b1ee501966498c8080c716fc77c404b8c1617f4162401582120582006c0eb00dd002e32f8184800f03b43504005800a02d473c8247049e46d2002d1a11d02001473c917d0096030c0dc81ea800b001402580db001639f400a830304e6001402580db00c63704035800d0006001a00ace810096030c19082fc801b003400a8e72800f002c73e8005001a39cc02580db00c6370402d870123a645ac65d8695240e001c03881e106e63a12005c0051d020034739804b01b6018c6e08e7703162a7473f82a3061a002c040807f1a41002e0068e73009639dc0c58e8901b6018c6e0805b0e021a548e18070800b3a040068e730096036c0318dc100b607d473e8e7f061a3a2473b818b00161c048e98695239e019400480051d6a07743d0400b801a39cc73b818b010201fc841800a80cb012c06d8063238a370202ec1b91ad1002e0258e89001a39cc06d80631b8202040058e7b02720e5c87a8e830d361e92025ce851d12017405a8e79048e018c6e081f51ad60c84403804b07160fe474780b11cf6022412e80d900ca39cc00a87df022902c605a8e7900c6370402e81f5048e0fe46b5838b0d1215244038e8f009606c47408263029a005473984db010e022c73a8e870646023405885770de21d1410681590761053605a8e7901020fe40318dc10716017412381f51ad6045602d91f681f30a646b440b59cfe44f4740405d9cfa3a1407c80631b823a248d4838b07f2053474388e5239e1d3c02e8e7b082a0e5c6bf405d838607f40a68e871d0a018c6e08e890716045419081df1cf202d4129886100ba35cc2ce856911723a3a0efc0f900c63704472873523ba06c42ef8e8f1d021c6412a9280829b3a1473f91ab0bbe3a3c74485e10bc6337433180631b82094473d837d1d1a0fe48d480f907b61dbc74141159d0a03e40318dc107ea04540ef81e70bbe3a3c744814d1cf22b2c2b4856303f23a1c2058e8d06fa094473d41f980c637041c591a911ca473c3a79031082a3a0c1e2836108a646320a6c21b07ea018c6e082311cf60df40d8814c83cf09f40efc693038746ac73f4155959632dc2b1905a829b21fc746857d0e0d045666e8e2a82270e2c8c040f981f239e42ef8e8f0a9a3a1207cc549159502560e181ec80df09248e940639d0a018c73e81551d1246a473b800d1ce6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c42d081b109ea1df437b4b5785e220f2511c63f0f66293c511868d0b822ce47988a0704ae20f2286c4e306f91246210908c84c3193469b410382ba040c4d0896104c2137433a84951e521432130cb8f0c7e1ecc38a897524423be431f87b30e2a488413083a382ae267a081c15d02060e8c7848495171e12445ab8b6b092a05bc5b38c150b4e3a345474b67892a05bc26b8a8f0b4e2d9c0ab8c1896d734d45b3d2210e2f2e4c38b4b57892a2924527816f148e40cc156416f8cea05ba248c675171e2e945cf8a2309ae2a3c2d3816f17390e8e081849502ba2e3c5b78b5714362d9c5b684d716d61d14275825f16ca0ab62d38a8e8207057408183a282df137c28941038c3e2e3c31f8da90d1a1ecc3d887bd08121c543ac870d0e4e25d41439221218a0ab4155807f0206092c77c8cbd1966245c4cd849102de05ac22043a396de2d5c50d8b670c3236a426b84eb0762169c1d18b6c82bb05744d04be18b4240023e0c2e9107905760ae84478cee138422384950a25111e6d484eb1c090e8e6408b6482bb25840ae89750746262422387c0974730bc2778c2a888f12542728d85088d1f0614384e5214a1ecc38a8f0b1be50e8e4b0897502ba0e8c4c4816904c212540988f4308e90e8e33a910d0c0e3e8a0aec961174605741d18be502d23c2413043a385ce2f920aecba305f225844d1815d0745098614390a511a61a341308e070f661ef420487150e4e43146f98cb3048a1f021d1c4e10cea0df44cd83a31ca63eca1d1c61f11a613ac64090a9216a36ea0aec4e10cea0a1c30f86110ca62f8417390831a6e0df40398be717c60e8c28c842102ba1b44275924d1a092e8e4b08ba51746138433a861f06fa3d5c5d351358146139c0c047c181d61f0243cc15709a621e2899cf4308b9449633c83189a6b34d4618425784ae44945244be1973e0b9c5f0512589ae134c61247d18c261f4288dc4cd06f944368418d73171d43963c087930b0542ae2148524a0b3428c22e504982320d7401a4ba19446134c5d04ec988c23b1e216842b039e373e0e58034971f44d48558b8e8ab7156c2aa90e4847b0614028823c8e0f13940c243cf879e1c1c1e583c71d891c1e82483d31d8d11fe383847f078e0f4c6e743cf9d9241641e7904aa20711847958429097921060988f2b08ea015c42050f5832a05fa841d083171e0bb457850ef85323d12296c52d02fd3d0e0988f42a1a718242b050cf832e05fa7a1c60d1e8523ae07980aa802f005c4754ed5802e3b523bcc0170ef10cce00b83329b83005c6e04e79802e39e26bdc0171af50c8600b832086d7005c1b54525802e149242dc01710b5087600b821c9ad3005c6b440f9802e03e27e1c0171f8501ae00b806aa113005c8445025802e409213ac01704e92b3600b8acc869b005c1a6466d802e19b215bc017056d403600b900ca06f005c81b5017802e405a13bc01704ed0dd600b8374a197005c88650bd802e432a85dc017219d036600b80d8806b005c01a50a3802e428a580c341133128d68998a3505e22c0285ac4cf09aa3062859c341148d3d6e7ad87b2a1570b9c1758a34a153169c2d08c20a067135c26a8a4691c70ad481945318c3a107c6dd86390f661d64368853111c5349e2df8d5299e7349c67950978f8615d2847c5a90b422c726cac5231b29095e26782568dff1bfc74c508d8da214c4192508b8c3e3a3a37fc6ff0f15420e17482e7160141f61968364a0f7183c1b7c01706dd41de1a08be0a0eb16b42f2505f8b6e436a82ec34b0e21411e00b812d208d413e08381488e0f1c1c6e54ff5870e3fd21a1c31f068540d626e84baa06316ec332501d8b4e3b2a7f8c6771ced3f2e33c831a9f8b19dc68e4fbf85d61daa7d8c5b719e1076614381d90555363630d8e8e9057186426c8e8e90270e1c7e5480f8cbe1792405c7270459005e00b8573002e20ac41287b1214e44c4275880f101636342538812901f20ac41287b1214e44c4277880e9f0b0fe41bb4f7782623caa7b6c5f30a6d16f62de8ffe9eab169c28b8f549ecf06340d44f5f826205dc7b947dd89ba1f727aec4d32015343626e8d0c9e8b015c2364f3185d20bac5034ae38b2a166c12e81c894332b8c1788a189e5713942314f158bae435a699cd330b013c1e2be901c8dff1bfc62d40498092101a77cca3502ae2f8a1f6c6750bc9003e8a4800f07d92d5603f8b549de3033c2854ed58c6a123c74b86050c1a0cca024c1b90ad201226c0c4dd08c523ae8518460866723ac6c0421f8666087a3bcc6090ef1047652b8a6514b2191c08e47cb85de1f2a6f7c3f907fa0fdc8454049809237ba700c40f0a0537be82e81ec836306c412582089bdb37bc700818b1bd93ad62d9852b041e165a747c6112469008e1fb80ed00464612353c1970d4d3a3626c84d514910c3e0cd830f154d3a2e35382a082fb45340be4e89a2560be2743d0f71b41111e78289a887b70bb42d4826907b5024626a8341088e0242742c199081644fc0188d10911b103444648178a2e205a741c1fd05c1045e0b286f5022e124a464c61311913a065b185a716bd293652684d3185d358600d90bc913f0fdc44f448d89f2123212ac2fd04aa3582137c24701de43ec0fa826e9cff0c2492588249cfb050c08c4e7b9f7e48823a2c15709a61d1273cc0c9202e18d48b1915e9927) (ReplayFast.packedGroup 6 0x18dc25f8399066d14b6150860b0c021834661852d1b0a400425f8399066e124c153817e863b187c31b8639159a1ecc3ac811b0226133418e890913a50c7670a8bb905ce422a089c29d024e11940e781cb0b720b5c6618d8505f2400425f8d83063a06c41cc839f0cc61c0c81d903d1c7241042f18fdb007a044c703c1f520352b3631b82d709723612155c857159a018a073c61f0c6e18e43de87270f621c343d9878305ae13940988fa31ebe3d0c0e581cf08ba3a241428293067222d4566916b1c7240f41558e07060e40fc1848f0f00760ffc0c5808301cd3d160988f451ebd469687f82daa34746744c951a18ad230428cfd1631d1d467630f8ea4a32f22d416d518f9b1606ca8c6cd4d0c0a0b6c23088bb108946162d18b02a3070b9c1768af2a3032c0c1748b90a2fb25547488980a11f244c4c085a104ad414617782ed14153c060768f0086bb18341ae41038c6e040a0aac27d02a94136076904c8e77039439d4c3b830630ea72fc183211d2c760c18b1c874b19341d240258cb600920a7c2bb029d1a262158e5e8b1b184c3a141678c5a059a222c5a70889039e073868882270e2c0894007831a001a19ac3350b19130e26884c2a09b0fe48284dd5a09a37540a54a15942a0bc41748a3094030bac5004a1595fa0bac50a517585da0b9c4a3516b85ce45ac40f8980a2d70b9c4c25163a2c60bbc1738912982f305c48a5163922a0bac4b94a3d947a0bac5cb516185da0bbc4874a37a2c228dc1788b02a2c30bb41778a089487458458782f11485458617682ef142928965128b9105d628da5cdd16117360bac52150d38bfe434a8b0c2ef05ce28c24e6c49b1399289617782e71449457e2dc8d4ca2af0d1c86d5155867e0cf44d5514990e622ea886cf511ebd3d4e14f8f5298d301cc157849294cf299c2698c68a1ab134c4a84e0989a63a3a63fce0918fd0d76148874506ba40da77fc4950a26094a77cced514fe13445314ed589a6136462c4a87950e1364630487386b20d243a290a310e536a622d846308561d12549cda913de0bc45494a11942228b41788af894230ba41758a10947f28fc51682ef173128fe17382eb147d27062728ef88a6314c44e04d5f825610ac85e4c3b82623dcc0e98c3a9a43067c6ac4c498472357a3b5c42509de1daa623c4a31a41310677f84d91da90476323811d09b230962698c40983b30744fa84d113f1307626c84d315792e9e6128c47183929be5d38a6f09aa298a5d3c4d709b2312208ec6530c8e2e9c08e50b58946344a706c2d71b05361e2dc8c2c98eb383462284d118e930666c38c18991f323c64c50a98cea12b47d74ef982623d3a612cc4714d928be6128ef9147d284e5178a1305d62bea517c2f105d228ba852d0a514260bb452050a585de0bc4586504789ca411a847c1311ebe4236150908386b20d2481b50478c62128c21488ff1e9d37f66fe895e861f0c3c18b819f092540ce1748948a01b00c42178ccc9b5b18346d65001a08e40dc1504f31833e066c245485b81860304062830110b5396e4b284d7122138867108abe9bfb26544a4813912e52d465a88dfd182535e66bc82a09517396c5454d7999f645d261dc1cd21452c7627281311af2117421690bc962730ec58985a3163930ee2d285ab18412c668478b190b4a30ea376c5bf0dd93c2e6ff831896172c2c609813917313bfe53d84d114bd3be61788b0a9dab134c62a4da985d60ba44f64d8785ce0bb457c4d8585f2410a69ac49d13813416083919299ab117c00b84dd0979112e2a0844a9927017c0114b339666133c59f4c8d821604d2618c04f00a606121afc34f06bd1d76851845a86bf14741af8b928d0f316c343875c948f134c26c8c5683d736c40f540af815e361a503ca070b56291a225c44b0c1d294e0cb8a52985b371c1204c2b82920b1a2a1c5431395309617682ef1421307626a8a6098332c2c1748b9896d70d24806473d8e7a2dac60bc2eb05e22bba60ac033004207525f3c42909252f966468c9697c7416c5b6cb6d05912f1e26784d515792e9e2688a68974b183c32d845c974314ec6ff4b9f82ae3bfa5c9d0a321112dbe15084f522ed2db614782b524e605223a2c1330e892ade55b90a918752dae177873c96cf133c5e34af1976a3b2c5344ab7a152168c60e4a23a1aa1172292c2c50a4a0b22084c10902c9234e277913090f30b3c81747c9a2ee1c640a18ed48efb16ac55b4745825600d237bc2691965150e24c89c08a63135c2678a7a8a4b0bd40a444f5820e0b221d8cd0b1c260c1a12bc2ef1d3906c621785248327042409a415d9352040e081896103260ec40ae8975186a267c17586770c22055c43c85a70b42306c3898e7682bb0ec40ae810312c2064c0d884950c3e19dc27a8531133e0bac308874509de21e427585a704ae097c60b45319862134c1758d35186233543a28c2d0a1313ac12b44f5892a2e9427a8ba109ba184469487670b4215345d344f589ba0bc42a68af1174e16e466f86050f92363a1d8c15d122d06c631f87b30e2a245c4ba82eb0361095e26e8256874712846494257894214220c9c96102ba064c2a189751a520bac38a81b1874648820c9c9610206057451189750c7e1ecc38a82eb218a48840ab82870f621c3430f82ab11a61a342048e07032634d4175861f0c22095c61283b10f82)) (q (ReplayFast.packedGroup 6 0x3e34343c4190e9e480c72b90fb1d8911063438440880703940d686dd0dc2480c3aa8e5700da100c01e8419209537362a38dac9b97092c1278e2c86bb372c0fa835c9b97401c783902298f7077460f412182422ad2476cc7b11d937164e189e513ae38ac4db4dad9ed20d9a3b5c2eb0ed5362e1f983be9b0b32dc8a383149b0700c40108134923714cc441891712360cec48c4d5f85d6251a6aecdd5051e2962699c23104252db61478633058a0bd4147863316d9343e7e1832d039a0d9a661c97713661bfc4a64c859a663a621f2c36121b20f9476e4c7b98f60e441c58ff298f73fd47fd4c6b9b9637441c18dcc984b38bc1c18e30835b03940d64c1787220e1c7b04bfb9bfe0c5259dc6c90d820e0c3624acd96762b346e28e408387115c1a581c288ef11dc72083891c7911de1c6847697c70a3c17a8be297df0b54147862f05e60bd46d38b6c97b71d141504b0b958a0e9c56b4af189ae133c5404acd91ee0e0c71d4a7981ae47d253ac08501160faa3d0c6130f412966150805321b91c4e0ab87129483155c05f4a39989a134c52c49f189a2136453c47118ca61c446128a5693df126c4e549ed93f2133c4fb49959472134c5fd45818f0645c440f8f190b01259e658825e92cb2a142698c9892c727ec2698ad0888b107c2224957943e134c5be44918eb212424a7c49919e524564408e1c83b3135c0ec482b8b4a3a52388c5a315e11bce2d18bf28daf0cf483b45e397d60c945f7411d8c9e04722becf7d18f515965db8cf317590d7671f8e450afa38a20ecc4cf1475070e1ae82a081cf070c4b781c301ce125430f863b0f62429c4ef8f99223d070e07381d90386075c4b68965093a15920ebc6191ead070e0ec895f01ce12540eb86d70386258c2d185e312220bbc41546d783ae07640738967093615962b7896083af07644af80e7092a25b40eb891105de18642d08e8f09a625a2104c4d7099e247a0ecc20903b2187c07386d70c761ecc3d887bd0e2a429c39386f30aca3a44116892c8acb3ed468585c30aca255a379c0e703b21b5c30f863b0f661e0c379871105da1694845843b099e207c4e9471192aa45d472946f383b2082436b861f0c761ecc38a894f1d2225e236bc1d9104a1ecc38a8dfc886f18dc2b789ba8413076430f80e7092a184421b86d70de6458431d87b3247e08240e187111322422a388c5a50b462532104c61f0c761ecc8b084950c221c441048bb50cda1f6e8898f3d06b6357c75447118c3e18ec3d9923f22c21254308914106ae1c442d2908b099a116c687810d0856264488990bc8e23187c31d87b322c218444878bb5129a0e5c4a946f38dae076430f8949122a305c2d28e09131d1b5e21b80e70da3125458e443783b2187c0738495086e18ec3d987830e2a1b4421486d70de61c4419c881f22f91bce8b0861f1652265484546d7892a4472368c1d90c3e039c368873d0dae1f6c10446d781ce076421b86d10e7a187c36b84950de616948458995226e18141cb49958c7648fc3d98611132325ac5da84d3135d25ae48f8ecb12311bce48789550b42435484546d181ce178e24a81d78c6e075a21bcf6f1325095e53a84d3190907660e886f303b2187c073896b132218ec3d887bd214e1c9c21b82ef04ae167c2f1425785de187c31d87b304ae110c74744378c3e18ec3d986111246246c28c8d8f086e1b44847499183b21bcc30f898d1326168448a84d7233d25ae49089db0b422644177908b09ae26fa379c6f309ba187c07384950c761ec4853911f0cea2f6a3edc7db118335744e547db8b423a3c269899f0936271a379c1d103b2187c4c886d793b6168449082ef1d1e134c4e8466d935a126c4cc4209923a126c48b41d983b218dc0d982f91c19076630f81d11eae276a0ebc4e5026244ca073c0e712de039c30f86390f7a1c9c4ca894103ae08b44ac41d781ce26544a0861f0c721ecc38a81d7124a26143ed815713ad075e10d861f0c721ef439387b10e1a1ecc38a8169130a0b9c14387db20223c7c77781d9060e23040eb820904d61bca2f1c675076114b618e8f4481cf039c4af892b0c7e1ecc3de86fb0e4e178c4a282ed0b4a09a41858e950a5a24440ba822e8bc7039c4af863705ae14b448882ef0bc607444b645e38b7218fc3d987830b42207c74a8339099a396c8c6896a8a5b039c31b8fa1156625b2068c0d100310c767af8183069e19b2089c881108a0612073c61f0c721ef439387b1214e039c18e81130bc614b417786750b6a0ec2296c1d10c3e18e43de87270f661c5429689ed1d2227ba2f1c11301ce07442f1861f0c720bbc3de8727127631ac4a945e3863a044c07381d10c3e18e43de8727127614b6116890e8227039c18e81d10c3e18e43dc87910a5a044c39e8949131a169479341138c6e0b5c07389910b6a044a296c9f1066e158c520433783ba1b5a18ec0e70c6e00642b780e78c3e467431c87b30e2a039c8be8b0a81cf039c31b919d05ae0c7433a8a3f066e133426f908b0b4626ca19bc5b90cc60be46c1431da33a276a089c4dd1a9a46348cb8d8a81cf46748d180e70c3e18e43d9871522f9039e31b82d701ce463c8d281b281cf468c073863705ae072c0e78acd063a139c089852c863b467431b91a301ce2b340e781cb05ae0c74150860d0c020a4c7818cff0c16180430690011b5a) (ReplayFast.packedGroup 6 0x3d4005817d06310486090814b069615b409080b702960d2c16a80570ace070c25b836106ce3f2c67e8f3500660cb429d8bef11c9070e20e82d5030604c40e182a11ed6181c698434b816e12ec25e81310f4e0064028834b088b04c4272817f0cee39dc6ad84b503a90d2e09884e502fe00643988f6b229a3fda0a5c121016e0d2c0a5441d89ca139c1b0434b8cee0b54325856d0bf6180479a82a102620d820a5c1210cee02dc0a58019069604c420e845c869702dc00c81210cee26ec1b086cd2229052e09080b709ca139c00c83608243048433b814b016e0d2c16a85671ebe12dc7e58cfd17de11ec0cf91790ec10d2e33b80b7097600640c181311ee63b242ff86050c1230c433183af16d9048633b834b029602dc7af8d39153a1b3433185e11a6e3f140ef84450ace44a43818120888b077c4b0815c869702dc16782d500320a120a5c0b709ca138425b814b016e05de2b680188297052c05b84e509c22a7433b817722560a84300864b10bd05de0a580b709ce139426686610cee046c093812d0636212c2ef8371128a077c222414b83be0b5416780b709ca139c34340b7880e19dc0bb8eb905aa02dc14f834b0296125469084dd08ea118c20ec6050856015c1a7ce7706c90d2e0e6854703a60d3a0a5c17705320a7c33b8eb905aa0b3c05b8575083a015c227837d0296072c13e8d37214613fc238834b209246cc4718f1488e33b7c03991912296371a0a5c0b702ee0b3c16a8eb9083a015c2ba867719f63dac1d7837102960dac1e28e7703ca1acc35b81650d9e1714357824b031e1b1436485fb07f2158423885df23361afa227c5750cb6138c22787531ed510760bb82d5059e057405b8177053e0b5433b8eb9059e19042308ec90c0a39dc33b837d083a25ac4f38613120227ac4b8898713b2249c28c8b7b10a925ae59486110c3218e43d9923f12de2a3c4b589911da925be50a8ea5142119060bb82d5016e1374320496794222a3a46dc5d11b291d4e2ac8b388c8312f40ef447795622a5455c89f309b211b61788a8e88a713645ab44499c920e0c726434fa14633520bbc40702ed0a4623b88da82ef05dc05b867706fa112402b845908a6403c15081790c020a4c14890370c963f0c1a79096889302dc0bb84490c9a16b46a684bd1a4211b2224c0b702ee193433b8e770b5a35342b6884b182a112432581df10ba43a45d18966889316b43268e7706fa190422484550542182c6068ae3039240841dd447984b21d4c23c4967929626646fa8916857f25bc70e4177909602dc0bb84dd0cf20afc4b38be389ba144a4b3c4571aba0a843038d1c857f05dc33c82bf1b0a02dc26e89671a9217fc30286090c96353433c8d1d16db176c8ac496782ee02dc15f84af159a057426e85b5231911366fb8c1708990afe05b81770cf2212c807885d057e115c29285471ed514962db8966857f02dc807812b051e05dc26e8679057e34742b185fb062a149215fc177109619e405b8b6d1a9217fc5f182be96db02dc0bb84af1096258682d8b6d0ae90c568938acb062924064e784ef13b121768ef831a889b24046fc4177889a12f469086cd02ee151c33b8d1d10961334669852088db13ec0ef896082ef02dc33b844d097a34843668e77109630540bb805706c905de2268575109602dc25e817702660ebc5b68284889b19dc42580b7089a192c2b685fb0c0230541d482a102660d94056837121d20f040ef8ba308d91136425856d016e35743208d6f09f62e8c371844d0ada305437183a907820754027821708db11b42ef891088db21747668c20889b007c0de844d08d935be2b68acd1abb015c22b846c97b740dc5ed4d219e0a27820bbc17708bd02de20380b71a420b5425d8d5d0b8217442ba854703be34f44d44d5d816e35742d682fe9abb02dc69082d50bbe364c6a584790ae9348633b85ad10960c6c2ef8d210542364c30585969a431c640298b5303a9330e1b8894496d334f44a148dba0aa236c721496f9fbe0e2c7f14121953a0482092ce59024a39824b0cba320c125162cb859901160dba488c2d50ce60c6a42fccd302b91cde39b8d6f06311a9e02a8366816f101c05b4687937626a44d1899b13322da4679453383be0f92222c445134d11fe2a381de888b268c4ce899b088a2662220c9a313362664715899e880725c44b7891108fe25121f2c931134a26a44ba869112c102de20180b705aa12ec80786a7080602dc16a84bb13761a1c33b83e51b9a1b3480784410aea34742668532905703ec42f43e58cee0c64366900f03a2072c33b815d04b60f940ef4687816e0b5425d89bb0d9a100c807827d0bc233c426684bb0d0e1a9e02b81d305091a1e6e684bb137614ce0ef8521934e245c4a589a908ff0bc441544419b9a12ec2b1828583be057205bc403054218041428607201e19dc18b86a70636477c6ae884b0bc233c42668441016e348428540b78542181c33b831b0bc233c41cb85df062e0994807884b0606125425d85050ada11b48778dc514f200846618bc508fe2b3405b4441896e2a743258533124e24944898ed3121d100e33b811b053e014c14e90c3109635e41328dcd0ada12ec4dd86cd03be34744d3899d1336252c4d48975099a11020c8c053037a183c6e0852103a902de05b8fbb1f7203a41fb8686816f039420180b70322))) (q (q (ReplayFast.packedGroup 6 0x195c42e865b0bf619643268605182a112482d853b07823f246ae83f28697196c32c864d00e6435c6c5414b815a02dc0a586730c5a1c2c1a5900f20ae0a3c38c8c8d14b230dc52082c88697052c056884b122202dc316856d0ce61c2c222414b829602b405b834b201e415c1f286771dc639dc1b543e5816e0d2c82b900f029602b431a828f07ca10a409581bd0322444c0ea4449851e35e21aec35d04450d2e0568677063602b41a580b70cee12fc18b8f311ab10d2e7f8814b815a02dc33b814b0c5a1c2c2b3834b051e45dc52c843111e10d2e0a580ad016e18b42b686770e160d2c13e84459af201ec3068439880629e43b7440384fa19dc18790ca869724440a5c0ad016e08f413e814b201e415c147863506960f9625f8a591d2e32321b5c4bf0f910d2e31a828f0852214c0de8708860318c41b58560829708f40a584e90601052e11e8677015a052c06a8d59062d052e11e80ad016e10a4140827d00f609e433b80d902960a84300830e829702b433b814b062d0a161e78284829708f413e8279050201ec0a580d886031784678414b815a09f405b84290cee0c3c798863108aa052a11ec677015a0c6a0a5cd1d0ae902ee1e78998815b02dc16782d51d7202b405d814b060208f2188c189031617148ad86ae8603006442d8c8102ba13e427b8b3b2196435c1ba91b2847b052c05d80ad05aa02dc0fa84bf0c0a09fc16a8019088907d688e8f090d99052e05d80ad05aa0b3c05b814b1b1200640ae83611675052e302864d0bf6065c039830d0bf6196430282ff04c61b0c0fa40bb815a02ec090c4e71f6102ee05682d500320484056814b083a0d8405d81310479052e09080ad1d7202dc0a58187869638120a5c0b7015a061c16a814a824302b409082d5003104860568121083a0d840988eb9059e19dc69b818510b62aea090c2cf015a048416a80b7030e12fc8928fd51d7206cc42d881119f645320c3c4290dcd02b6056830d0172061a0fbcccd00623f220cbcf0300620f020c3c0ad06223ae416a82cf016e0a640c381d3039a151c20181971cee40c425f8532832f02b416a80b71d720a640c381cd03a6100c2a381d1059e0c341328301092a05c4227819714a2286c47a8a54832f065c31f89a8832f1ecc3dc86fb0dd607dc1f2819705e2023c84243e5963607745724301815a02dc75c83010a160d2e27c84f721950c0614f80b7030e151c68980ad0a8a13a405d4187815a0b3c65b831105aa02dc2ba827d0bbe33ec0c38e77072e12fc180418784fa0c347b5818686030c043048d46860318c466642fb96162b82142c44f16ca2e746118691183d061e0b8815c81ef015c6d640ad859e061c0e981d1015a195c18c8bc1069502b60c380ad05aa02dc75c829903a6073420186771a3a0b3c381829f1a3240c478485471bae15140e8852f06060c6417f82630d86077c07b80a507d6369426d848a81ef1b0c1e280f711220f842bb90b111060a1401e82fb156a227c56d42fb9e5a3f4480290390d323e92142ce371c4e399c7378e191cd2091c64941879d720b5416780b70aea19dc0c386bf0c0a18c418c914b241e098c1ba81f5a43a124a0c3c2d5015a0e5c33b8e77097e16dc3318575053202dc18c82ff050a1b0c218916d091505c60b88449070e0e448384171a0d2391c1c59066815b02dc75c829903ea074c0e681d1015a0d2c20182cf02e219e418c829f05aa15140c387cf05fd065e63d8b64830f15142a3853f228e19e418185d301ee303417f80d909b617040c3819707c906c63268523036107d614f80b702e23b641b082991d720b54167857503ea072c0e785b905fe15540d88b3b02b907d616a82cf02ba37740b8830105aa19e418c8cfb22da125405b829905f60a7c76c8361059e451c181914d11da001421c848303ea243c4918dc50dfe244a241c44d1bda192a21cc43913fa27dc4ff85eb13f10c0616a8575016e0a640b88eb90906072c0e790d10601120e0b8867906323ae46ee85130a1603dc330837505fd11c60e684038a3a06c21a5c6571e150c0659c855503610a16330865b0ab20bfa0b8c2d502e20a1425f8f090d9a19dc2748d1c850b05c40e881d30a8a151c29f81cd050a0a7c14c8eb905aa0b3c05b80171a26197c32d84cd092a1cdc897852105fe23b42e0868d060227a40ee840286032b845978adf161636620b8c29f05aa0b3c1818677063205c425f8f090d9a0c042748d3686030d848a38cfb1bba366c48d4171816e0b542ba8631050a0a6475c82cf02e21cc47b5870f08e235a20b8c0b708520b5433b8575053e0a6423086610cb615642f240059b7e33d41c38171000a0d2c0b68ee8850b0a14326829905aa02dc17d85af09d233c20d8ccad036200d217dc64d0aea18c43e185230cee174c17d42858c9a02dc2148299050a147c30781d103a602b42d781cd059e070c381829f05aa151c33b85d31a26120c42783bb006205941804641920a3c6c1c38f20860319dc18183190e0a165c2e085d50602061c1f2c3e5089a23b4325864116d1192e63588e108c6037c671803f105519060fa8e1108eb0e441c5902888c723ec6f2444f952a11dc2d58ab086973bd41c38ef6850b02dc14c81c305aa15d20e1c64d0a4644ba090c2d5024105f60188366829712fc090c2cf050902de09080b7108a36f41bd8881003a) (ReplayFast.packedGroup 6 0x20943d887bd214e1c9c69e85c10f96178c2b483b10bca2fd4555826511e9178e3de87270f62429c3d987590ca2039c32685b31a9a19d41d88bdf120a2fac19f85e28f97194433a912d16bd1b5e0c3805901ce065c51b8a8f099a15321f2ca6120162ec20c3c18700b237ac03d85691369061e4c885a9129a016602c80e70c9a19d42d681871a6e353426685a70bd6186431d87b30f0614e41a0867c830f016407385ad0c9a353402c85a71bd6061c2b48ba7214a0ab20c3c5a71bd6039c2bb88250f661e0c29c8341067a1b5c1f288b120a222cc74687ca80b3282430f807b0b4e37ac02c863b0a321ecc3c185390682282c77c85eb142a072c77181cf030e15a46414a0b9bd601ec32685ad0a9a15a46a684cd14da17ac1758bba941301ec2b486191412169c02c8deb0a322e22504c6190c9a16b46a685a71bd618ec5bb87b314030d0472549ff945e2a3a4d5c4ef1355253e30e894e920b2fac24e8bde90fb148c84447cb8c221f2c86681a3034a24148f18249081221f24feca1f05d62d6a1b5d15506d50cd6206833493ef10ac82e46898d1241222adc6330ab517c617385f093e703b48e449ed84fa361a420cb1d1081063e0c78b54935710942614995895a144a4c8cebf167117ae2f58e8e92df0d0429c496b95d61a4457c4197a2e6065c8b3496199924614587491b8b562a3a488c0d722711ba630486030dd104be272812f0309241630886191b7112664d58499135923ee0ab82e087b313641ec46e78c6a183c24782b500e502ae05588910dcd23c624e832491d7169c2d48ae691cb169c2d48a9691b716b446d48e397a62d32470cebf0b2d227e8888bac913715a403d445186fa1144441c64d20f521be686807a863b04c4272831d0f91217e19782bc90ab2d2c2d08b46907736344ee482b840e15d41ce83f29033081c0ff82408abb157480a481393b20e9c4dc481198ca328c1d38cae84530bb411487e39e9208b23e7d0e51d310af60de82bc85b31db48b8876705b23c32058c13109ca02c43e4ccfb0ef306143bc80c10f6f44fc0bf4779809e02a23b7c04f18911d8663e8cf318bd159630f85648b0b2dd46798b70889742a403d42d985b21612058c07b0262139458e84a301610c7618e8b1d18760a64225475d9b863eb23a9ca1905d2280239bc1dd17951c6630587788e2315bc03d470986823d5237ec1cf03962f6a26bc9ed09a6135c56346e791d61792361ccfb198502c60e681d3002e428c1ab80b084f3061413c817e88eb384423a8c248d83128c214908d08bd1a66304852906ca1182343cdb50fd1191e2cb85990a520eea30dc6470c362e9a323c6111b7618e453786470f6648fc388464b814a03cc24146318e7a3a5210ec21d0b2d17b62d48a08861f04ac0998035065e0c3a2f5c5ef02a916be28b85508a8b151426b84d3166109e602882788a8b282c2678a0c8a6732642678c7c8a43169c32a451d9d0243145cc85a7172113a62d385a9164d136e2d385a91299120e44883ec88e3104462a423d8b4e16a45814191832208f458844498c2643f211ec1910479111647088190722204a221c5b708730d44813440386921d120a5c03302950f9652490b3149d0dae4cd8b011345069e24a81a71a410c3e099875c850b133c26b8a7284f3061405480c1227d09d64cb82e7130d052e294814a849f460c8c0424d849a0e241ca8e62849b39b41c69090847b0bbc50b42098412169c2d48b2084132cd42d58c4483eb2bc463c84d314e107660ec899483933bcc37e886e832f16a48b4419185e20bb45224187a14645220bbc64d113505563098d96829716b47288594825b082422140b786520cca056c2f105d2244a03dc407016e02b40a58187016e01ec0a580ad205e415c0bb812d1222364c35b808104fa177c0aa856d182a36b437286b30a761b24127805f0fc602cc3588b3b239105de0a58177015a01ec4259057040219dc0a5807b201e049c05b8635051e415c05681971bf60ebc0c8847d0591065e05b807b0c6a19dc0a5900f024e0a3c82b80ad03aa06442ba8ea30bbe0c6a03dc14b016e01ec05681879d4e061c7e5407b816e052c03d8607015a0a84098812d1d5a17ec30280b708722442096c4bf03e901ee056884b00f502ee0e581cf200101ee0a58177047a052c056807b054209340968dad016e19dc2f090c7159a05746fd849504e901ee056814b00f60a7460a9037009e19dc05b90ef0c1a09e430081c90c16177c2f090c70b2e065c56680ba84eb30bc6138c351c56306a126c14b015a3d120a5c0ad1096052c0568275049a02da0a5c0ad109602b413a85fb0c0a052c33c80b710ba2fec18b830f22f109d60a58679015a0c6c142814b0cf202b405b831705ea0dac31a828f20ae403c8bb8c8d14b200a41648acb0a3a399422484f704e90a160a58679015a0c6c0a586790806074c05b80ad04fa01ec18b8397088a11c46ac80ad0542074c05b814b04fa0f9409a80311d8223ac08f80d507762b341424445815a09f405b814b00f642ec33c83170c020c3c6ac440384fa052c05b80ad00f60f9433c83171af218343008a7908050f9633c836b89422f8a0a5c0ad05b6052a126c65710ba2fec32682170d6e195c42e86b106d6151c2f6909d02da196c32c864d0d8201042ef86c907e61b941e9883b14c6171c12687b686d7)) (q (ReplayFast.packedGroup 6 0xa4063912118550c8680a8acb0bc90c76326821f0f850c2631a828f039644ac6c18a5906420c0689382c885ff128c21480530806203487c8d1685bb049c15542a58b721a641be85dd1d6a165483e80168507034c06a85d884b31834199425396d640920d5c02f04a60164073863700c60edc04581aa84a7016401780e70b62193429790c702f2177436141ab85ae02ea0bcc4e7013e332a08ac4e7013e3312058c3b7006902be2d884e707e21aa41db80ba80b301ec31b802f02d219dc02c84e108963e7c1be86191c0a3bfc31c87b30f0602bc74c8258815f01ec1c08303078a16dc1cb8cb1040e1b2435880b3062206ac7b1841a80b319dc03d802f0c6e016424a80af03061394098810508ba1c1c0588605047d02be02c807b005e02bc4d885a71bd615a44ee40af892a19dc03d863709ce16dc0bb8fb1219234fc1298d3d03ee170403985e50ad207c464880ae80b319dc03d802f00b2397c272813106fa186431c87b30f063a640828179026213940c185391ea6045419c86051d920c72082c6770b6e0d44211405980f618dc017852f020a15a430c86390f661e0c14180590b4e310c30982a509221592152cc5717561a4455e42839aae1d820bcc5a718c1041633b807b09ce16dc0bb8fb1219234fc0bc885b17661b3416d84b902b215a41cc8cfb182a04148ae83b50a9e348a12cc52f1b8907be1db83470a523c920e2c3511eed05661cc8856820b19dc2db8a79061a02342f24069a4ca0a940bf40598c321612017c05900d2039c3268397005e15242918d4b03fa01a408281c51479041641287bd0e4e1ec485387b30e2a186403480e70aee04143348159223e0c1c8508309031a102407582490b9e1c7c44c889702a5056641287b30e2a2df450f88fb16b5041603480e700b22d840828b96805f00bc30c863b0f621c3403480e70c9a01641cb8159038b0bbc1738a2a827b0b5c37e402f8c3218ec3de87270f621c3485387b30e2a01a4073864d00b200bc1cb821b05fe0e040ac813d1a160c1c18485c1038a447c0c680eb1a160924204861901ce15dc17c81ef1042173c38f88fd02a507be0758d0b0492447c1418aa5112e22640ee89f31fdd04f61c0861901ce19341cb8b830c761ef439387b1214e0be433485cb0b9a0c1c6ef830901d62df450f8885110e2d6c27789f302ae04f47c986f51eb1056603480e70c9a01641cb895f181601a41f2402f805e15a4034873d02b2186431d87bd0e4e1ec438687b30e2a01a4073857703de09641838309060203ac5a48af70507428478f8ff910c509660ac82dd15d107be30c863b0f6601a488b883d12910566034805902b2039a017c06901ce016417f8d4b03fa096401781ef22c201a407385230a9201a4073857700b220943d987b10f7a429c3938283060e041488f8d0b04920c24204818d0b9e03ac38f830110ce21a40a9430180de09a44b1428392ae20f457441ef80d21cf40349117104a2a3c3d985a90e2a2ba48628aee805f352c29185d10b621a8c26f8675181a17941088283003e00bc23d8301019d07160f78db1038a35d21f2cb971ff22ab217fc52f0c6e15d216ec6190c761ecc3c18741170504e61a881388427137c4ca41878b8216020acc4df0a9904e633c90b9117501a64c882dd104a1ecc38a86130a5e01ec0348159030e04e48058b5710a9061e41287b90f220f945528a150ea60cdc0c3415980b20b74034807b0b6e20943d986190c2619940ac82eb04263d7474e82fe876334342a242ff9eae343463b42138b4216a43898b4482b320943dc879107ca28541788a930ea60cdc2b48afa80d30b7441287b30e2a186426d806902721f0450741399936254c09c895680d3186416e84db00b201ec1c085b7104a1ecc3c183c50c6e14bc26f866500d213fc3678d3d0b820bfc2b4882b04260ec439f85c50d661b246e591cd02b20ff439044db9eae28c21f2c8250f6618641f284d3107a2a3c2d08afc87cb3d5c5e642dd80f601641d282dd104a1ee43c8856907ca2ce42e084db05d62a944fe8d0717a1136e30c8a850a2e41942a843e585ba016403d8569074a20941f282f112a50f963d98783141e1d0454243b1941a1d0453e42dd85ba193441287b300b23ec4266883d1322254a16ec3a500b1041641287b30e2a34f486285c103fa35d202cc4db07ca039c2d9852f00b20ec430c88250f661ec438a90a7020a43042fa887f03fa289416e889f0bd5041641287bd0e4e1ecc38a852f07620f9407384db1a7a17046ef84090aee016432881050a9243b40fe851d1cfe0c1c0c680eb0492173c38f88c51186054a082c651104a1ec438687b90f221bac29783b107ca34f46ef840900b2231455f8a5d16e2317c5f8909b03ba17346768fed04d639cc15481a3020a383a1f2c5e30ca237ac329852f00f60ec430988250f6615a41f245e38a5e01642f185eb099a1f7c3e545e380f615a429780590762136c41289330f721e442cf827d0cee2dc462f85171bc23cba26dc52f076201642f186d7146e136c2f58e25104a1ef44058b268f97296c54346d78a5e226c1d88059032e37ac62f45e393ea388454b88e508d90ec602c83b122c6169c4f885ea8763016403d85690b4e37ac54290091305061e2b48a1280b31b5c0c380e70c9a016433a8d37099a0ec45128a8e8763194407385b30cea) (q (ReplayFast.packedGroup 6 0x3dea169c8ad1ef507868278f3e81a30fe407484130e9e473c90191ae80cb078406884db00ca12ac2b3856d0d9214cc2be86f70e4a1d02032c4ab00ca20943de872703c2136c06886f70d91078663985b703c21c442be41e1899a0784032867305aa354c88282da83c3133430c8f570fbe31fa068ca6b0d8631cc59980d1059e44ac82b81cb05b903463618a6b18e62ccc06881e100ca01642be41e1966631cc3618a6b099a349c05186cd00e609f40f08573199e0b4c1a58d108d9b09f48c846c398e61b0c0328b3314d6194c26d86c90d9720943d987bd0e2a1c9c89a830704ca054474187f48d871b0c59946c996ce2eda361c4cd1a62073c35986b785f202e42b984068d67181c2fd82d10d63114416d46a980e62e8489e82da86230c4435845719a3644fa068c0d10ae201ea351c4e502623b22343c64d0b66340a189c2cf037634cc12d83128cd3002c6a540bf85a218bc03d86690ad602fa334c8b900f519160cb89668c8318442b78825162645fa31cd2031cad182e2a383608bfb182430581188bc7020465c45d786ea02143d2434b80420d2c05c85d580f60be21a5c88100ea03148a5834a8ba701ec0734583895e210208fc2d1023d148e168801a8a3b13842a643ef8b46318a195ca07151d0ca603d82d684df38e481d9041203609bc7ed42a5987a170c61f4107820e0cbc6e042958cba0caa13cd0f90915085e1768e1a80c7085c128863300c5098e2728f791e5610b413c40638262018c272852f0f9204c410b8251201e0a3c817818300c6072c28e81cf21460ce47bc849504c6183c28a829484c713943018edf00e62a7c867826305f909fe2ee910a84a30164073406380c61824301827f030635ec6ad8250852b42fc31f42518a5e0ee2031c25104fe085c29781ab052a0ca4152806303a90ca6128880703550a9613f82a50ad236f416d82b301710a9629785610bd2175c2ef8bc50fea305214ac033052a07a41528bc5063b175c2b042a5896a13942db83ef1e3a220490d82da84a306ac2db8eab09ca3ac485181e90c0a431c2ee90d2842f085c18e86330a460ca42e888db0a46193475a812f1725085e02c852f0c6e06ac291856906520b5c09884e50a5a073c15241798d963674768400b8016085c2db81790ade0dc210bc2170b5a09441b88053003a06ec1088d930ef2097440742518ade002e128801906e2013c12882170b0600641b880530aea305429187c300f60eec349800b0ba5160e10b85ad0b0605e41b845838032094612880c31b21094603d866f0376094410882170baa41d22b2c20318b61be42c144c38c2a37c2220c35718750f5630985ab0f061bec3b38b0507aa08ba219c2f900e5061e33a84df0b6e061c2f24405895a0582198c95b0406261a07ccd610e621c3c07c423f809e08fc0ea42f787ee0f1c3da4299a332462c2398405228a1f9a114c2690451006e03d82d70ace01ec00d840705f202e200dc29900360a7c67f401b8532031c03d80c905ee1a1c03d82d70c9201ec16b856d00f60b5c14c801b1b7a10cc19888008867031c06482f70052006c09a8686853301ec16b84c30cde0a7c2b28f35053235cc27287c88533159414c84c300f60b5c2208645086612da220c07b05ae159479a84c306c2101c0ef807b05ae15942618f350532190c2198a9d088110ce7ff81b30b5a33ec60a84330579159603d82d70c920a6403d82d7098615941d485e3053e15942038d810bf9159614c84c300f60b5c2b280570c8615fa2b2c4070aca17f60ef89a08acb101c0ef807b09860e5c2b245e38e621c3c3218d6886630a6c09981df07520cc22b2cb8f1346266c4d28497133114ee27090788a3b139476445118ce242da0bec01d02f913d626f8176898701ec2b682d689833f7c2028fe686bb022c044886506ba242a228d0df00921e3c16242f395be2b8428d82f28847295458f83f584d21df21f2c62f017d0c562fe86e8824b39ac092838b072241fa17fc63509810bd655386930a050bce5678ac515ae26ac57042e3852e108a0f5c51b098506e60dc81ea84c7098c2b042c983720c82140c6330a39092e33b8569062902ce171884b05ea01ec1478635058a0bcc16481430cee4414807905703aa0dc460a81bf227e02cc288824b07820a0429d831a85030a3c80f83a0849719dc2d6831b043b0a0410e40b380f619dc1c083c509ce16dc884866301b21adc36786b30d920fd402f824b0d6202cc188918685c70a3c31a82c902860b1433b9105201e01ec82b8a5908a2128c214869d05fe212c1dc90e3006615920f3c62f03ce19c43e641e78196031c0f385010fd9079e01581e70c5e0f920f3c2e3201d02fe14781e72256072c05f44ab9592133c56842e3851e18bc339807b095615ac05f41e7851e33ec17191271b4e0b1c069c0d3029102fe0f380bf09ea0b8a0f3c2c7058a079c82745c58fa60dea17ac2f5028a0b0a23ec933068224d21e4c47d0791130614b84c088c71904231431785ea0c5a24bc61309aa1c2222fccc706ca117a20fc41f092e1e222c2c4e307d116064f889b08acb3f245d04551921a134c49c454f89ce1f7a056c0ad1abe243a28ecde9020e0b8a26dc7fd17f902be1a380ae89231cac1a1445d8c9a21f2211c4311cf9100e0448085048104be04e812e87fb13847e58cfd0472485c0c043e5851e) (ReplayFast.packedGroup 6 0x2a41c08169007205b4759403981da00e472b869723da024c6be83c5068905b60b48e1d02b63f947f1817b1ef6062483786df1fbe068409fc465057501067f180a9000e01040b4816d1e7e1e7c70e8fa7070204fc466416d82b63f94234813709d605b2020c15b1fca13ac20d8fdd00aa010486e8f3f08d205b624589c880e301040c9816d1241000e3d7818d01da1d3c3a8800324061b7c72b8071035a3acc1338485a3be3f5a20dcfa70672056c054800708363cfc3cf83a08837106c16e8e1c88373f8c07680a9070243ec34d869f0dbe1d543d6816907ba106a22ac007001a3fa41d5c3751fb5056e7f1800702b60d2a10ace87064d056e0ad8fa7075608521eec007078a0f4c2af8eb2842b3f7487d869f0eaa03b40548381000e0854759855f078a106a10ad0fb0d3e1d540768381042a3f7a1d5c15b1fba43ec34d86df1f4e03b40b488c71d6605ec7bd81890351056e1cc80a881b70e647ee40a98082001c0548fdd02b63a8470e84b708ca036c7f1415b9fca0104784815b0cde37ea0adcfe500822a72054c15b008202a454e8fe4815302a40adc1071c3a3f8c7ef838b134102a62328fdf1fca02a470e815b078a3f8c1d58fa6877b437479f43ab87f20e34826874f239e480c1bb80092311056e7ef838d0082001c705832d1fc2056c7cb8eb30e7232fc0bd86df1f4e05a47bd818920de3f8a054c055000e01d2020cfdf01523f947f18389134201040548fe51fbe0aec4e443439cae1a7c3aa834308ce3f9c7d3904d079640b47f043439cae0d0c34d4041870202a47f28fe3086a001c2328fdf0082358c31e83aa808302a47ef869d08ca0e047f28fe3086a001c2af8eb300823f741ce83ab9c3a06841a1c769093d0106193804107a6124215dc46708d63f9c6828f3e81533f8c21a800708ae3f7415d80a9078a0d0c1a5c7c51c390d0e0f0834285773f8c1a583c505750d2e7f184571fba078421a80071d4238741a1c03d21f61a5c39683431fbd07861c18fde815302a422b8fdd1fc6001c25189ad07a63acc098855e8153115c7ee8fe3086a119405483811fbe0c7c15d82dd1c3a00f40f090fa85bb001c3e242bb88ae3f7400383d31d6601342af8fa702d205ec7bd82bb21be387215dc18901da15ec87d40a99fbe115c7ee84551fc60e0c05441e191be1a5a054c0071aa2266425e83d31d66013469880a8838f464c7f3415b871a056c72b40f38c7a3872078c0e319ee024a061c00721bd016e1e986aa8047001c66088b51fba3dec77e816b24d2008c1c08fe3098203b40a782071d65008e1bd800783c23acc0788e1d01e63f5c0118fe71f4e3f8c1a5805b1fa608d4003405b80b602042c84007800e030c0e38210829f0f4c67b867e827f46ec37040238046033a083c39b1089026e0c58fdb029e3cfa011cfe308ca008c7ee809b1c3a036e87d869523160c9c7ef409b9fbe008c7ee80f11d6601047f183d308ca0c9c39a91ed01b5008e7f1809b1fca22d470e80231f4d026e7ed8495000e1804306848f000e180430682bb0222333204cc6f51e7d008e09f8fde800f3f8c00383f91fbd001e04c8fe5013638747f18cd105ba11940118fdd1f4e026c70e80071fc602f46a8803b1dfa3f7c39d8f3f090e121408342dd819e001a011c1e100463aca0f0c1e11f4d09161fb8fe083c3026c70e8039000e0d2c7f191890d2e47b40f08fdd075609120f0c09b1c3a00e41a591890d2e47b47f180c107a619fc43b82dc81373f7c0788eb301323f940038fe301363f741d58fe307f23e9c0788eb301323f941a580c1209a1d3c3a691cf23da21dc77e80db00120ddc232846b03c1036e0788eb3048a3e9a04dcfa701e23acc1a58fe301b60f4c020904d0e9e1d348e7872f23da3ea41a18f7501263cfc21a8efd02d20f7204cd0ff01363f7c0038eb31c3a3f8c1fc834b01b602643a782151fba104c1d5c3c507960d168568fe0848b036c060887705ba024a10ac3f907a6105204dc34b01b603c470e80231fba014410a806d00763bf41cc84570c16026c6e642159fc63f7c1fc834b01b61a0209fc46509021cec79f40f588ca3e5a011c0f11c3a3f7c1a580db007a01b434f87551fc60fe41a58532800f3f9c7ef80071d663e9c03e80611fc60d2c4f980231fc60fec1a586731c3a03d47eb82451fa615f43a7874d239e35042f48fe106460f2c7cb868b08e63dec8ad8f3e80473fa40118fd701ea38747d3834b1fc61ebc3a78099869618e2011c07d00c23f8c1a5824913e63e9a003cfdf00c23f9c1a58fe301e63f5c7d382151fc2020c0038fe9049227ca003cfe106463e9c0798fd701e238740308fe31fce0fec1a580db0b82008c7ee83bd078a0264209874d1a823f6c1d58006804700f417b83c70e9e1d34011872f1a8209141a287cf027d0ef67f080831f4e03cc7eb80611fc60d2c1de8fd30b2309144f943bd846a002c3ab42159fc60fec1a580db08323e9c0788e1d1fc60d2c06d800301e63f5c0628249048a3fa47e98591042a0ef401987c6842b03cc7eb82451fa609247f4809b042919ce7f183fb0696036c340867282db05b47bd46738696395a003d0b11ef5000e02d874f0e96480c003800300d915f61a58fe30a67036c20c44db87123f7a16ec2dd1df912ae0b991651e250d2e1c08fe3057e3f7c1c18b371fb90b760b4816d1a86))))) (q (q (q (ReplayFast.packedGroup 6 0x36c020cfdd001e000c7f08fdf07fe002477e8fe301da0f1c00a84131c3a1d348f688770071004e7ef80031fc2002477e846509023e5c0618f3e801f0e647ee80031fc23f8c00a839f1c39000e0048efd1f4e000c0098eb280073f7c7d38fe300123bf406f8fdd00063dec03f80fd031205ac00780450082022c003824301520362007c3f900c203b402185c88007011402080031fc6037c7ee838307f23e9c07683e307c2009c04580071aa2066406c82430cc6141c106846509023cfc0c5800e808b000c7f180df1fba0e0c1fc8fa701da0f140048efd1fce01140c681a9082605ac3a78f7b239e0154193404180063f8c06f8fdd07060fe47d380ed078a002477e840b1fce01140c681a9082605a40b5874b1ef60a6404c40039f4e037c7ee8fe301da0104205800280833f8c7d380df1fba009c0048efd014e010423284811fbe3cfc1fc83830d06030e87b8f128083029c01380411c3a322c06185070a0a098479140c3814e13f4054c19f1fb501067f180df1fba43ec34d86df014e3e9c07680410a05029e7d38fe301da037c7ee80039fce063402281a902d2105c70e8391000501167ef86d9008a037c7ee86dd240643ec70e91cf1fce3e9c0138009064e015414c802380463cfa022c0df03c23f7201fc3c50465009e0688eb3007e01140718fe71fca002477e80071fbe119c01380a7078a0f7c7f18fdd064e1cac7ba402781c63f9c7f28fdf00123bf40138f7b01fa034475981690152030c7ee403f81c600fc7f340e381c6034475983df1fba3f8c1e28fe500123bf47ef8f750e5e1d3c8268fa681c7102c7b880df1fba03447598007014e05a47d380091dfa3f940138f7b01fa06243508fe281bf03440618eb2804f00240138fe70332037c0b48e8a81bf3f8c7f280d11d66009c7f3840b111e3f740048efd087a010c8ad8f3f1e023e9a06ec72f0e9e4132013cfe31fca009c7d3818d01da06a4370875509b61eba013c0d11d663f8c01f8fe507f6002477e8169082e0f141ef8fdd071e0374209874f235a009c04c40dd9fc60344759816901de1212068c0091dfa004c7d3405b80123bf4009c173002500fe7f280091dfa387401d91cb1fc5004e7f180e300123bf401f80d11fca03747ee838f087a19fc02d86a50026048a06ec0d100123bf401f8fe31fbe0fe47f2800719a203ca068cfdf1fc6002477e803f07f203447ee83d3070603c2068c0d101b7001c1cd807881a33f8c0048efd007e38744638fdd057e395c038869f078a0f2c3aa8fe101a242b47f340d18f5e3e9a061c00707be32fc045832d01762aea054c8bd1e2e2f0a02ac46508e6065479f404180123bf40ce81991e7e3e9c7bd816b0f5900e64408eb2802b43ec67582f680133f7c02a8fdd01523f9401c8009070a005421a84dd08b604340208f3f08d642643b29199053236841698fe68083002400a84dd00aa02a422d810d074610d47ee831f1fca0e1435e81c6802b00e40208eb3009a0ef400380a91fca01547ee838508d600544ce87c5074100560548fe508d604dc0208eb300aa3f74004848b09f200547bd82151fc501067f180a91fca01547ee83850072001c1fc83dd01c601042098e1d0e9e1e7c8e78fa91e7d01567f18fdf01523f9401c8007071201543a7920301a23f840618eb31cae0d2a061c3df0abd01567ef80c301b602a47f2838907f2015416e8e1d01d2104c1e2854706d1036e01c8d8281a302a47f28389239e04fc7cb40c39fbe02a47f2838907f200e400380c300620cb44fb8fe1197e3acc07183cb01a2104c70e874f01ba473c07a40c3886a3f7c0548fe5071200e400480071aa2036c06e8e1d01861d3c9018e571d660e5c2af40c381d202a47f2838907f2030c2098eb3078a0d0a06ecfdf01523f941c482bb073a267206dc4351fbe02a47f2838907f20024232849f0eca1ca48c5874f1f2e3f84285840b205a223c1e28eb301c6104a068c0a91fca0e5472b869f0eaa1a6c36f80dd0072104c1fd8fe7115a3dec6d78fa6818700e47f180070abe02a47f280e9072a024a054c00700121f1470e8d511fbe02a47f182bf07f203a40208fdd08ae030c1e280d1082615243a792031cae3acc1f384df0a8e34ac2ba40c380823f740748039000e32fc7058eb3065a395c7f0869f079646da054cfdf1fc6001c3e28e1d07f2036c020c03907ba43ec67587b4807305a401c8eb3009a05ec7d38f7b031201047ee8fe301da06a436e920321f6030c70e404180723acc7d3817b1ef606240b48fe301da06a437087551fbe0fe402082bf083101067f18fdf07f23e9c0b480ed000e041c7f283890081024e1e283df048a104a01cc16901263f740548e1d1f4e3f8c15f80dd1cae00e434d8fe70dbe3d9a054cfa71fc6024c7ee80a9000e041c7f281691fbe0e241fc804180821e7c79f404183161eb423580410db1024e04980a981be3e9a049c169000e024c7508fe31fbe0e041fc814e812705a470e88c71fc501c672b80dd10b100260ad8fe51fc602a41c080071f4e00243cf8fdf1e7e11ac1fc818b00821d2c73a4041a31646641bb8013027500267f18fa700823f9c20d8fdd00aa02a41c08e1d012600240388eb2801303b400380851dae157c1e283df1fc20fdc209874f0e9a480c6a0918900120eb411a83ab0445024e70e8fe31f4e01047f3841b1fba) (ReplayFast.packedGroup 6 0x2ed42d28b22818701b406140d9804e023c2b180451d1e168c5d8805117e903462b68ab28197023c05385630ada011455980cb14ae29b40688a68819715b45598045011e158c2b7806d01961d7c3dd88248197032c48c833b14962944068c3a717b9032e0658a5111e229f2065c5c30196292c24e868c811f029c2b1856d0ade01b4022802713d22acc0688a9114ca29545388a81011e0cec1f787970eb6032a068c0d10ada158c053856f008a009c03d89eb132e0bbc62589e9138a168c2e186210c2a36e2068c56d008a26e2067c5c3066e1f6468540cb864a030e24a850a815301b4285856f0ada029c0388027097602a431a83291c7a414c061854711ed030e2e989a88153029c2b6856f097602a40368493086210bc6ed8675106a030c2b185b500f60a8485e91211912073419082cc8187074c09a40a981520a74053856d0ade12ec03886c50a7e407a054c0a70ada15bc25d80710d8a16d468186f50d8a151c29f901f01523edc7888f89159a05ac48b40a985620ca2053c06d09ba11ea049c99f134e0e9c4cc408f95222a041d38a64810b204c4f540798a1e40d428540718ade009c2da86750ac61bbc2e2406d808a009c7918675015201e40cf807300da1414474406d80f2009c2b182830b6a19d42f2856d00f2158c0138283033a0664036856f00e2029c0228f2309d619d406189e90a260bcc04284dd159631c406583731f9a42447fe8f9d1eca37bc07681db03ba063a03cc06d0ac615bc2b68071014e13ac02280270b6a19d40678e010126030c4f4808501a213742828c7101960dcc8489093011e0e3c03c908081a301b470080a91672140c06b8675008a009c79182fd00e623a2065c9e9187e308c0f58c328153009c388806d0b6a19d417a856301260a0c2f240939c021792036c71100da009c03880cb0cea0114053856d09f213dc2da8563156602ac36d80c313d2064406886e504ca3c8c2a3853f015235dc049817920d903462b786ee80db16d401385630ade120c1bd84f7008a009c03880cb0ac619d42da85e50ada2acc055856f09f214fc2a38f232026023405480e702e201b2065c4f709f2009c2da82770196158c24140cb8ada13dc27c8277156601142da867501b230b412e85e480e30744013856f00f616d433a8c0f0ac601c42f240a7814e17042da86750bca15bc03d8eea814f029c06180cb0ada19d42b1856f004e03442828d1c81a30a94377847e819715bc02280271e4616d433a8073033e01ec12a40c38ade01140138f2301861dbc37786a881870744013807b0d26039c553853f01530adc28140a78cea17042da85e4810b021464a40458ada2acc26f802703a2011204dc203045102662d28a8e8127319c5fc85c30c42235a047c24d2125021628d862118a22bb42d185c30f2901c606480cb0bb1009e33a84f503a6009a036c0711571009e2b78dbd0ade15b403681d10b6a1934681844f0cea2d4c2da85e50b8215b42b7802700da26743268d0303a201ec51a8ddd00e220943d890a7010a023c672832a811f20943de8727247e1844047822d17bd023e26c85ab0e8502167728b1480e3308c58f8a5517d2023c1348ce9084501b62b6856f004e01b481a854c80db19d41be8b530cea16d42f284dd0ade077c446836303a2052a02dc9b9212a249a013c56f03a2213c2da85630a3e06e4326836d056e340c6ee81cd03a615b403d854711c601b417c8dbd05ae016c013406d85f237746de8c890006016e02d8e071c71016e17c826f1c7240ec81e8ec320360e1c112847680a3186469e863b1bbe1ef427581d10e4e158c640805100aa169437b8ac280ab2cb42e18b2a80a3168c2d58958808b16dc2a385631e96013c32540439516001458c404185d21dda01fc2eb0eed00f679a8ee706c100ee26f8d2a80730d3c70140238e06000a00ac2cf1095004e2b9807a801f16a43d987b90f7a1e0c37d83d50dd61c9c582822f03f60c2c01e817500e1002665a82cc800f031c0cc85fd0069000e7d38007001e06347f1805b01da3acc00a8fdd00120f1465f81690352000c36e40098072000e009805b1d663f7c0018881057d000e0018fe10646480c8e78fe301da002477e8f850046421c70e40399fc603b40018fe10e9e438200ac01300b63acc7f180031fc2005448a40139fbe0e0402d8eb3001e3f8c076818d00063f84003832300723f741cc8fe508ce3e1439c91cf0dbe1d3c009906e8073000c7f08323001e3f8c0768401078e00542098e1d0e9e008c8e78f848047003c004846700aa11cc0118fe4801f000c7f0800f07ee3f8a009c169012632fa007c00f1fca002477e8fe30026387401d8cd08027003c7f28fe300063f840048efd1fbe004c7ee83c701ba00e2009c39d002500e61e38f748027016c01c400f801e004c02d8039057d004e0048efd1fce010c70e803b01ca01b434f87550d2a480c0208fdf1fc6016c759805100263cfc0c580a9007d004e7f3804100b63acc02880851fc6003c009899d1fbe000c7f083ff0646002477e80431c3a00ec072806d0d2a462c1bc86270d3e1d549018061092a020c0038d4f1aa2067401f818901363dec7ed810f1aca0dd41608fe9065e152c01a81af0cf603fc08085f9084d00fe04280031fc20ffc0308083000e1c04121845501b23f5c2078fe90bc63f4c01f84148087)) (q (ReplayFast.packedGroup 6 0x19344c2897d09a22322053c07b001e137c07a86050c9a19642fd80a705b6192429182d101ff07dc21940f58b6e00ec00740f380da094a071c567130502b626e88731b51003e056897f130203cc3d9878301c619d44c080f50c9a16b407f8633001e236a07fc5ad0c9a19d44c080f30f661e0c4c18741128e003e007897b130e198c85b84dd12ee253c4bc40f5930e0944017864d0b5a340c4bf40f3904a261a007c00f130202b6013897e801f02b40078d8912fd003e4c388250f661e0c071864d015a003c4a380df836625fa007c979130e037c05684e7015e20943d987831d323e0c4c2800f02ee25cc33c897e81bf02b44c388250f661e0c4bb80f301be251c7bf8b0501260d044e0897881e7261c41287b30f06038e74c898481bf25dc2d380ad130e20943d890a70f661e0c3fb85b301be257402c82d705f2342c05d910d0b8214a44bc859506820cb481d40df8c9a25dc14780df12f204c427281cf1382038c42940df8b4e2802056c987104a1ecc3c187f7122600bc14780ad12ee169c22989471d32355c0e581cf130a06c44c140ad930e00bc14788250f661e0c3fb80df015a458c03d82cf20ae1a7418481cb1d3206c44c240df9226261c41287b301be25e474e85a1130a19341cb897e81bf261c01789130c32037c74784d312f9037e2148635051e1fdc2d085a9130a251c32681cf10a6220c095814301be17f2076c9c709a62472049c0931346009c4d0409381e603b44d480f501260b9c4ba40938a2e03b44d4866f0126269c32680ff1a6e13340aa85a7133214444d040ff81da26a43378093134e252c2b382ed0b52269428b911b02a903b629788250f621ef48538727015e18dc04987ff0ff625d41738e7f196644c469e826704d610240c681530e3e173c2a48574801f0bb4007409381da024c2e180f58ace269204dc5a50135024e07a807b131225d417389a30aee101c07f89171342267c269815710f642741cb809281ff03fc203807b01da26840d986e50172159c89d40ff80f602bc07a894b13462624134856512e903d62b680ec81e701ec4c440ed81da26a400c81d7134503b648b89a90c2201ec076898905de20943d987bd176a1c9c4cc80f3196625d2079c07b13120994134894b03a2268c0c389a081e315cc2578841183902be05780f301e2193407f40f381e602bc4a180ed01ea24f40d584e7104a1ecc3de8727021a24bc49d854d128224b40c38265196504361478121059e415c35840f38bf603cc07fc0af01da03c42d68d03127503c607a893d1266169c4a18a5b128102be05780f11266134449c40f1815e03b449d84e10ae6044c00983971272133c05c89351e6e0be2057c0ed127613842b98113002603d449e866f06fa250428c85a1015e184c0788933072e24e469780b9126e047c17c40f1926202bc07a893d067a1f42076c0f10ace03b426b80af01ea24f44a18a8f0b4e03fa078c0ed09ae24d405780f5127a24fc0788943151e125c07fc5a11266250432680f3872e24ea078c93f0ae624c407a893d01da24d419f84d7015e32ec22488c9126616a44a089290c9a144449d40ed81ea24f407880ed104a1ef439387b1214e1ecc03d892f121a02bc3f787eb127624b469e91311cfe32cc2758409034606941248c8122a6114c49940ed928603cc078807b125e03d449e85930ace24dc49f80ed127503ce078852305a203cc2b38941127e24ac31480f5127a168405786130b8615446dc40f19a1a24ea057c0f5127a194407880af126a01b407f8943104a1ecc3c18107121a0bac49641079ea23dda057c4350ca203d449e80ff128602bc23e88250203392c3d940af815e24a4174892c815f03fc4a180f5127a06ac41287b30f0603c43f8892d05ce0bac497890d059e3a6405d80af128103fe2b980f180f603c207ec49d1b6503d6013893a81e719bc079850d126503ce2b6893d0c26159c49f85731262164c2d388170efe03cc765893881e70b54078c92f05ce24b2076c90d01da136426b8933095e05ba076c90d05de03b44998cbb01e103b6076837301e315cc49840ed8c4e137c7c89079190224c424a84af09d635ac49a40e9885206f418740b78c9a02da072c6130e11038e28f869881bf450c08b40dd834e3c2206dc0571a1d03666558b84819707c400140c382ae1c6c69d400b8b5a0b3c895905700160c5c18d812706de0872055c3510d3a12b410982951de23b5a054c22d05da1d1c39140a791022cdc1f9400f8f6609a4007883c811f0b44317828f166e0b6c45b40878dc63ec2036c4b100da12b44f0407985ae397a038c35109c6128c09883af19f606d487a83c3229a05fa036c495095a128c4e48dd913a21ec485388d280a3341c6aa8e22808b436c10383a0804f19d4036856f0ada01e402285b50cea03440138563011e15bc053853f00e2021c38881d10156074c0738ef900da335c7d981351d2a07244b082b700a213fc6708a30810f01ec0e88a4280e3030c0688045011e151c053856300e215bc01385b50cea01ec0e880ab0e7a036406586410152021c749800481b3193c30d40a98cea009c022856f0ac6029c047853f01a201ec073828f0b6a074405581cd03a601b406580a919ae0ccc09a816519c102a60228027011e15bc03d81d101a2030c39e86410196184405486190c7e03643d98dbb06e6) (q (ReplayFast.packedGroup 6 0x128426e806704be153415780d880cf02f402880b11d3e019c06cc0070866457a058c021000e0e8c05840bd9db2019e010800701610086098805100f6001c01084e51e72039c76c89e08043139479c84291ee601441308ab31ab602f4010832d0bba019a05ec4291ee6014409783648163278401789da80eb1bb402888e902cd014605883570946001c21489c100a200a40638147017a20bc017881c80a315a40e580b106921d147a7865f0cc21b04214908313820d5c19c80750d3a001c06c82bd0c5a0b5c13e85e50b8222444f681fd00a234f417d8ae1190a2b72028cd3d13d21d7402888111b3232ba028cd2d00a22e3206cc007039602c41a487450d823eac59c84a30026049c0e580b106921d14214914921060d5c19c80070b82163c5d286171c6a32a44f485170a6e1e043c680d90b5d049e0e580b106921d14360842922920d6401a89c10d3a001c09382d7167204dc06089ec826f2a847fb41279e9e19841a4869d012a128c74b87ed028240b48a78598817b18b424740b18946001c1d190b507422ecc8318278806700cc2d9852b041e025203ac4a3000e17ec21486070c06048c5d24007885218d4003828f00ea1a742518135069202c43018ba5078201cc0938635224e1f5402b86350179049e02b86351db602f60a18127056a1142058c007051e074403a81350c6a10a40de84a310be3b6c0a18d69017a015c1a490f3188e13ac0a288530162140476c84dd053e2ecc31a85590aae0b148908cdf0476377c1ae4135894618d421483a3091243e45d983a0825319dc6b9407583a201d4058857480eb073c09a813b00ea0a7c17f4075851e01d44298635026e04ec09a8143059a04a401490b10e3104fe1c58092825304a46ad413b80ea04dc2df84e3051e3ac48554137826a10a414780751ace18d40e88365026e118409585b9027504de214828f00ea359c09a86350cc204dc095813b9b820a7c063840300f649241624137800e01d414784e5099a10a46b381d106ca04d4429851500f636f409b90ab224205c44d18ab7171e055209bc63502860b8c85882cc826b01d4147855710a501d600384290cb6101c16d8075027603a614f846080eb10a432d840705b601d414f82b321ae118203ac4290cb6001c14781d100ea00c420382db0066180c32c86350ac2177c77d829f04823b642308d7f100603a45f340758852196c70f8603026e04ec1da8d11026a128437380748277180c31a80c506f60b6c18e82b3057231a209bc65b08520e8c2308135018a3a8411041358c6a0ed468886b519ae2f9c20380e8824f03a41968fc881d30b6c8b6807280eb0b6c3c7807481630a3c0038429094a02c4074835b024e195c301870b1dbe1b9a093c0e901620a3c2a0885281d3049c1478f39094a10a451186350d660b440f380e8824f02c4252828f000e18d4214865b08b20cbc15e856b00ae117a058c4a51dc2197c894408b811602c204ac597221e166a003c5b30c9a18d4214828f039e1e640e1852b0a5204d476c900f024e02540a182e3000e0a9c09b82cd229e33e42cc41378c9a36c42ae8598826b193421487990a5214ac14781c3039e04ac3a290f3017a031c0648ee32242218414f8bd91a29049e66b8429051e073c2d986351106022413685df128902567768882803b050c218801d05c618d48a18492803b050c31a9019073200c400e812b0d4d007600e8dbd0862050c14b80310c6a049c73c82ff05b6288404a4127828618d480c82d1004e46f2024c04905b5044680f8d1481db10a4666848f022210c4018801d01da344a083c547116d03b65d2853d08bd0116022849501da041c093813513b62c740e8892112a616942364135804e041c07689ef0239049e09380ec820f03b4083812793be273408ecd0d0125041e2d080ed092a047441287b30f06041a08ec11d0b420114547892105d625fa08ec0ed1f8e1254686816f01260cf433640ed9f8210dc0eb8542808b0474093813509a2011424a80ed136e26b430e81371b1d049e0228495024e03b409d8e71163a230209dc045092a03b458e813509a226ca09bc3391eed04d609a86190c761ecc3c18e9913ad04d602280ed0da2274a022cfcf09a2126409a8127092a18dc2a189bb0b760d4c02241359f8204d421d8fc6826b04747c38fce823b049c24a816e81db049c24a80ed0c6e05bc08e40ed826a049c076861d0c761ecc3c181371d32249209bc4d3093634344cf4135892a04d409b813b14e629dc26887db147104ee09b84d909a631343ed8c86826f0a145334135824e125424d813509a63f3c09b87db1a1a268a09bc4d309b226ba09ac91f025a134448c87db1245049e0938f05092a01944e884d1038a26c2093d00304ae126c52687d71936170c2b48964824710a447f411f85a215cc252801a822f19bc2738260821f060c35140f58c5a0a6c19786f107523a6a077c2ed0b521bec3f0827a81c3208c07780e11ba1038e4bf80a7801e19c405380f512e6458c8ba84e104c202bc4c2810f2252257406780e2821f03d44b980a7001e19c48b184e122ea09844c28653095e12cc25489790126044c4bd8523083e0b6c2de898081eb004c00740a7801e15cc049800f004e26040538977067a03d42d689851192135426c89790b06244a07ac977067a03d40078fff1226136465d80e281eb) (ReplayFast.packedGroup 6 0x4312041c07b13b2249c041869d016a02444b840b58d3a271421080e302ae134c1758e7b13c213ac253825e812301ec14782cf0c6a092c5b7408393b2038c493815709a60bac33b89cf120213143ba871d244225c4167900f220a042484e8f8f072e13ea040c30301a2279c03a89c5004a26e41a084d509c215344f58275119100964f080a3072e009482f4075826201d46ad813100ea020403d89971566279c057895b10161e2c74c874113d619a44f440759566279c4dc85a700ea024c19e80830cd643c2041c07500f609d203ac82f156601d403f408180da058203fc9e7015e256c4dc861313c201fc49383f510de265a03fc95b00fe02bc4dc85a70c26112c4cb880b0cd6195203fc2f105da249c225899680eb073c0e580f280070b5c001401380261ecc03a403d9a0600ca009c0130c6e003c38a80d9007901f619c810e807b00f403ac825002500f63fc87110f661db438a8783002601d403e8059111600f444e407d80fe01f404082cf201e0c4c75b92231f0101d600987df0106227402c9057059e403c03a897e81071f7c266807f0106020417082e50ca217d42fb8535099223ba03ac07f01021384084884b06e23e0201ec07f0102336a01dc6330216087c01a401380261fe401e803b0fe500f63f7803d04d20bbc03e80810fc6089a01ec03d1062004c41c803b106620b403e856d0ace2144410851707b500ee40a8027016a03bc03a88ef0026229c17785b3105a19c401e809104c200ec26e88bf0206235203ac0b5105a19c407780d7018601d440d82ef0206098426e880880eb004c03f808300fa22a403a85a719b20d0408087708187134c4168671002601fc041807d09961dc43a4826109ba030c4548d251145030e041842509a6020406180e281af16cc416803d012200ec40240b5905a19c4077807f0106020406b879d0f361c743b98113004e02d42698cd90996131c275807505de161c46c85a31902232a03ac82d0ce200f40488013114601d445240b5802601fc04080b481af20b4338811101ae044e03f808311e6134c66c84cb098e237428488e681af020c04080d6822320b404180810ee6009c08880d78b12035a088c03d0122004c45588f3120e0bbc26986130f52169c1cb88ce81df00f442680ef105a19c401e8847012201fc0418cd9099620fc421807589ba01d2077c7750e3a03ba081c08300fa169c1a084c302031d241ec40fd8c261482077c03d002601fc04088371a7620e206cc07f010234ea01ec82d007a205206bc567104102d64538d3b112500f6270803d1cba34c4041807d01021b3c06b8ce7016a33ba06bc6cf096a028c06c825b043201cc06b83be81b31b3c8ad8083010234246b681631d0a35c201ec6710106020401e86cf244e35b47428834807b004c7ff85730b6e00f4270853b0952148c15082930ef100f606c80ef0262138401e40ef82623ffc2cf84e101b2044c7ca80ef02f603f405781030bc20402081c7f904d21fca080c07d1d7637241c38ebc81fb01f404088a110da24c445988af05da09a411584c281df13840c084e101b23ffc33885130952148c03f808101de08dc7c040ef80fe020c7c540d98ce212cc7d740b59a3e15c2048c4ff0d9d004e009882c80a7014c2ba8d0d00a627a46478dde80ef00a401886fd19f5014e1f2866f225218bc87f82db0b260a3c8958053016a182418a83b900ee29642738d3080ef18bc337912921fe0b6c05a85152256046c2c98495012201da05ac28f02220f2418040918cde44a42b990ff0b26023c56640778ae630e46148091183d019e0d98ca6806714bc04f863700b2094403b80d9005e06ac0338183006602d407785a706722de4080863a80ef03bc2d38071005e036404f8b17067a01dc0318b4881df01c40d58b27013e14bc31b80ef02b900ce216842b006604bc01a40ef80b203640d5852f0c6e019c5bc863b0f721e446278b7101de18ac55f40ef805e03640d5806318bd036604f81ab00ca26fc7a080d916e2306c6f3849d0f661e0c3ac8f6d087d03660d589bf013e3d04032852f0b4e03f4081409f80f2036404f81ab00b22fc44a789be81b3016406c809f17fd01e603c802e813f00bc04f807980b218dc03c409f80ca027c15680ee824f169c6f540d9827604d409380650b4e036209dc9c1005d04d609385a700b200bc03881350042358c823833900ee2c3209ac9bf024e169c02c834100ee15a4605412780b206ac5f881ab00e22c9c028806501df15a40d58b7100e2230c46280590c6e317c6f18ddf1a7a1ef420485cd0e4e036432883071cfe03ac0c6915303ba0b5c01140d9951e027e173897e80e303bc038805910f201c402c88250f661e0c07780d90b52086c2978deb0a720ce403d900f059e0a3c82d8a85026a0a02038c0ef0b52086c31b8127027620943d98783028a13942978131030a14e404f83391eee01c4881414581de049c272821b0a5e050609887c88277049c077821b0c6e04de16b852c824f16a430c821b0e7a3a3c88b80d913f620943de87270dee4462077c0ef05d225fa077c61900ca16a474740d982d200bc17885a9043614bc2f5828f01b201ec80782cf20b6240c03284cd005e37ac2f7863b0f661e0c29c83390ec60a044b240d985e216a42f588250f661ef43938963222e03bc18540bd98ba27fa058c0270746)))) (q (q (ReplayFast.packedGroup 6 0x37ac5e68e550a2a2f2c2d9803b01ef3afc2ca40f581de09cc07986530ca2212451d8a7b01ea2a0430c802f104a0a3c80790570f66046c0e58783218237ac74c851514fa29fc0d886330c9a29cc307868f004a29a207ac9f901e602fc0118567143a077453e40f383a203be0708a0d05d62bd2070c2e905e228a206ec8250f661e0c74c8bc903a22bd204cc2e9013102062f68a5e80ff11c420885a916490036151802f001a28fc5cc82870546039c30f8aaf0d2230446a581fd1eb618ea006c00d054600bc073861f0c7634f46ef87b30f621ef4386872701ba1c5403f8a891a9607f48508a2c80ff092420485772056063407585cf00bf1c7c3bd807f0102017c154400d8546039c00680e104ca16b4074c67517150386151802f0c3e18ec3de872701bb28fc183400d805e187c31d87bd0e4e1ec438687b90f2234f42e58ddf11f22a0c177902b060e068c00691ad15b207747f682a90bea0a243f3855281b703d429140d9814619340ac852481af181432680fe819b184c2d48216819701ec01680e68007077400140c38e0a162c1e140b58de6304a058c9550b4a2792054c4e104c1026e2698766807f00fc620409184ba3694468408f8ae600b2045c02d04a216b4326802d1a0600ba042c56f0059020e2a481dd0196410a009c01322dd0036009800c8103004c444407f8026054a03bc013041501ce009925e80af004c3df4043802609c201cc4d70a8a08b40ec402d8126001603b829f002600b4203807f00ee0204039808308c600e4168828f05460e5c33a8d4d0cc612ec2828125088a063400281e30bbe15542e888ed08ea3ef480f82471c2e0c148a8844c800b01cc040808300fe01dc33a86630a0a0b446a684bb19ae00e41478f47099a340c1cb8027080e00b42f291c723be010c0e78035019a00143f44043a3be099424a807b0d262a9c1dd917b212e010c002863100ad020e03b8407005a020c89e8170810700b403984070072009c03f86610cba01dc16885db238e08fc2f0847501c216e467d808101060a8c2b088ed0c12469c25d84650a1e118c9348445089a062c3d184ab18d500e603b807305a200e2041c5ff0c6a469c25d4081880e00b40ef407f880e00b459d407380ee0b4401680730c0a196c03f80e9097d01fe016807705a201cc32d80dd1b56368c1c18db680e700b4039840703bd01ce03b82d1051e12f425f800710a614fc0394077805a01d62038acc8073009c2ba402d80ea158c03a80390059015e50b8a33151a1bfc54840398c6601dc15a82b90072180c18e90d6807301dc168829f00ae18cc147832f020e03e401c808109c60e5c2ee91c703aa01fc82c407780ae18cc59b828f05b60cbc083855b00ee471c040803480ff001c25e403980ae00e203ac5470aea0b44337808f0e160f92039c9e100bb254c03889da805b0174168802d0c6611ba016c05d05a211bc02b805d053e2cdc147807b054615242a3807502fa0d9c1b080f70afe036c01685bf0cae1b1435786ad00e61aa43638cb501f608e42f283750f561b8a03ac54700ba015c14f82d1166e0a3c0408075000e072c012807f1f8635fc19687310232117422f84bd010602e41cb40838b7e01ec12d924f048101d602b829f051e01ec1d781d51ed60b3429384e30ac2177c13f8dff096a32d403a407f80ba151c040829f166e0a3c03d81cb00fe1cc46b4865b00e61aa48a68cb502fe371a03fc28f004a01ec3448083056601fc3018a530ac101fe168800700fe331a041c2d1000e331c25e8073072d020602b802b1ac2075427185bf1d610176147807b010218cc6f482c7224207a43198b3705b60a3c02e810706be01da040c28f01020b1c317846e810311bc147862f060101fe1cb84bc80eb072c0bf80a480b73a646528741168901061bf8d5700820cf462b4041903e355c652403f8dda14c2012c1cf2145008e16a85670045005e02089c50c2a278401f864d0aee005c10d80e3004a265c13a80af10520204013839713b207d449389e71372055c07e85a70be21c7487384f109e60b7c170826704d60a2c54c404193c200fc326915f002d00fe4f0802501c6005c01f89c500ea01044e7892713d6009c4f389d90c2616843b540418162278201fc9eb13c200fc2d0802713cd00fe30a801701c600944cb82750102276449384211f7e2e7c2758c811371005e00b89e7004e278200bc017138a00944cb80af01c6256c37b872300de133c4ec4017804a265c05780e312b61bdc3918075124e005c4f386130b523d744ec4017807e138c4ad8025132e038c057882f0b760d6c0e981cd002e026c2c2812b011627aa01fc025132e02bc071895b0dee1c9c391826904ea26e42d5803f13ce01044e28075124e016c26c900b0152179c0fe833111ae05344f540418c2a13b201fc9b9004a265c05780e312b61bdc391852f00de01fc26a89c4804b009444d89e8804b1c444f380251372169c30980e31aae1e1c01f89c509aa020c020895a81072784071808305d6249c38889e7004a26e42d38d570f021e4c7ec89eb010a318a041c71113ce00944dc85a71aae1e1c01f89c509aa1dfc2c6403f804a26e438889e70b4e184c0718075124e136401f402580f6038c33b85b713b215bc4f38613010601d42738025138a1f7c69f895b084227ac08682e90a320cc44b886250f0a) (ReplayFast.packedGroup 6 0xc0c3f2830d227a01a41888097014608d435f81e52372483c8cd85d70dc63ef402184010d8d00ee33c84e100f600ec10387a70a26011c253910121be381489280c50d7100ee270827d19ba44946ff86bf012e483c2eb8e04802304c47bc8ec704c500360168010801315cc2b78443040e1a7402084fb0012013404f803d09c6003401d8086809b2784020c0410cba084a020c4e306a20fc445d8605095a27dc01e80090cca04f4055403da152110409880090d3a13ec01d810505f200f201dc03b155100f616b90448077027c5f2400d801a2e02004c0090b7e10e4103835100da0e82004c4e3001200ec2218f1d178a15bc06280d519f6013c05281310f6d00ee2b78c14801300241a885b1087200f40da804d007604ac4a2403d801218246ba803b89c6193413f400986a2138c2d883f100821184216900f001204540dd806a8013138c1a88461085a16c41f483f108720edc01e869d0012084406980c2801317fc00f81c1014a030401d800880830d4427185b107d20fc41db81bb0e8900f63069017009a06d201dd04f029210b423040198c120962008c0050c6e151c03d809305ae01d2002c005011600ca002c00500f6039c008801909ca060c098810f0b66356c0c28731013a35fc1b780f6802301ec0088019801a25b2008c07b0c6e04dc002c0050c6e01ec4c982e7001d001603d80931a6a18dc31f87bd0e4e1ec438690a705ae039c326857712da264c006911f0d1a32f418380af0812092456080eb0b5a340c02f84bf0106173a001c0050006263a002c00500f5000e008856d0006274a002c5730021000e008805b00060e040028968800702bc01d80cf13ae006415180030076152438181dd00220c0c17c866f0c9a448c2dc820504c214bc2b9841d06d63faa01dc9d50ace004200cc0110cde0064266803d06fa2a6c01d8b44807b00641518303007a08b43918783099a0044337837d0ace015c008804100b715cc049403d8032133400882a3060600f402b8bc701e22b1a02bc6b71e6500f600c801100060194098852d0e663cec6a285228033184c00c8951042e02ba01dc567019e2d0a00cc011000616a42d085a712a2275c08b89ae8023018400b803b0022039c2d6864d007a000a008c0170c3200447ab801100ae005c001805b013201cc013801908820192039c0570436005c03b882480b7000c5598bc880af015c0088017104a1ecc3c181d11d32274a02bcaf500762c1c17380171cfe20943de8727196603ac43887b1214e44c40c68d3d049200442e3800302d2004a008c017104a1ef439387b1214e1ee43c887b30e2a0a8c30c803b000605a402d807f160e21c457a82e71cfe32cc69e9131031a0924075840900ae01cc54c9195002206dc0af8df280ff005c412805b000602fc55980770b5a193403f40bf80b6005c41287bd0e4e00ec6038bcd168a1bdc56a407f9a0601c203bc7bd0e4e00ec065406180062acc4e9405b8006074402d84e500c232842a68c9680c3000c02d80610146110c016406180b6005c001806309ca20943d9878300c2153462c8ca5102e0472030c05b002e000c0318c53024e326202dc00300b6395406f405b83a2005c41287b1214e000c02d82e722621b2c275802d0ad21a14173801700ca20ec4d785a713a5016e001803b180e19340d98c0080af0b9c84f82e10bea0a34145815f0daa1b4c3bd805700ee173c0308552807700ec05f801700b2152441287b30f0614bc0018deb002a016c2a7807e817f005c01d80590a5e000c05f900f059e0ff406680b3859e01ec13e8e33049602ca066c003002e00ec02c80bf201e0b3c1fe887909f612e47e790611136323a05fc01700760164297905703aa06fc4ea863320ae0ebc857403b93a60344001401b805a006a011c64d03960cca001c0030ae6008a001c003002d008e00180170076274c05f80af00f6024c011812d131e26f43d080cd13ae254432689d10a2226bc072856713a902fe03d802d007602fc08f801b0c86035c4e8802d00360e8c06d8ed8817f024c20389d1095e0a4201dc0030ada009c64e4003800600b42b78003104a1ef439387b3005a03bc07080230076032c4a88071107a02ac05f84d681972b4c5e48b410dee300a01dc003051e00b407780e1059e19dc42e84431af1000e01780f300062dfc5e4800d0d2200ea001c56f019611e400140f3805e2b4c0138ad0817f193c07780e10c3200bc412802d0f661ef405f872700e23d5c0558a2701e61bdc1d281d881df03bc07c8581004e31046f5808b0ad203d207cc0ef00462a3a077c0e100fe0734077802d0196000c2b181f281df03842b7807e81c303bc07085a7135e038407785a113a2137c2a689d681c303840118a8f099a03bc41287b30f7200b44e8854d1a1a2f8407940f5948e29f2079c02314fe3a7463b40ef83a2274a070c9d103a2008c0178b7f17922b4c006869100f6327c69e8717218a03845478c41027214c2070c1fd0b3e17042bc90eb1941037613283ec817f0ec44a940ab81561012001c07b005a009c2b18ad116fa074401180bf000609a459f40038c6e000c60240bf904a1ef43939241060e2efa01dc89b193d008e079827301ea0bac5518b9500762f3c05f80230ace1cdc5ac403b81ea0bac0798bc904e62e5444a80ef01c2194430c802f201e415c06e81cb2182)) (q (ReplayFast.packedGroup 6 0x4400e800300be007c00485ad0cea0b24326915f0396005414781cf03a220943d98759000a44ac010811b016e360c52c854306d202541618909046a244462283bb079d007600e8011801216b400f8015001a004482b856f182a0dc40ea852b01290046011801f001a15bc0cb80108047002400f8005004e153426686448043012c18a819b04a9007e004864d072e0034002856f13b5007600281d113b5005600c800513b60054057801d0d22029a00ec00512d90056002805f13c5003e05786910c6e003a008c0050179002600c800d003e007400a8011000a00245948c41151d007e00a8011000a284200ec015002200145088011003a00142988a8e803b007c00ac5b90042005413e80e8802b16e401080a70cea001401589928023001441287b322e2000c0088bd7002a2ebc1d383ef001a15a45ea4015802200840018023002a06cc06c800c802b209491f80050c22306400e8ecb00b62ebc0348bb8802300940108011007600e2008c021005206cc0028003104a1ecc308800d01b2004463a80150ece0b9c4c68c1317e60b642e191a0802b001400a80b48053001460c804d002a2d42012c0e70047111c010c00513b5007e00280b0803b2f5c2d28af8803315bc00640158cea0b9c015859f0099001600f8019003a0014304842b002a16cc0e580210129005601288250f661e0c0118e99247e000c00a861117364072012c0430081008e00a8825003a007c3d987830b4e01f429c4005803a14bc01180790009008e00a85a7003a007c2978825000e1ecc3c1828f0a6a355c28a80252256014c31980230501009600e80150b4e20943d98783001a14e419c88bb0a6a14546ab828f1ea6196c307863313b9008e024860e8043022401240158046007400c801f002a00842dc806300522fb45fa88250f62429c0178d4d17e100be3268bf7000613bc3334029807a04a200ac02f0032007c01180151315007600f801d04a200cc343802e803b010c00e80290062169c412923f0c22000c33e8eca8063010c014898d003e16e400c89bf0cea00ac5d440298032010c41287b30f06011c4c588250f661e0c0238023804600644d84023803e16e433a802b01c5007641287b30f0600740238e99003226dc00f801d104a1ecc3c18047003219340d989b0803b010c4c688250f661e0c74c801f137e16e433a80a900562ef200cc1ab104a1ecc3c1801f0b7e00341478019003a3a6401189df068e00c48ab839702de00dc8ef85fb094e0ecc1f685691a020234141886a80470d1c42b401d904a1ecc3c18e99001a015426f801f001206ac00c8023005200d405085bf003a0fa45e2840d23be0fb200ec003104a1ec485387b30eb2007c19c801d008a0c944698c6e80ab00644ef4035801a002400f85bf035600640118029006a436c4ef4043802a007a01ac01f039e20943d987590f060ce400e85370a7201142f9864f087e270a014c1cf0146139c0e5834c804720943d987831d32209a00cc0190052003400f864d072e002431b84b90ad2008c2df8035046a0a541f580910bc900d640c83a0804707fc1d04019801a00a453a801f10ae06ac011800903de072c2b483090c6a19341cb81cf053e006401a814305c60a9c2494023803e00340d5802914ea215c14785bf07d20fac05091df0cbe15a431a864d072e16fc01185e50c1214ac1b790150286200c249402b904a1ef43938cb31c2634f2014c00d003e19341cb81ab051e14bc1aa80430ad202cc02a802b0052031c064912103da0b2c155829f1b6a248202ac34706aa007427380a3030a0a7c05d401d803a373a021c00d0c9a0e5c00481f9067220943d9875900060c943268397001a00244df401f803e0164297804300e200e60068cfb1e5200e2021c01f00b214bc82b8cfb06e2010c2d68ebf1289010e0eb895880730b3c33c8e050fba45da00fc01f00ba01540218d2900ae184401c806500d900e602b80390099017602b85a9009a01c202ac06900c6017402a800280bb004403840558086209491f80570c22407402a8d3c809f13940a040438a3a01c441287bd0e4e1ec4853816900ae25fc58488751cfe34f4659913101d609240c68409002500460068183002100e62d085a9104a1ec485384e10a9a000c00688d31f362cf200fc05d00ae14bc0068039009e002400f8371037e010c03088250f66184404d800280c314bc2cf88e11651010e0068039001214bc02185a70101010e3088057104a48fc01c800d00120184021403980ae14bc001803909a601dc0378b51151d01be26988250f66015c308806f0136167c2d0807515f900e641287bd0e4e1ecc02b807b00722a3c41e859f00e6280a03dc1d9107a281203bc64d0006015c2698077151e0e5c11e40778006134c41287b300ae01bc54785a70006134c547859f0c9a01d41cb8af280eb20943de872700e734f465985c101b90176297805c80db367c4ac406b832e1d9a034c00900190186765800280bf15a4006405b899e2a3a02bc637001e45d4819404f801a12b476780ac8087010c127804f009a01c4593404f809e14bc4758209005a3434274404f849e14bc0cb8435151e0194026ca8f1bbe13346e940478b4e25ba021c2a3008300bc01984e10a9a0942008c4ad002100f601e81ff0cb6195c18c82070fc900f616d80b90cb6195c32c864d0436) (q (ReplayFast.packedGroup 4 0x2c002800d000219dc60440018012000c3438000801f000c000805f001219340028de300cd00360018001001219340d987bd0e4e1ec4853800102d202bc00288f912fe44c457f8cb31a7a10240c6824904d6004a005c0050002000c00485b30152002c4bf802b1811002e4c88003801a00640058001001219340578005001e2d7400182e90f7a1c9c37b8b630fbe0484266891b16e5003e00c800100be00243268005001e16b46818ca6801b0064005805f015e00144b58b4e8017000406880e3000a000400485ad0c9a340c00584e70fbe20943de8727015e2d1c37b8c08801700140058c19001216b400688250f66000432686111a060194035400b8002002433b90570402002a006c069000218dc559804e8007017c0028de3170d000600889910012004400e800d003e072c00a828f039e16b4010829f0002129c05b859d0c1214a4246917b05c6373c044826d0bbe191a000c011003a002432681d1000a19d401f8a3f151e000c02f800d003e16b4164915f039e20943dc86eb0f661db43ac87b10aee02bc2a18023004a009c48480011365009e3118c6c80030e0419283cd07ae0f4466c815100020cd41f68265220e07ec35d8eae804b00242d68011104a074400e8003000a008c3d890a70b2e170477289ca804716b411880e88043) (ReplayFast.packedGroup 3 0x6800900020044203800b0baa001c806800f1c06000a000c0050c860002008c0010c920012005c01b000900260478000800b000404780010ae6175481e85d5080e38e409f9040800700240018e49000a41ca001c0030016393a004d06b1c8e0024833400f8ada0002006c5730001001e00084a5000e18b4091800d1e72196c2528d130ada18b421480511e990036252862d01da001e0428429000e18d4006813300021acc1dc400d8c6a001c214802d1e9e42d432d8f4c80170e1c0494009871a024a002c3930125000e1c280928003005c00181d1001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34422 : (runProg 6 (evenMask 217) (s34422,get4 s34422 0) p34422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h31 h48 h63 h64 h76 h80 h82 h84 h90 h93 h94 h99 h104 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4004 u12 12) u76 76),Z7619,(R u1 Z3 1)⟩,⟨Z1028,Z4922,Z1028,Z1028⟩,⟨(R u7 Z1992 7),(R (R Z5625 u48 48) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z6764 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4332,(R Z7802 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5034 u109 109),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2222,(R Z5772 u48 48),Z2222,Z2222⟩,⟨Z3321,(R Z6892 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z396 1),(R Z4660 u48 48),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5235,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6168,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3545,Z7101,Z3545,Z3545⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z4820 u12 12) u76 76) u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1818,(R Z5488 u48 48),Z1818,Z1818⟩,⟨(R Z2740 u61 61),(R (R Z6533 u28 28) u31 31),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3775,(R Z7333 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u12 12) u76 76),(R Z7693 u28 28),(R u65 Z23 65)⟩,⟨Z1080,(R Z4966 u93 93),Z1080,Z1080⟩,⟨(R u57 Z2089 57),Z5659,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6811 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z292,Z4423,Z292,Z292⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5100 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2269,(R Z5824 u109 109),Z2269,Z2269⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4744 u12 12) u48 48) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u1 Z1666 1),Z5258,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6245,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R (R Z7153 u99 99) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4842 u12 12) u48 48) u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z5524 u93 93) u109 109),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u62 Z2777 62),(R Z6612 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3824,Z7385,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u1 Z42 1)⟩,⟨(R Z1126 u94 94),Z4986,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2159,(R Z5709 u109 109),Z2159,Z2159⟩,⟨(R u116 Z3105 116),(R (R Z6843 u28 28) u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4524 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1386,(R Z5142 u84 84),Z1386,Z1386⟩,⟨Z2310,Z5968,Z2310,Z2310⟩,⟨Z3422,(R Z6987 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z532,(R (R (R Z4764 u12 12) u76 76) u84 84),Z532,Z532⟩,⟨Z1729,(R Z5286 u109 109),Z1729,Z1729⟩,⟨(R u82 Z2596 82),(R (R Z6324 u80 80) u99 99),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3658,(R Z7220 u99 99),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4862 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u109 109),(R (R Z5551 u93 93) u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2825,Z6713,Z2825,Z2825⟩,⟨Z3868,(R (R Z7455 u31 31) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4136 u84 84) u93 93),(R Z7763 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),Z5007,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R Z5734 u48 48),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3207 126),(R Z6866 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4590 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5188 u84 84),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u126 Z2390 126),Z6040,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R Z7048 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4801 u12 12) u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1759,(R Z5436 u48 48),Z1759,Z1759⟩,⟨(R Z2665 u99 99),Z6452,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3716,(R (R Z7273 u99 99) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z940,(R (R (R Z4887 u12 12) u48 48) u76 76),Z940,Z940⟩,⟨Z1959,Z5588,Z1959,Z1959⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6741 u99 99),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3914,(R Z7591 u28 28),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4011 u12 12) u76 76),Z7637,(R u1 Z7 1)⟩,⟨Z1046,Z4926,Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5632 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6780 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4344 u48 48),(R Z7820 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1251 57),Z5042,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2236 u99 99),(R Z5792 u109 109),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3326,(R Z6896 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),Z4686,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5240 u48 48),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2501 u104 104),Z6188,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3550,(R Z7121 u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4826 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1823,Z5499,Z1823,Z1823⟩,⟨(R Z2745 u61 61),(R (R Z6552 u28 28) u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3782,(R (R Z7355 u28 28) u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4041 u12 12) u76 76),(R Z7705 u99 99),(R u65 Z28 65)⟩,⟨(R Z1098 u18 18),(R (R Z4971 u93 93) u109 109),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 Z2112 121),Z5667,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),(R Z6819 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,Z4447,Z296,Z296⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5113 u84 84) u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2274,(R Z5841 u48 48),Z2274,Z2274⟩,⟨Z3378,(R Z6938 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z473,(R (R (R Z4751 u12 12) u76 76) u84 84),Z473,Z473⟩,⟨(R u1 Z1677 1),Z5262,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2550 121),(R Z6260 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,Z7160,Z3620,Z3620⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z4847 u12 12) u76 76),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1885,(R Z5532 u93 93),Z1885,Z1885⟩,⟨(R u62 Z2790 62),(R (R Z6636 u99 99) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,(R (R Z7416 u80 80) u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4092 u109 109),(R Z7742 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1139 7),Z4992,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2163,Z5713,Z2163,Z2163⟩,⟨(R u116 Z3117 116),(R (R Z6849 u31 31) u99 99),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4530,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1391,(R (R Z5150 u48 48) u84 84),Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z5988,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3428,(R (R Z6996 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4771 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1740,(R Z5293 u48 48),Z1740,Z1740⟩,⟨Z2613,(R Z6348 u80 80),Z2613,Z2613⟩,⟨Z3675,(R Z7241 u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4869 u12 12) u48 48) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1926,(R (R Z5560 u93 93) u109 109),Z1926,Z1926⟩,⟨(R u63 Z2840 63),Z6720,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3876,(R Z7464 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,(R Z4199 u93 93),(R (R Z7771 u31 31) u104 104),Z141⟩,⟨Z1193,(R Z5013 u109 109),Z1193,Z1193⟩,⟨Z2196,(R Z5753 u109 109),Z2196,Z2196⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6874 u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4608,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1509 62),(R Z5215 u48 48),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2396 u109 109),Z6057,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3505,Z7060,Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R (R Z4805 u12 12) u76 76) u109 109),Z652,Z652⟩,⟨Z1763,Z5445,Z1763,Z1763⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6468 u99 99),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3729,(R Z7283 u104 104),Z3729,Z3729⟩⟩,⟨⟨Z958,(R (R Z4896 u12 12) u76 76),Z958,Z958⟩,⟨(R Z1971 u104 104),Z5596,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2935 57),Z6745,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7596 u28 28),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R Z7649 u28 28),(R u1 Z15 1)⟩,⟨(R Z1070 u93 93),Z4931,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2031,Z5638,Z2031,Z2031⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6785 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z268,(R Z4380 u93 93),(R (R Z7826 u99 99) u104 104),Z268⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5052,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2240 u99 99),(R Z5798 u48 48),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3339,Z6901,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4736 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1650,Z5245,Z1650,Z1650⟩,⟨(R (R Z2505 u80 80) u104 104),Z6204,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3579,(R (R Z7130 u28 28) u99 99),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4831 u12 12) u48 48) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,(R Z5510 u93 93),Z1831,Z1831⟩,⟨Z2761,(R Z6572 u31 31),Z2761,Z2761⟩,⟨Z3789,(R Z7364 u31 31),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4051 u84 84),(R (R Z7713 u99 99) u104 104),(R u65 Z32 65)⟩,⟨(R u82 Z1103 82),(R Z4975 u93 93),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2125 121),(R Z5681 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),(R Z6832 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4473,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1370,(R Z5127 u84 84),Z1370,Z1370⟩,⟨Z2282,Z5886,Z2282,Z2282⟩,⟨Z3385,(R Z6942 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z485 90),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1695 65),(R Z5269 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2566,(R Z6276 u104 104),Z2566,Z2566⟩,⟨Z3641,(R Z7166 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4852 u12 12) u48 48) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z5537 u93 93),Z1897,Z1897⟩,⟨(R u126 Z2806 126),(R Z6656 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3858,(R (R Z7437 u80 80) u99 99),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R (R Z7748 u28 28) u99 99),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z4997,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2169,Z5723,Z2169,Z2169⟩,⟨(R u62 Z3192 62),(R Z6856 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4540,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1424 90),(R (R (R Z5165 u48 48) u84 84) u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2356 62),(R Z6004 u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,(R (R Z7004 u31 31) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R (R Z4776 u12 12) u76 76) u109 109),Z599,Z599⟩,⟨Z1749,Z5299,Z1749,Z1749⟩,⟨(R Z2635 u52 52),(R Z6412 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3692,(R Z7251 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R (R Z4876 u12 12) u48 48) u76 76) u109 109),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1936,(R (R Z5567 u48 48) u93 93),Z1936,Z1936⟩,⟨(R u120 Z2852 120),(R Z6726 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3880,(R (R Z7479 u80 80) u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4221 u109 109),(R (R (R Z7777 u31 31) u99 99) u104 104),(R Z166 u12 12)⟩,⟨(R Z1206 u56 56),Z5019,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2206,Z5759,Z2206,Z2206⟩,⟨(R u126 Z3302 126),Z6880,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4632 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1520 62),(R Z5223 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2415 63),(R Z6084 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3521,(R Z7070 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z657,(R (R Z4811 u12 12) u76 76),Z657,Z657⟩,⟨Z1770,(R Z5457 u48 48),Z1770,Z1770⟩,⟨(R u116 Z2706 116),Z6484,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3738,(R (R Z7298 u31 31) u80 80),Z3738,Z3738⟩⟩,⟨⟨(R Z968 u84 84),(R Z4908 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,(R Z5601 u48 48),Z1975,Z1975⟩,⟨(R u57 Z2941 57),Z6751,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7601 u31 31),(R (R (R Z3980 u12 12) u76 76) u84 84),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4026 u12 12) u76 76),(R Z7673 u104 104),(R u65 Z19 65)⟩,⟨(R Z1075 u93 93),(R Z4952 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5655 u109 109),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6789 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z288,(R (R Z4395 u48 48) u93 93),(R Z7843 u104 104),Z288⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5064 u84 84),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2245,(R (R Z5818 u48 48) u109 109),Z2245,Z2245⟩,⟨Z3353,(R Z6922 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z436,(R (R Z4740 u12 12) u76 76),Z436,Z436⟩,⟨(R (R Z1656 u80 80) u94 94),Z5252,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u57 Z2512 57),Z6224,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7145 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4838 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1858 116),(R Z5515 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2769,(R Z6592 u31 31),Z2769,Z2769⟩,⟨Z3806,(R Z7377 u99 99),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R Z7723 u104 104),(R u1 Z36 1)⟩,⟨(R u82 Z1114 82),Z4981,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2145,Z5693,Z2145,Z2145⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6839 u28 28) u31 31),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4500,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1375,(R Z5136 u84 84),Z1375,Z1375⟩,⟨(R Z2291 u76 76),Z5956,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z4760 u12 12) u76 76) u84 84) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1712,(R Z5277 u109 109),Z1712,Z1712⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6304 u80 80),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3647,(R Z7196 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4857 u12 12) u76 76),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1918 u109 109),(R Z5545 u93 93),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6680 u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3862,(R (R Z7447 u28 28) u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R Z4121 u84 84),(R (R Z7754 u28 28) u104 104),Z88⟩,⟨(R u71 Z1167 71),Z5003,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,(R Z5728 u109 109),Z2180,Z2180⟩,⟨(R u126 Z3197 126),Z6860,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4564 u48 48),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1455,(R (R Z5172 u48 48) u84 84),Z1455,Z1455⟩,⟨(R u62 Z2368 62),Z6020,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3469,Z7023,Z3469,Z3469⟩⟩,⟨⟨Z615,(R (R Z4780 u12 12) u76 76),Z615,Z615⟩,⟨Z1753,(R (R Z5423 u93 93) u109 109),Z1753,Z1753⟩,⟨(R u116 Z2644 116),Z6428,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3708,(R (R Z7260 u31 31) u104 104),Z3708,Z3708⟩⟩,⟨⟨Z922,(R (R (R Z4881 u12 12) u76 76) u109 109),Z922,Z922⟩,⟨Z1949,(R Z5577 u93 93),Z1949,Z1949⟩,⟨(R Z2877 u127 127),Z6735,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z3884,Z7582,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4240,(R Z7791 u31 31),(R (R Z193 u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R (R Z5029 u48 48) u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2212,(R Z5766 u109 109),Z2212,Z2212⟩,⟨(R u126 Z3306 126),Z6888,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R Z4649 u48 48),Z387,Z387⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5229 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2434,(R Z6112 u80 80),Z2434,Z2434⟩,⟨Z3527,(R Z7076 u80 80),Z3527,Z3527⟩⟩,⟨⟨Z677,(R (R (R Z4816 u12 12) u76 76) u93 93),Z677,Z677⟩,⟨Z1788,(R Z5474 u48 48),Z1788,Z1788⟩,⟨Z2723,Z6512,Z2723,Z2723⟩,⟨Z3754,(R Z7303 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R (R Z4913 u84 84) u109 109),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z5606,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6757 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R (R Z3999 u12 12) u76 76),(R Z7612 u99 99),(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4006 u12 12) u76 76),Z7622,(R u1 Z4 1)⟩,⟨Z1032,(R Z4923 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z5626 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2958 121),(R Z6769 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4340 u109 109),(R Z7808 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5036 u48 48),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2225,Z5779,Z2225,Z2225⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R Z4666 u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z5236,Z1606,Z1606⟩,⟨(R (R Z2453 u109 109) u127 127),Z6172,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3546,(R Z7102 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1819,(R Z5489 u48 48),Z1819,Z1819⟩,⟨(R Z2741 u61 61),(R (R Z6536 u28 28) u31 31),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3776,Z7337,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4033 u12 12) u76 76),(R Z7696 u28 28),(R u65 Z25 65)⟩,⟨Z1086,(R Z4967 u93 93),Z1086,Z1086⟩,⟨(R u57 Z2093 57),Z5661,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6812,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z293,Z4431,Z293,Z293⟩,⟨Z1341,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1341,Z1341⟩,⟨Z2270,(R Z5826 u109 109),Z2270,Z2270⟩,⟨Z3373,Z6928,Z3373,Z3373⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4745 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1672 1),Z5259,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6248,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R Z7154 u99 99),Z3615,Z3615⟩⟩,⟨⟨Z761,(R (R Z4843 u12 12) u76 76),Z761,Z761⟩,⟨Z1871,(R (R Z5525 u48 48) u93 93),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z6616,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3825,Z7387,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R (R Z7737 u28 28) u31 31),(R u1 Z44 1)⟩,⟨Z1129,Z4987,Z1129,Z1129⟩,⟨Z2160,(R Z5710 u48 48),Z2160,Z2160⟩,⟨(R u116 Z3106 116),(R Z6844 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4525 u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1388,(R Z5144 u84 84),Z1388,Z1388⟩,⟨(R Z2316 u61 61),(R Z5972 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3424,(R (R Z6992 u28 28) u31 31),Z3424,Z3424⟩⟩,⟨⟨Z535,(R (R (R Z4766 u12 12) u76 76) u84 84),Z535,Z535⟩,⟨Z1734,(R Z5287 u109 109),Z1734,Z1734⟩,⟨(R u116 Z2598 116),(R Z6328 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3663,Z7221,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4864 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u109 109),(R (R Z5552 u48 48) u93 93),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u63 Z2836 63),Z6714,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3873,(R (R Z7457 u31 31) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4171 u84 84),(R Z7765 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5008,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u122 122),Z5739,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6868 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4592 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u61 61),(R Z5208 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2391 126),(R Z6044 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,Z7056,Z3498,Z3498⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4802 u12 12) u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1760,Z5437,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3722,(R Z7274 u99 99),Z3722,Z3722⟩⟩,⟨⟨Z941,(R (R Z4889 u12 12) u76 76),Z941,Z941⟩,⟨Z1960,(R Z5590 u109 109),Z1960,Z1960⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6742,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3939,(R (R Z7592 u28 28) u104 104),Z3939,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4014 u12 12) u76 76),(R (R Z7643 u28 28) u31 31),(R u1 Z12 1)⟩,⟨Z1047,Z4927,Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z5633 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z6781 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4347,(R Z7822 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1253 57),Z5043,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2237 u99 99),(R Z5794 u109 109),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),Z4716,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5241,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2502 u80 80) u104 104),Z6192,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3551,Z7122,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4827 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨Z2755,(R Z6556 u28 28),Z2755,Z2755⟩,⟨Z3783,(R Z7356 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4042 u12 12) u76 76),(R Z7707 u104 104),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z4972 u48 48) u93 93),Z1100,Z1100⟩,⟨(R u121 Z2117 121),(R Z5673 u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z6823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z297,Z4455,Z297,Z297⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5116 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2276,(R Z5845 u48 48),Z2276,Z2276⟩,⟨Z3380,(R (R Z6939 u80 80) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1678 1),Z5263,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2551 121),Z6264,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,Z7162,Z3632,Z3632⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z4849 u12 12) u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1893,(R (R Z5534 u93 93) u109 109),Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z6640 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3837,(R Z7417 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4094 u48 48),(R (R Z7743 u28 28) u104 104),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z4994 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z5715,Z2164,Z2164⟩,⟨(R Z3120 u122 122),(R Z6850 u31 31),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4531,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1392,(R Z5151 u84 84),Z1392,Z1392⟩,⟨(R Z2321 u61 61),(R Z5992 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R Z6997 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4772 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1743,(R Z5294 u48 48),Z1743,Z1743⟩,⟨Z2625,Z6404,Z2625,Z2625⟩,⟨Z3689,Z7242,Z3689,Z3689⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4870 u12 12) u76 76),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1928,(R (R Z5561 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u63 Z2842 63),Z6723,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3877,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4200 u93 93),(R Z7772 u31 31),(R Z162 u12 12)⟩,⟨Z1199,(R Z5014 u48 48),Z1199,Z1199⟩,⟨Z2198,(R Z5754 u48 48),Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6875 u104 104),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z4614,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1510 62),Z5216,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2401,(R Z6064 u28 28),Z2401,Z2401⟩,⟨Z3512,(R Z7061 u99 99),Z3512,Z3512⟩⟩,⟨⟨Z653,(R (R (R Z4806 u12 12) u48 48) u76 76),Z653,Z653⟩,⟨Z1764,(R Z5446 u109 109),Z1764,Z1764⟩,⟨(R u116 Z2700 116),Z6469,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3733,(R Z7284 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4899 u12 12) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1972 u104 104),Z5598,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2936 57),Z6747,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R (R Z3977 u12 12) u76 76) u84 84),(R Z7597 u31 31),(R (R (R Z3977 u12 12) u76 76) u84 84),(R (R (R Z3977 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4022 u12 12) u48 48) u76 76),(R Z7654 u31 31),(R u1 Z16 1)⟩,⟨Z1072,Z4932,Z1072,Z1072⟩,⟨(R Z2052 u48 48),Z5639,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6786 u80 80) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z269,(R (R Z4391 u93 93) u109 109),(R Z7829 u99 99),Z269⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5059 u84 84) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2241 u99 99),(R Z5800 u48 48),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3341,Z6911,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5247,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6208 u99 99),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3589,(R Z7131 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4832 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1833,(R Z5511 u93 93),Z1833,Z1833⟩,⟨Z2764,(R (R Z6576 u31 31) u99 99),Z2764,Z2764⟩,⟨Z3801,(R (R Z7365 u31 31) u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4055,(R Z7718 u104 104),(R u65 Z33 65)⟩,⟨Z1105,(R Z4977 u93 93),Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z5685 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3059 121),Z6833,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4475,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1372,(R Z5128 u84 84),Z1372,Z1372⟩,⟨Z2285,Z5890,Z2285,Z2285⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1703 65),(R Z5270 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u52 52),Z6284,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3642,(R Z7181 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4853 u12 12) u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1898,(R Z5538 u93 93),Z1898,Z1898⟩,⟨(R u126 Z2807 126),Z6664,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3859,(R Z7438 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4100,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1161 71),Z4998,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,(R (R Z5725 u48 48) u109 109),Z2173,Z2173⟩,⟨(R u62 Z3193 62),Z6857,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4548,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R (R Z5166 u84 84) u109 109),Z1427,Z1427⟩,⟨(R u62 Z2358 62),Z6008,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z7010,Z3446,Z3446⟩⟩,⟨⟨Z605,(R (R (R Z4777 u12 12) u48 48) u76 76),Z605,Z605⟩,⟨Z1750,Z5305,Z1750,Z1750⟩,⟨(R Z2637 u52 52),(R Z6416 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3694,(R (R Z7252 u28 28) u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1937,(R (R Z5568 u48 48) u93 93),Z1937,Z1937⟩,⟨(R u120 Z2854 120),Z6731,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3881,(R Z7568 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4224 u109 109),(R (R Z7778 u31 31) u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1207 u56 56),(R Z5021 u109 109),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,(R (R Z5761 u48 48) u109 109),Z2207,Z2207⟩,⟨(R u126 Z3303 126),Z6884,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4635 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1584,(R Z5224 u93 93),Z1584,Z1584⟩,⟨(R u63 Z2417 63),Z6092,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3522,(R (R Z7073 u31 31) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z663,(R (R (R Z4813 u12 12) u76 76) u93 93),Z663,Z663⟩,⟨Z1773,Z5458,Z1773,Z1773⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6492,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3739,(R Z7299 u80 80),Z3739,Z3739⟩⟩,⟨⟨Z969,(R Z4909 u84 84),Z969,Z969⟩,⟨(R Z1976 u104 104),Z5602,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2945 57),Z6753,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z3983 u12 12) u76 76),(R Z7605 u99 99),(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4027 u12 12) u76 76),(R (R Z7688 u28 28) u31 31),(R u65 Z20 65)⟩,⟨Z1076,Z4954,Z1076,Z1076⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5656 u48 48),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3020 57),(R Z6792 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z289,(R (R Z4396 u48 48) u93 93),Z289,Z289⟩,⟨(R u90 Z1317 90),(R (R Z5065 u84 84) u109 109),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2250,(R (R Z5819 u48 48) u109 109),Z2250,Z2250⟩,⟨Z3355,(R Z6923 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z440,(R (R Z4741 u12 12) u76 76),Z440,Z440⟩,⟨(R (R Z1658 u80 80) u94 94),Z5253,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u57 Z2518 57),Z6232,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7147 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4839 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1859,(R Z5517 u93 93),Z1859,Z1859⟩,⟨Z2770,(R Z6600 u31 31),Z2770,Z2770⟩,⟨Z3808,(R (R Z7378 u99 99) u104 104),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4077,(R (R Z7733 u28 28) u31 31),(R u1 Z37 1)⟩,⟨(R u82 Z1115 82),(R Z4983 u109 109),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2147,Z5694,Z2147,Z2147⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6840 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4514,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,(R Z5138 u84 84),Z1379,Z1379⟩,⟨(R Z2292 u76 76),Z5957,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3413,Z6984,Z3413,Z3413⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z4761 u12 12) u48 48) u76 76) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1723,(R Z5278 u48 48),Z1723,Z1723⟩,⟨(R u116 Z2587 116),(R Z6308 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3649,(R (R Z7197 u80 80) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4859 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1919 u109 109),(R Z5546 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z2815 126),(R Z6688 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3863,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4122 u84 84),(R Z7755 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5004 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u122 122),(R Z5730 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3198 126),(R Z6863 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z334,Z4566,Z334,Z334⟩,⟨Z1464,(R (R Z5176 u48 48) u84 84),Z1464,Z1464⟩,⟨(R Z2370 u48 48),Z6028,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3470,Z7026,Z3470,Z3470⟩⟩,⟨⟨Z618,(R (R Z4782 u12 12) u76 76),Z618,Z618⟩,⟨Z1755,(R (R Z5424 u48 48) u93 93),Z1755,Z1755⟩,⟨(R u116 Z2646 116),(R Z6432 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3710,(R Z7261 u31 31),Z3710,Z3710⟩⟩,⟨⟨Z924,(R (R (R Z4883 u12 12) u48 48) u76 76),Z924,Z924⟩,⟨Z1955,(R Z5579 u93 93),Z1955,Z1955⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6737,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3886,(R (R Z7588 u28 28) u31 31),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z194,Z4248,(R (R Z7798 u99 99) u104 104),Z194⟩,⟨Z1222,(R Z5030 u109 109),Z1222,Z1222⟩,⟨Z2216,(R Z5768 u48 48),Z2216,Z2216⟩,⟨Z3317,Z6889,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),(R Z4652 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5230 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6120,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3528,(R Z7078 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z683,(R (R (R Z4817 u12 12) u76 76) u93 93),Z683,Z683⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨Z2729,(R Z6516 u104 104),Z2729,Z2729⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z4914 u48 48) u84 84),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5609 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z6758,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4001 u12 12) u76 76),(R (R Z7613 u99 99) u104 104),(R (R Z4001 u12 12) u76 76),(R (R Z4001 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4007 u12 12) u76 76),(R Z7623 u104 104),(R u1 Z5 1)⟩,⟨Z1038,Z4924,Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R Z5627 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2959 121),(R Z6772 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4341 u48 48),(R Z7809 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5037 u48 48),Z1235,Z1235⟩,⟨Z2228,(R (R Z5789 u48 48) u109 109),Z2228,Z2228⟩,⟨Z3323,(R Z6894 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z401 1),(R Z4668 u48 48),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1620,Z5238,Z1620,Z1620⟩,⟨Z2481,(R Z6176 u80 80),Z2481,Z2481⟩,⟨Z3547,(R Z7108 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4822 u12 12) u76 76) u93 93),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1820,(R Z5492 u48 48),Z1820,Z1820⟩,⟨(R Z2743 u61 61),(R (R Z6544 u28 28) u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3778,(R Z7346 u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4035 u12 12) u76 76),(R Z7699 u31 31),(R u65 Z26 65)⟩,⟨Z1092,(R Z4968 u93 93),Z1092,Z1092⟩,⟨(R u57 Z2095 57),(R Z5664 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6813 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z294,Z4435,Z294,Z294⟩,⟨Z1355,(R (R (R Z5108 u48 48) u84 84) u93 93),Z1355,Z1355⟩,⟨Z2271,(R Z5828 u109 109),Z2271,Z2271⟩,⟨Z3375,(R Z6934 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4747 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u1 Z1674 1),(R Z5260 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7157 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z772,(R (R Z4844 u12 12) u76 76),Z772,Z772⟩,⟨Z1876,(R Z5526 u93 93),Z1876,Z1876⟩,⟨(R u62 Z2781 62),Z6620,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3830,(R Z7388 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4088,(R (R Z7738 u28 28) u31 31),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z4989,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,Z5711,Z2161,Z2161⟩,⟨Z3107,(R Z6847 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z322 71),(R Z4527 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1389,(R Z5146 u84 84),Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z5980,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3425,(R Z6993 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z538,(R (R Z4769 u12 12) u76 76),Z538,Z538⟩,⟨Z1735,(R Z5288 u109 109),Z1735,Z1735⟩,⟨(R u116 (R u82 Z2599 82) 116),(R (R Z6332 u80 80) u104 104),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,⟨Z3665,(R Z7222 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4866 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R Z5555 u93 93),Z1924,Z1924⟩,⟨Z2837,Z6715,Z2837,Z2837⟩,⟨Z3874,(R (R Z7461 u80 80) u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R Z7767 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,Z5010,Z1182,Z1182⟩,⟨Z2189,Z5741,Z2189,Z2189⟩,⟨(R u63 Z3228 63),(R Z6869 u104 104),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4595 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5210,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2393 126),Z6052,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3501,(R Z7058 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4803 u12 12) u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1761,Z5443,Z1761,Z1761⟩,⟨(R u116 Z2695 116),(R Z6460 u31 31),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3725,(R Z7277 u99 99),Z3725,Z3725⟩⟩,⟨⟨Z942,(R (R Z4890 u12 12) u76 76),Z942,Z942⟩,⟨Z1968,(R Z5591 u48 48),Z1968,Z1968⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6743 u104 104),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,⟨(R Z3947 u48 48),(R Z7593 u28 28),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4016 u12 12) u76 76),(R Z7646 u28 28),(R u1 Z13 1)⟩,⟨Z1049,(R Z4929 u109 109),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z5634 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6782 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,Z4348,(R (R Z7823 u99 99) u104 104),Z247⟩,⟨(R u57 Z1254 57),Z5045,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,(R Z5796 u48 48),Z2238,Z2238⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1637,Z5242,Z1637,Z1637⟩,⟨(R Z2503 u80 80),(R Z6196 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3572,(R Z7123 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4828 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,Z5504,Z1827,Z1827⟩,⟨Z2757,(R Z6560 u28 28),Z2757,Z2757⟩,⟨Z3784,(R (R Z7357 u28 28) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4043 u12 12) u76 76),Z7708,(R u65 Z30 65)⟩,⟨(R Z1101 u18 18),(R Z4973 u93 93),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u121 Z2119 121),Z5674,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6828,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z298,Z4470,Z298,Z298⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5120 u48 48) u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2279,(R Z5848 u48 48),Z2279,Z2279⟩,⟨Z3382,(R Z6940 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u90 Z483 90),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1692 65),Z5264,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2556,(R Z6268 u99 99),Z2556,Z2556⟩,⟨Z3633,(R Z7163 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z4850 u12 12) u76 76),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1894,(R (R Z5535 u48 48) u93 93),Z1894,Z1894⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6644 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3840,(R (R Z7418 u80 80) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4095 u48 48),(R Z7744 u28 28),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R Z4995 u48 48),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z5717 u109 109),Z2166,Z2166⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6851 u31 31) u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4532,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1393,(R Z5155 u84 84),Z1393,Z1393⟩,⟨Z2348,(R Z5996 u31 31),Z2348,Z2348⟩,⟨Z3441,(R Z6998 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4773 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1744,(R Z5296 u48 48),Z1744,Z1744⟩,⟨Z2632,Z6408,Z2632,Z2632⟩,⟨Z3690,(R Z7243 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4872 u12 12) u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1930,(R (R Z5562 u93 93) u109 109),Z1930,Z1930⟩,⟨(R u63 Z2843 63),(R Z6724 u99 99),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3878,(R (R Z7473 u80 80) u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4207,(R Z7775 u31 31),(R Z163 u12 12)⟩,⟨Z1203,Z5016,Z1203,Z1203⟩,⟨Z2200,Z5755,Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6877 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4624 u48 48) u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1515 62),Z5218,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2412,(R Z6068 u31 31),Z2412,Z2412⟩,⟨Z3517,Z7062,Z3517,Z3517⟩⟩,⟨⟨Z654,(R (R Z4807 u12 12) u76 76),Z654,Z654⟩,⟨Z1766,(R Z5447 u48 48),Z1766,Z1766⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6472,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3735,(R Z7295 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R Z966 u84 84),(R Z4904 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1973 u104 104),Z5599,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2937 57),Z6748,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R (R (R Z3978 u12 12) u76 76) u84 84),(R Z7599 u31 31),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4023 u12 12) u48 48) u76 76),Z7661,(R u1 Z17 1)⟩,⟨(R Z1073 u93 93),Z4933,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2053 u56 56),Z5653,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6787 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z270,(R (R Z4392 u93 93) u109 109),(R Z7834 u104 104),Z270⟩,⟨(R u121 Z1276 121),(R Z5061 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z5812,Z2242,Z2242⟩,⟨Z3351,(R Z6912 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4738 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1654 u94 94),(R Z5250 u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3591,(R (R Z7132 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4834 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1836,(R (R Z5513 u93 93) u109 109),Z1836,Z1836⟩,⟨Z2766,(R Z6580 u31 31),Z2766,Z2766⟩,⟨Z3803,(R Z7370 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,Z7719,(R u65 Z34 65)⟩,⟨(R u82 Z1108 82),Z4979,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2136,(R Z5687 u48 48),Z2136,Z2136⟩,⟨(R u121 Z3060 121),(R Z6834 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4488 u48 48),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1373,(R (R Z5131 u48 48) u84 84),Z1373,Z1373⟩,⟨Z2289,(R Z5918 u31 31),Z2289,Z2289⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4758 u12 12) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),Z5271,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u18 18) u52 52),Z6292,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3644,Z7182,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4854 u12 12) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1900,(R (R Z5543 u93 93) u109 109),Z1900,Z1900⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6672,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3860,(R (R Z7439 u80 80) u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4108,(R (R Z7750 u28 28) u99 99),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5000,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,(R Z5726 u109 109),Z2175,Z2175⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6858 u104 104),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4559 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1433 90),(R (R Z5168 u84 84) u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2365 62),(R Z6012 u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3447,(R Z7016 u99 99),Z3447,Z3447⟩⟩,⟨⟨Z606,(R (R Z4778 u12 12) u76 76),Z606,Z606⟩,⟨Z1751,Z5308,Z1751,Z1751⟩,⟨(R u116 Z2640 116),Z6420,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,(R Z7253 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4878 u12 12) u76 76) u109 109),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1942,(R Z5572 u93 93),Z1942,Z1942⟩,⟨(R u120 Z2855 120),Z6732,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3882,Z7572,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4225 u48 48),(R (R Z7782 u31 31) u104 104),(R Z190 u84 84)⟩,⟨Z1210,(R Z5022 u48 48),Z1210,Z1210⟩,⟨Z2209,(R Z5762 u109 109),Z2209,Z2209⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6885,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4636 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,(R (R Z5227 u93 93) u109 109),Z1585,Z1585⟩,⟨(R Z2423 u48 48),Z6100,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3524,(R Z7074 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z667,(R (R (R Z4814 u12 12) u76 76) u93 93),Z667,Z667⟩,⟨Z1777,(R Z5466 u48 48),Z1777,Z1777⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6500 u31 31),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3741,(R (R Z7300 u80 80) u99 99),Z3741,Z3741⟩⟩,⟨⟨Z976,(R Z4910 u84 84),Z976,Z976⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6754 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z3984 u12 12) u76 76),(R Z7607 u104 104),(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4028 u12 12) u76 76),(R Z7691 u28 28),(R u65 Z21 65)⟩,⟨Z1078,(R Z4958 u109 109),Z1078,Z1078⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6808 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z290,(R Z4399 u93 93),Z290,Z290⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5069 u84 84),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2256,(R (R Z5821 u48 48) u109 109),Z2256,Z2256⟩,⟨Z3357,Z6924,Z3357,Z3357⟩⟩,⟨⟨Z447,(R (R Z4742 u12 12) u76 76),Z447,Z447⟩,⟨Z1659,Z5254,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6236 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z7148,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4840 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1860 116),(R Z5521 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2771,(R Z6604 u99 99),Z2771,Z2771⟩,⟨Z3809,(R Z7382 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R (R (R Z7734 u28 28) u31 31) u99 99),(R u1 Z39 1)⟩,⟨Z1118,(R Z4984 u48 48),Z1118,Z1118⟩,⟨Z2151,Z5700,Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6841 u28 28) u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4516,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,(R (R Z5140 u84 84) u109 109),Z1384,Z1384⟩,⟨(R Z2293 u76 76),Z5960,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3415,(R Z6985 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1724,Z5281,Z1724,Z1724⟩,⟨(R u116 Z2589 116),(R (R Z6312 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3651,(R Z7199 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1920,(R Z5547 u93 93),Z1920,Z1920⟩,⟨(R u126 Z2816 126),Z6700,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,(R (R Z7449 u28 28) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4123 u84 84),(R Z7756 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5005 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u122 122),(R Z5732 u48 48),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3201 126),(R (R Z6864 u99 99) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4575,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5181 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z7030 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z620,(R (R (R Z4799 u12 12) u76 76) u93 93),Z620,Z620⟩,⟨Z1756,(R Z5425 u93 93),Z1756,Z1756⟩,⟨Z2652,Z6440,Z2652,Z2652⟩,⟨Z3712,(R Z7265 u99 99),Z3712,Z3712⟩⟩,⟨⟨Z926,(R (R (R Z4884 u12 12) u48 48) u76 76),Z926,Z926⟩,⟨Z1956,(R Z5582 u93 93),Z1956,Z1956⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7589 u28 28),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4316 u93 93),(R Z7799 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5031 u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2219,(R Z5769 u48 48),Z2219,Z2219⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4653 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5231 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2449 u109 109),Z6124,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3531,(R Z7097 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R (R Z4818 u12 12) u76 76) u93 93) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1790,(R (R Z5481 u48 48) u109 109),Z1790,Z1790⟩,⟨Z2735,Z6524,Z2735,Z2735⟩,⟨Z3757,(R Z7325 u99 99),Z3757,Z3757⟩⟩,⟨⟨Z1023,(R Z4915 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5610 u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),(R Z6759 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4002 u12 12) u76 76),(R Z7617 u99 99),(R (R Z4002 u12 12) u76 76),(R (R Z4002 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u12 12) u76 76),(R Z7633 u28 28),(R u1 Z6 1)⟩,⟨Z1041,Z4925,Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R Z5628 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),Z6773,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4343 u48 48),(R (R Z7818 u99 99) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5038 u48 48),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R Z5790 u109 109),Z2234,Z2234⟩,⟨Z3324,Z6895,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z415 65),Z4679,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5239 u109 109),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2486,Z6184,Z2486,Z2486⟩,⟨Z3548,Z7112,Z3548,Z3548⟩⟩,⟨⟨Z705,(R (R (R Z4824 u12 12) u76 76) u93 93),Z705,Z705⟩,⟨Z1822,Z5494,Z1822,Z1822⟩,⟨(R Z2744 u61 61),(R Z6548 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3780,Z7347,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4036 u12 12) u76 76),(R Z7701 u31 31),(R u65 Z27 65)⟩,⟨(R Z1097 u18 18),(R Z4969 u93 93),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u57 Z2099 57),(R Z5665 u48 48),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3032 57),Z6814,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z295,(R Z4439 u109 109),Z295,Z295⟩,⟨Z1361,(R (R Z5111 u84 84) u93 93),Z1361,Z1361⟩,⟨Z2273,(R Z5838 u48 48),Z2273,Z2273⟩,⟨Z3376,(R (R Z6937 u31 31) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4749 u12 12) u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u1 Z1675 1),(R Z5261 u48 48),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),(R Z6256 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,(R Z7158 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4845 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1879,(R Z5528 u93 93),Z1879,Z1879⟩,⟨(R u62 Z2789 62),(R Z6632 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3833,(R (R Z7413 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4091 u109 109),(R (R Z7741 u28 28) u99 99),(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),Z4991,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,Z5712,Z2162,Z2162⟩,⟨Z3116,(R Z6848 u31 31),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z324 71),(R Z4528 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1390,(R (R Z5149 u84 84) u109 109),Z1390,Z1390⟩,⟨(R Z2319 u61 61),Z5984,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3427,(R Z6995 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4770 u12 12) u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1739,(R Z5292 u48 48),Z1739,Z1739⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6340 u80 80),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,⟨Z3668,Z7232,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R (R (R Z5559 u48 48) u93 93) u109 109),Z1925,Z1925⟩,⟨(R u63 Z2839 63),(R Z6716 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3875,(R (R Z7463 u80 80) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4197 u93 93),(R (R Z7769 u31 31) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1187,Z5012,Z1187,Z1187⟩,⟨Z2194,Z5748,Z2194,Z2194⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6870,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4607,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1504 62),Z5211,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2394 126),Z6056,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3503,(R Z7059 u31 31),Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4804 u12 12) u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1762,Z5444,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6464,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3727,(R Z7278 u104 104),Z3727,Z3727⟩⟩,⟨⟨Z943,(R (R Z4892 u12 12) u76 76),Z943,Z943⟩,⟨Z1969,Z5594,Z1969,Z1969⟩,⟨(R u57 Z2933 57),Z6744,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z3974 u12 12) u76 76),(R Z7594 u28 28),(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7648 u28 28),(R u1 Z14 1)⟩,⟨Z1056,(R Z4930 u48 48),Z1056,Z1056⟩,⟨(R u71 Z2023 71),(R Z5636 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6783 u28 28) u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z267,Z4356,(R (R Z7824 u99 99) u104 104),Z267⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5047,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2239 u99 99),(R Z5797 u48 48),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4734 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1641,Z5243,Z1641,Z1641⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6200 u31 31),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3575,(R (R Z7128 u28 28) u31 31),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z5509 u93 93),Z1829,Z1829⟩,⟨Z2758,(R Z6568 u28 28),Z2758,Z2758⟩,⟨Z3787,(R Z7359 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4044 u12 12) u76 76),(R Z7712 u99 99),(R u65 Z31 65)⟩,⟨(R Z1102 u18 18),(R Z4974 u93 93),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2123 121),(R (R Z5680 u48 48) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6831,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4471,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5121 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2280,Z5858,Z2280,Z2280⟩,⟨Z3384,(R (R Z6941 u80 80) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z484,(R (R (R Z4755 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6272,Z2560,Z2560⟩,⟨Z3635,(R Z7164 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z811,(R (R (R Z4851 u12 12) u76 76) u109 109),Z811,Z811⟩,⟨Z1895,(R Z5536 u93 93),Z1895,Z1895⟩,⟨(R u126 Z2803 126),(R Z6652 u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3854,(R Z7428 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4096 u48 48),(R Z7745 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1148 7),Z4996,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2167,(R Z5718 u48 48),Z2167,Z2167⟩,⟨(R u62 Z3191 62),(R Z6852 u31 31),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4539,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1421 90),(R Z5163 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2354 62),Z6000,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z7003 u31 31),Z3443,Z3443⟩⟩,⟨⟨Z545,(R (R Z4774 u12 12) u76 76),Z545,Z545⟩,⟨Z1746,Z5298,Z1746,Z1746⟩,⟨(R Z2634 u52 52),(R Z6409 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3691,(R (R Z7250 u28 28) u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4874 u12 12) u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1931,(R (R Z5564 u93 93) u109 109),Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z6725,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3879,(R (R Z7474 u80 80) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z164,Z4212,(R (R Z7776 u31 31) u99 99),Z164⟩,⟨(R Z1205 u56 56),Z5017,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,Z5757,Z2204,Z2204⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6878,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4627 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1516 62),(R Z5222 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2413 63),Z6080,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3519,Z7064,Z3519,Z3519⟩⟩,⟨⟨Z656,(R (R Z4809 u12 12) u76 76),Z656,Z656⟩,⟨Z1768,Z5448,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6476 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3737,(R (R Z7297 u28 28) u80 80),Z3737,Z3737⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4907 u84 84) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u104 104),(R Z5600 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6749 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z7600 u31 31) u104 104),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4024 u12 12) u48 48) u76 76),(R Z7667 u99 99),(R u1 Z18 1)⟩,⟨(R Z1074 u93 93),Z4935,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5654,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3018,(R (R Z6788 u80 80) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z287,(R (R Z4393 u48 48) u93 93),Z7839,Z287⟩,⟨(R u121 Z1277 121),(R Z5062 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2244,(R (R Z5817 u48 48) u109 109),Z2244,Z2244⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4739 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5251 u48 48),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u57 Z2509 57),(R Z6216 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7139 u31 31),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4836 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1844 u52 52),(R (R Z5514 u48 48) u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2767,(R (R Z6584 u31 31) u104 104),Z2767,Z2767⟩,⟨Z3805,Z7373,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z35,(R Z4067 u93 93),Z7720,Z35⟩,⟨Z1112,Z4980,Z1112,Z1112⟩,⟨Z2138,(R Z5691 u48 48),Z2138,Z2138⟩,⟨Z3071,Z6835,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z315 7),Z4490,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1374,(R Z5132 u84 84),Z1374,Z1374⟩,⟨(R Z2290 u76 76),Z5950,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z493,(R (R (R Z4759 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨(R Z1706 u99 99),Z5273,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z6300 u80 80),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3645,(R (R Z7195 u80 80) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4855 u12 12) u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1903,(R (R Z5544 u48 48) u93 93),Z1903,Z1903⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6676 u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3861,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4116,(R (R Z7751 u28 28) u99 99),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1165 71),Z5002,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,(R Z5727 u109 109),Z2177,Z2177⟩,⟨(R u126 Z3195 126),Z6859,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4560 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5170 u84 84) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2367 62),Z6016,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3458,(R Z7022 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z609,(R (R Z4779 u12 12) u76 76),Z609,Z609⟩,⟨Z1752,(R Z5419 u93 93),Z1752,Z1752⟩,⟨(R u116 Z2643 116),(R Z6424 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3707,(R Z7259 u31 31),Z3707,Z3707⟩⟩,⟨⟨Z919,(R (R (R Z4879 u12 12) u76 76) u109 109),Z919,Z919⟩,⟨Z1943,(R Z5573 u93 93),Z1943,Z1943⟩,⟨(R u120 Z2857 120),(R Z6733 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3883,(R Z7578 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4232,(R Z7786 u31 31),(R (R Z191 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),Z5023,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2210,(R Z5764 u109 109),Z2210,Z2210⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6886 u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4644 u109 109),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1600 u93 93),(R (R Z5228 u48 48) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2432,Z6108,Z2432,Z2432⟩,⟨Z3525,(R (R Z7075 u80 80) u99 99),Z3525,Z3525⟩⟩,⟨⟨Z676,(R (R (R Z4815 u12 12) u76 76) u93 93),Z676,Z676⟩,⟨Z1787,Z5468,Z1787,Z1787⟩,⟨Z2719,(R Z6508 u99 99),Z2719,Z2719⟩,⟨Z3742,(R Z7301 u80 80),Z3742,Z3742⟩⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z4911 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z5604,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z3996 u12 12) u76 76) u93 93),Z7608,(R (R (R Z3996 u12 12) u76 76) u93 93),(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4030 u12 12) u76 76),(R (R Z7692 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z1079,(R Z4959 u48 48),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5658,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6810,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z291,(R Z4404 u93 93),Z291,Z291⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5071 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5823 u109 109),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3359,(R Z6925 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z458,(R (R (R Z4743 u12 12) u76 76) u109 109),Z458,Z458⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),Z6244,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R Z7152 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4841 u12 12) u76 76) u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1864 116),(R Z5522 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2772,(R Z6609 u104 104),Z2772,Z2772⟩,⟨Z3823,(R Z7383 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R (R Z7735 u28 28) u31 31),(R u1 Z40 1)⟩,⟨(R u82 Z1121 82),Z4985,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2157,Z5703,Z2157,Z2157⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6842 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4523 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1385,(R (R Z5141 u48 48) u84 84),Z1385,Z1385⟩,⟨(R Z2294 u76 76),Z5964,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3417,Z6986,Z3417,Z3417⟩⟩,⟨⟨Z519,(R (R (R Z4763 u12 12) u76 76) u84 84),Z519,Z519⟩,⟨Z1726,(R (R Z5285 u48 48) u109 109),Z1726,Z1726⟩,⟨(R u116 (R u82 Z2590 82) 116),(R (R Z6316 u31 31) u80 80),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,⟨Z3656,(R Z7217 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4861 u12 12) u48 48) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1921 u109 109),(R Z5549 u93 93),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z2818 126),Z6708,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,(R (R (R Z7454 u31 31) u80 80) u99 99),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4124 u84 84),(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5006,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),(R Z5733 u48 48),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3202 126),(R Z6865 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4576,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5185 u84 84),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 Z2388 126),Z6036,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R Z7046 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z621,(R (R Z4800 u12 12) u76 76),Z621,Z621⟩,⟨Z1758,Z5432,Z1758,Z1758⟩,⟨Z2657,Z6448,Z2657,Z2657⟩,⟨Z3713,(R Z7267 u104 104),Z3713,Z3713⟩⟩,⟨⟨Z938,(R (R (R Z4885 u12 12) u48 48) u76 76),Z938,Z938⟩,⟨Z1957,Z5587,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6740,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R Z3903 u84 84),(R (R Z7590 u28 28) u99 99),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4328,(R Z7800 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5032 u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2221,(R Z5770 u48 48),Z2221,Z2221⟩,⟨Z3319,(R Z6891 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z395 1),(R Z4654 u48 48),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1604 u127 127),(R Z5233 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6136 u31 31),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3534,(R Z7100 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R (R Z4819 u12 12) u48 48) u76 76) u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1791,(R Z5482 u109 109),Z1791,Z1791⟩,⟨Z2738,Z6532,Z2738,Z2738⟩,⟨Z3763,Z7326,Z3763,Z3763⟩⟩,⟨⟨Z1027,(R Z4917 u84 84),Z1027,Z1027⟩,⟨(R u7 Z1990 7),(R Z5618 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z6760,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4003 u12 12) u76 76),(R Z7618 u104 104),(R (R Z4003 u12 12) u76 76),(R (R Z4003 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34422 ok34422)
