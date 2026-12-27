import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s22268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634112146776456478760) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 7305658325498614562824) (lf 11879702695) (lf 11879702695)) (lf 1558295504352788506) (lf 3506539)) (node (node (lf 7526974222789667537028) (lf 819754094939258932) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120705077) (lf 8191029990041315360788) (lf 8120705077) (lf 8120705077)) (lf 9076870068535266394310) (lf 1116992772475125814)) (node (node (lf 10404098780955983101962) (lf 1008906378800791606) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1477229061658411016) (lf 7674737340853250474026) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 811059) (lf 12214632502)) (node (node (lf 810742502000967812) (lf 9150639020528540401750) (lf 810742502000967812) (lf 810742502000967812)) (lf 123709085556881) (lf 3490077) (lf 7084360458003596869660))) (node (node (node (lf 1597603) (lf 8264961094718503436332) (lf 1597603) (lf 1597603)) (node (lf 106114751783081) (lf 7674728314962298044424) (lf 106114751783081) (lf 106114751783081)) (lf 122610245099727) (lf 3473785)) (node (node (lf 1695919) (lf 8633995059783214399540) (lf 1695919) (lf 1695919)) (node (lf 1499311) (lf 8191246163922941165590) (lf 1499311) (lf 1499311)) (lf 61030076604459) (lf 117658213859356)) (node (node (lf 88521223348365) (lf 963875880085143616) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478226456714) (lf 8191291225207982391364) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147479) (lf 13691027532)) (node (node (lf 1384489) (lf 1117015860944076896) (lf 1384489) (lf 1384489)) (lf 14698569923) (lf 3473717) (lf 864776897073512476))) (node (node (node (lf 73735) (lf 8265060173910305767468) (lf 73735) (lf 73735)) (node (lf 12282405043) (lf 8191327221019652587528) (lf 12282405043) (lf 12282405043)) (lf 123709958062240) (lf 3506559)) (node (node (lf 10805715081) (lf 8486511179185817124916) (lf 10805715081) (lf 10805715081)) (node (lf 14161600707) (lf 1044949473497317408) (lf 14161600707) (lf 14161600707)) (lf 62129856929895) (lf 126455112319016)) (node (node (lf 123708011454621) (lf 9150639008433912496192) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027432133) (lf 1044957173300052048) (lf 14027432133) (lf 14027432133)) (lf 1693419988264583256) (lf 131956025983066)) (node (node (lf 1044931881915957384) (lf 5534653800828964536328) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 52232641372183) (lf 3391821) (lf 7084324435803647606824))) (node (node (node (lf 221195) (lf 8634085127377715462188) (lf 221195) (lf 221195)) (node (lf 12148162724) (lf 7969741114352389636108) (lf 12148162724) (lf 12148162724)) (lf 1603345245796859940) (lf 1106020)) (node (node (lf 1220629) (lf 864791190724673590) (lf 1220629) (lf 1220629)) (node (lf 963883583311200390) (lf 8191147093527231856678) (lf 963883583311200390) (lf 963883583311200390)) (lf 202317723713584) (lf 100067638165556)) (node (node (lf 8338730055520019054755) (lf 8486484176279750525014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13893198023) (lf 3482023) (lf 136355548954736)) (node (node (lf 11068316686594672508964) (lf 7674521149379438624776) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 1777753) (lf 3440993) (lf 7527136365566029725736)))) (node (node (node (node (lf 1138821) (lf 7527082324569524437036) (lf 1138821) (lf 1138821)) (node (lf 1433771) (lf 1044926382142177288) (lf 1433771) (lf 1433771)) (lf 122060489244826) (lf 3441009)) (node (node (lf 253969) (lf 8043645206227906461748) (lf 253969) (lf 253969)) (node (lf 1405189058732654632) (lf 1044943975133790228) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 9076870068535266164902) (lf 136348770959460)) (node (node (lf 981870491076804746) (lf 1035927976699265078) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 99740291233317385788735498) (lf 7674737344151785357360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023635) (lf 136351656640566)) (node (node (lf 88858040197222780681601030) (lf 8634085152666482901082) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1080978823360118928) (lf 3260711) (lf 810733701544968220))) (node (node (node (lf 4630585349) (lf 9150404810258172526636) (lf 4630585349) (lf 4630585349)) (node (lf 132503030833321) (lf 8781532959386884407304) (lf 132503030833321) (lf 132503030833321)) (lf 123160269340878) (lf 3375485)) (node (node (lf 2214731789) (lf 8265105214304626065460) (lf 2214731789) (lf 2214731789)) (node (lf 4362575905) (lf 8191327228716233981974) (lf 4362575905) (lf 4362575905)) (lf 16040943819) (lf 128653330300956)) (node (node (lf 87971467526284) (lf 8265123235300205346880) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535388921925) (lf 7969930297422576746566) (lf 44535388921925) (lf 44535388921925)) (lf 974903) (lf 136353133035596)) (node (node (lf 26940786647049) (lf 9150639026026098540640) (lf 26940786647049) (lf 26940786647049)) (lf 14161584277) (lf 3227961) (lf 9150449837458353291292))) (node (node (node (lf 1122439) (lf 8043744281021662281772) (lf 1122439) (lf 1122439)) (node (lf 1499315) (lf 1071984263790706696) (lf 1499315) (lf 1499315)) (lf 6913040483) (lf 11543830572)) (node (node (lf 14027071633) (lf 1035926877187637300) (lf 14027071633) (lf 14027071633)) (node (lf 8338874188302428700867) (lf 8191147092427720228900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449927759) (lf 98967589650476)) (node (node (lf 123158188531868) (lf 8265123241897275113548) (lf 123158188531868) (lf 123158188531868)) (lf 1695823) (lf 16712122584) (lf 128657893703776)) (node (node (lf 90068884478223274941366282) (lf 7305541231908302716936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122610110881991) (lf 3342673) (lf 8486276985408123666472))) (node (node (node (lf 1269899) (lf 1053936877919043628) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 7674638245168773726220) (lf 1499191) (lf 1499191)) (lf 13208400242012121219142) (lf 15704612970)) (node (node (lf 12147990677) (lf 918834386253217846) (lf 12147990677) (lf 12147990677)) (node (lf 5436399685) (lf 7674737338654227218470) (lf 5436399685) (lf 5436399685)) (lf 16175194289) (lf 119858847760436)) (node (node (lf 55528894308389) (lf 1008923970986836054) (lf 55528894308389) (lf 55528894308389)) (lf 16040714439) (lf 3293449) (lf 9150341751067296202780)) (node (node (lf 11611234469) (lf 8781325793804024987656) (lf 11611234469) (lf 11611234469)) (lf 8120967257) (lf 3391845) (lf 8265060171711282511912)))) (node (node (node (node (lf 1204359) (lf 810742497637990444) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 1044928581165465608) (lf 1450033) (lf 1450033)) (lf 53332690034775) (lf 3359091)) (node (node (lf 1187979) (lf 8633941016587685855284) (lf 1187979) (lf 1187979)) (node (lf 4362575925) (lf 7969732112650693017622) (lf 4362575925) (lf 4362575925)) (lf 136904835915945) (lf 1117021359777448042)) (node (node (lf 18143888187405) (lf 7896125303430559924288) (lf 18143888187405) (lf 18143888187405)) (node (lf 129206375243971) (lf 1044949474571059248) (lf 129206375243971) (lf 129206375243971)) (lf 1728691) (lf 123158187999296)) (node (node (lf 127005338443943) (lf 1080983764853358682) (lf 127005338443943) (lf 127005338443943)) (lf 6107619411) (lf 3391789) (lf 7084369465202851627036))) (node (node (node (lf 11074084997) (lf 8265006130714777223212) (lf 11074084997) (lf 11074084997)) (node (lf 132503030800529) (lf 1044943974328483848) (lf 132503030800529) (lf 132503030800529)) (lf 1585320401457315872) (lf 3473789)) (node (node (lf 3288473609) (lf 9150548929844295155764) (lf 3288473609) (lf 3288473609)) (node (lf 12953452704) (lf 7969885237237047148570) (lf 12953452704) (lf 12953452704)) (lf 1974507) (lf 98967321215016)) (node (node (lf 2080595991) (lf 1008911876358930496) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920104516) (lf 8191327255104513048646) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16712130791) (lf 126458199326806)) (node (node (lf 128104984289447) (lf 1080992560946430052) (lf 128104984289447) (lf 128104984289447)) (lf 118761350267028) (lf 3408193) (lf 1008892085149630492))) (node (node (node (lf 9740061023700435124228) (lf 9150548925446248644652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466515) (lf 7969669056758351577100) (lf 1466515) (lf 1466515)) (lf 15504007363) (lf 12214919222)) (node (node (lf 10134659219) (lf 8855473082258443518004) (lf 10134659219) (lf 10134659219)) (node (lf 13758931077) (lf 7674737337554715590692) (lf 13758931077) (lf 13758931077)) (lf 1080995317913796814) (lf 117659287601196)) (node (node (lf 11208532131) (lf 1080976068271964236) (lf 11208532131) (lf 11208532131)) (lf 5302214727) (lf 210014640652382) (lf 15704342628)) (node (node (lf 1417261) (lf 1044916486537379848) (lf 1417261) (lf 1417261)) (lf 122609976631495) (lf 3342681) (lf 7896017203845363302440))) (node (node (node (lf 42334217805837) (lf 9150620983040286703660) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 7674737324360576057356) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 131407277777123) (lf 819747500218302504)) (node (node (lf 10256632915856606773254) (lf 8486466144289054965814) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5436399625) (lf 8191291208715307974694) (lf 5436399625) (lf 5436399625)) (lf 132506789224625) (lf 128654940913716)) (node (node (lf 99517413499043) (lf 1035945568885309526) (lf 99517413499043) (lf 99517413499043)) (lf 6510223437) (lf 3293455) (lf 7527046286976412385308)) (node (node (lf 11611185293) (lf 7969687068957837836296) (lf 11611185293) (lf 11611185293)) (lf 136904298930391) (lf 3539301) (lf 8265105207707556298792)))) (node (node (node (node (lf 1335435) (lf 9150395803058917769260) (lf 1335435) (lf 1335435)) (node (lf 62126769446953) (lf 7969786148149640167432) (lf 62126769446953) (lf 62126769446953)) (lf 6376054815) (lf 3375481)) (node (node (lf 1433739) (lf 8043699249423435006004) (lf 1433739) (lf 1433739)) (node (lf 4094074909) (lf 7674728322658879438870) (lf 4094074909) (lf 4094074909)) (lf 136355080093864) (lf 94568469331996)) (node (node (lf 10478020867438799912972) (lf 8633995066380284166208) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129207314800843) (lf 8191246189211708604484) (lf 129207314800843) (lf 129207314800843)) (lf 958517) (lf 131954281152576)) (node (node (lf 8486285992611741450374) (lf 9150639022727563657306) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1728659) (lf 3211569) (lf 7527136358968959959068))) (node (node (node (lf 13221601413) (lf 8855301941074556616748) (lf 13221601413) (lf 13221601413)) (node (lf 8855301943827497320592) (lf 7969930263337716285448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123710025179297) (lf 3383707)) (node (node (lf 9731940489) (lf 8634058110177997701172) (lf 9731940489) (lf 9731940489)) (node (lf 13624713411) (lf 8781650062872800903194) (lf 13624713411) (lf 13624713411)) (lf 1974445) (lf 117659019165736)) (node (node (lf 53330676293661) (lf 1053947873035321408) (lf 53330676293661) (lf 53330676293661)) (node (lf 14027432139) (lf 1071984267951456326) (lf 14027432139) (lf 14027432139)) (lf 16577781943) (lf 123159932829786)) (node (node (lf 128104984289417) (lf 9150666050922397696102) (lf 128104984289417) (lf 128104984289417)) (lf 52232775721031) (lf 3424585) (lf 1080949679992897564))) (node (node (node (lf 92368171745412) (lf 8855419034664868462636) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094074917) (lf 7969732107153134878732) (lf 4094074917) (lf 4094074917)) (lf 1053968771877191842) (lf 13691314252)) (node (node (lf 10403111059) (lf 9150666023434607001652) (lf 10403111059) (lf 10403111059)) (node (lf 118211393151171) (lf 8191264186018032074788) (lf 118211393151171) (lf 118211393151171)) (lf 1076488969238724782) (lf 126455380754476)) (node (node (lf 11476983971) (lf 9150639015030982262860) (lf 11476983971) (lf 11476983971)) (lf 14027448523) (lf 3187075) (lf 131956831289446)) (node (node (lf 33538124898341) (lf 6493929528659879837704) (lf 33538124898341) (lf 33538124898341)) (lf 9076798002144061571222) (lf 3473755) (lf 8043600163634562908200))) (node (node (node (lf 95118293049477) (lf 7527091336166825705524) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362526761) (lf 8191291194421656813580) (lf 4362526761) (lf 4362526761)) (lf 131407143526567) (lf 1116987274648551468)) (node (node (lf 117657878806662) (lf 8265123229802647207990) (lf 117657878806662) (lf 117657878806662)) (node (lf 5973254153) (lf 8781650069469870669862) (lf 5973254153) (lf 5973254153)) (lf 974947) (lf 112162400469046)) (node (node (lf 99517413499013) (lf 8634112172065223917654) (lf 99517413499013) (lf 99517413499013)) (lf 101553901350691461298487312) (lf 3293463) (lf 8486276978811053899804)) (node (node (lf 3288719399) (lf 7305649318299359805448) (lf 3288719399) (lf 3288719399)) (lf 52232909905995) (lf 3359083) (lf 8486511172588747358248))))) (node (node (node (node (node (lf 286725) (lf 9150638995239772962856) (lf 286725) (lf 286725)) (node (lf 1450159) (lf 7674593206973476683784) (lf 1450159) (lf 1450159)) (lf 122610245066907) (lf 3285391)) (node (node (lf 7527046280383705464964) (lf 9150404814656219037748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120606761) (lf 8191237155624174780436) (lf 8120606761) (lf 8120606761)) (lf 9076870068535266394278) (lf 105562176782400)) (node (node (lf 10537361555) (lf 8486511180285328752694) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 8191291210914331230250) (lf 1663051) (lf 1663051)) (lf 679987) (lf 126456051843126)) (node (node (lf 810742502202318980) (lf 9150666042126304673878) (lf 810742502202318980) (lf 810742502202318980)) (lf 132506252353681) (lf 3522845) (lf 7527082315773431414812))) (node (node (node (lf 7158066364012550996100) (lf 819749696892747820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849705) (lf 7969876220142187741192) (lf 132503030849705) (lf 132503030849705)) (lf 1008928926708973774) (lf 3506553)) (node (node (lf 927837190414745734) (lf 8855355988668131672116) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12886393006) (lf 7969930271034297679894) (lf 12886393006) (lf 12886393006)) (lf 1630363545429098570) (lf 123155772080156)) (node (node (lf 87971467575444) (lf 8634040102376557953088) (lf 87971467575444) (lf 87971467575444)) (node (lf 8634058123378647646346) (lf 1044949475913236548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147447) (lf 126457528238156)) (node (node (lf 3288670247) (lf 8634112177562782056544) (lf 3288670247) (lf 3288670247)) (lf 14698569875) (lf 3522869) (lf 8486367050803601473564))) (node (node (node (lf 188423) (lf 8486421102795223040044) (lf 188423) (lf 188423)) (node (lf 1482931) (lf 1044953869933281288) (lf 1482931) (lf 1482931)) (lf 123709957996704) (lf 1105931)) (node (node (lf 11879456905) (lf 8634085131775761973300) (lf 11879456905) (lf 11879456905)) (node (lf 15235342531) (lf 8191327234213792120864) (lf 15235342531) (lf 15235342531)) (lf 7584211051) (lf 128654135607336)) (node (node (lf 123708011454609) (lf 8265105227498765598796) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027432077) (lf 8781650092559614853200) (lf 14027432077) (lf 14027432077)) (lf 136905775456473) (lf 136354072559706)) (node (node (lf 1044931881915941000) (lf 5682227753418909384712) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 103367511432038939215151174) (lf 3440973) (lf 7895981175048344272936))) (node (node (node (lf 352267) (lf 8855446056262632734764) (lf 352267) (lf 352267)) (node (lf 12148162708) (lf 7231889365801174908940) (lf 12148162708) (lf 12148162708)) (lf 1892455) (lf 1138788)) (node (node (lf 10537312403) (lf 8486367065097252634678) (lf 10537312403) (lf 10537312403)) (node (lf 1035941177349128326) (lf 1044931881713664038) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657386792661942320) (lf 105565196386356)) (node (node (lf 1351717) (lf 8634058128869695373398) (lf 1351717) (lf 1351717)) (lf 14966972619) (lf 3178761) (lf 6346436651858344083484)) (node (node (lf 11068316684945203691532) (lf 7969669054559328321544) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6510288983) (lf 3490145) (lf 7896071247040891846696)))) (node (node (node (node (lf 1204357) (lf 7896017206044386557996) (lf 1204357) (lf 1204357)) (node (lf 1433767) (lf 6494019600652427411464) (lf 1433767) (lf 1433767)) (lf 122060489179290) (lf 3457393)) (node (node (lf 385041) (lf 8265006135112823734324) (lf 385041) (lf 385041)) (node (lf 1466523) (lf 8191291198819703324692) (lf 1466523) (lf 1466523)) (lf 9076870067985174806694) (lf 1053968765702455398)) (node (node (lf 1286173) (lf 1053942375477182518) (lf 1286173) (lf 1286173)) (node (lf 113813212455107) (lf 7969885249331675054128) (lf 113813212455107) (lf 113813212455107)) (lf 2023603) (lf 112163071557696)) (node (node (lf 88859811120685952419553286) (lf 8855446081551400173658) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1080987069898670224) (lf 3309863) (lf 8486313007608072929308))) (node (node (node (lf 2483200005) (lf 7527136367765052981292) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607917) (lf 7674737322161552801800) (lf 132504104607917) (lf 132504104607917)) (lf 122610177982670) (lf 3391869)) (node (node (lf 3288473613) (lf 963869283015376948) (lf 3288473613) (lf 3288473613)) (node (lf 4362477601) (lf 1044953870872805398) (lf 4362477601) (lf 4362477601)) (lf 16040943787) (lf 131951865233436)) (node (node (lf 2214846491) (lf 981890278594658368) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 8191291226307494019142) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 119861129461846)) (node (node (lf 3288670217) (lf 9150666047623862812768) (lf 3288670217) (lf 3288670217)) (lf 14564237461) (lf 3277113) (lf 918820092602056732))) (node (node (node (lf 1237127) (lf 8265105209906579554348) (lf 1237127) (lf 1237127)) (node (lf 12282388643) (lf 7231799293808627335180) (lf 12282388643) (lf 12282388643)) (lf 7181475939) (lf 12080701492)) (node (node (lf 14027202705) (lf 1053941275965554740) (lf 14027202705) (lf 14027202705)) (node (lf 1613893) (lf 1044931881579446308) (lf 1613893) (lf 1613893)) (lf 7449927727) (lf 100067101294636)) (node (node (lf 123158188531856) (lf 8634058123372137234508) (lf 123158188531856) (lf 123158188531856)) (lf 5436465227) (lf 136905708339416) (lf 131956428636256)) (node (node (lf 11611234467) (lf 7453115184498247565320) (lf 11611234467) (lf 11611234467)) (lf 135804653084887) (lf 3408215) (lf 8633850937998068514856))) (node (node (node (lf 1400971) (lf 1116987273641754668) (lf 1400971) (lf 1400971)) (node (lf 3691405335) (lf 1044931879968833548) (lf 3691405335) (lf 3691405335)) (lf 13208400242012121219110) (lf 16107233392)) (node (node (lf 12147925125) (lf 8633995060882726027318) (lf 12147925125) (lf 12147925125)) (node (lf 5973270597) (lf 7969885243834116915238) (lf 5973270597) (lf 5973270597)) (lf 16175145169) (lf 123157382692916)) (node (node (lf 55528894341157) (lf 8486511197877514797142) (lf 55528894341157) (lf 55528894341157)) (lf 16040845519) (lf 3195149) (lf 6641602571436743295004)) (node (node (lf 97318390243469) (lf 5903651732698609958920) (lf 97318390243469) (lf 97318390243469)) (lf 1549304248956297302) (lf 3424613) (lf 918826689671823400)))) (node (node (node (node (lf 1335431) (lf 8486313016404165951532) (lf 1335431) (lf 1335431)) (node (lf 35737416605737) (lf 7231916385199915925512) (lf 35737416605737) (lf 35737416605737)) (lf 6510338139) (lf 3424627)) (node (node (lf 1187975) (lf 8855301945472603127860) (lf 1187975) (lf 1187975)) (node (lf 4362575917) (lf 7305703369191469744150) (lf 4362575917) (lf 4362575917)) (lf 136905372803241) (lf 1117024658043895920)) (node (node (lf 10478020867438799962132) (lf 8043699256020504772672) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129207314784459) (lf 8781650074967428808752) (lf 129207314784459) (lf 129207314784459)) (lf 135255098540210) (lf 12885721152)) (node (node (lf 127005875314855) (lf 1117012562409193562) (lf 127005875314855) (lf 127005875314855)) (lf 1761491) (lf 3457325) (lf 7527091322972686172188))) (node (node (node (lf 13221568645) (lf 864785693166534700) (lf 13221568645) (lf 13221568645)) (node (lf 132504104607889) (lf 8781541966586139164680) (lf 132504104607889) (lf 132504104607889)) (lf 1585320401457250336) (lf 3506557)) (node (node (lf 5435957257) (lf 8265123228703135580212) (lf 5435957257) (lf 5435957257)) (node (lf 1597507) (lf 7969930273233320935450) (lf 1597507) (lf 1597507)) (lf 1925325) (lf 100066832859176)) (node (node (lf 6375596059) (lf 8486511185782886891584) (lf 6375596059) (lf 6375596059)) (node (lf 1495237412451287052) (lf 1044953874094030918) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130775) (lf 128657222615126)) (node (node (lf 97318121808009) (lf 1117021358502264932) (lf 97318121808009) (lf 97318121808009)) (lf 14094467220) (lf 3547567) (lf 8486511165991677591580))) (node (node (node (lf 756683911430455428) (lf 8265123224305089069100) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1482805) (lf 6272586616372495335436) (lf 1482805) (lf 1482805)) (lf 15504007331) (lf 12214255627)) (node (node (lf 10403094675) (lf 9150620987438333214772) (lf 10403094675) (lf 10403094675)) (node (lf 112163408068740) (lf 7969885242734605287460) (lf 112163408068740) (lf 112163408068740)) (lf 1080995317913796782) (lf 119858310889516)) (node (node (lf 11476967587) (lf 1117004865827799116) (lf 11476967587) (lf 11476967587)) (lf 7449731147) (lf 25636552814) (lf 16107044964)) (node (node (lf 26941055131685) (lf 5682272789415183171592) (lf 26941055131685) (lf 26941055131685)) (lf 135804653068487) (lf 3359067) (lf 8043591156435308150824))) (node (node (node (lf 80999653353768227677749252) (lf 9150638997438796218412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362526773) (lf 7969885229540465754124) (lf 4362526773) (lf 4362526773)) (lf 135805726957799) (lf 963862688294420520)) (node (node (lf 10256777031044682629126) (lf 8634040096878999814198) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5973270537) (lf 1044949473899970598) (lf 5973270537) (lf 5973270537)) (lf 1085498367650955440) (lf 131953475846196)) (node (node (lf 99517413531813) (lf 1053959967663226966) (lf 99517413531813) (lf 99517413531813)) (lf 7583965261) (lf 3162391) (lf 7895981168451274506268)) (node (node (lf 792728653582860428) (lf 6125039683181291503624) (lf 792728653582860428) (lf 792728653582860428)) (lf 16711950553) (lf 3359079) (lf 963862685945610280)))) (node (node (node (node (lf 1597579) (lf 7084369473998944649260) (lf 1597579) (lf 1597579)) (node (lf 91880723694654925561987088) (lf 1044931879700398088) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 123710025195735) (lf 3408249)) (node (node (lf 1695883) (lf 8265060178308352278580) (lf 1695883) (lf 1695883)) (node (lf 4094009373) (lf 1044942875756363798) (lf 4094009373) (lf 4094009373)) (lf 1117024664621465768) (lf 98966515908636)) (node (node (lf 88521223397525) (lf 9150503900445091135552) (lf 88521223397525) (lf 88521223397525)) (node (lf 129207314768067) (lf 1044943978355015748) (lf 129207314768067) (lf 129207314768067)) (lf 2023543) (lf 136352327729216)) (node (node (lf 8486322021408760414342) (lf 9150666044325327929434) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14698602707) (lf 3244337) (lf 7896071240443822080028))) (node (node (node (lf 11074183301) (lf 9150449846254446313516) (lf 11074183301) (lf 11074183301)) (node (lf 8855301943827363070096) (lf 8191291192222633558024) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 123710025113761) (lf 3408255)) (node (node (lf 10805715085) (lf 8855419039062914973748) (lf 10805715085) (lf 10805715085)) (node (lf 14161584323) (lf 7674737335355692335136) (lf 14161584323) (lf 14161584323)) (lf 1679533) (lf 119858042454056)) (node (node (lf 10625612834976808796176) (lf 1116998268758032448) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758980293) (lf 1044949476315889738) (lf 13758980293) (lf 13758980293)) (lf 16577650871) (lf 14630551642)) (node (node (lf 792726454291169416) (lf 9150666053121420951658) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232775720983) (lf 3457353) (lf 1116978477548732444))) (node (node (node (lf 92368641532038) (lf 9150566939844758159404) (lf 92368641532038) (lf 92368641532038)) (node (lf 3557072917) (lf 8191093036038052151308) (lf 3557072917) (lf 3557072917)) (lf 1603345245797105732) (lf 14362402902)) (node (node (lf 12013723795) (lf 7527136373262611120182) (lf 12013723795) (lf 12013723795)) (node (lf 127007486173379) (lf 7969930278730879074340) (lf 127007486173379) (lf 127007486173379)) (lf 1974385) (lf 128654404042796)) (node (node (lf 12013854883) (lf 9150666036628746534988) (lf 12013854883) (lf 12013854883)) (lf 14027448519) (lf 3252619) (lf 136354877866086)) (node (node (lf 24741897609229) (lf 7231799291609604079624) (lf 24741897609229) (lf 24741897609229)) (lf 9076770979996205891734) (lf 3490139) (lf 819747497869492264))) (node (node (node (lf 112710479093893) (lf 7896026217641687826484) (lf 112710479093893) (lf 112710479093893)) (node (lf 8120705079) (lf 1044949472155140108) (lf 8120705079) (lf 8120705079)) (lf 127008828350631) (lf 819754097288069172)) (node (node (lf 963870385950048390) (lf 981884781036519478) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5973352457) (lf 1044931881982099498) (lf 5973352457) (lf 5973352457)) (lf 974931) (lf 117659958689846)) (node (node (lf 810742502202319010) (lf 8855473100950141190230) (lf 810742502202319010) (lf 810742502202319010)) (lf 123709085573325) (lf 3326235) (lf 8633850931400998748188)) (node (node (lf 7449485359) (lf 7674584199774221926408) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275530) (lf 3391851) (lf 8855446054063609479208))))) (node (node (node (node (node (lf 286739) (lf 6715425585324827770924) (lf 286739) (lf 286739)) (node (lf 16040468655) (lf 7969741112153366380552) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3375473)) (node (node (lf 7527046286980976582794) (lf 7527136372163099492404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8120705065) (lf 7674737328758622568468) (lf 8120705065) (lf 8120705065)) (lf 8781695141208057757862) (lf 981902375571374166)) (node (node (lf 14698127515) (lf 8634085132875273601078) (lf 14698127515) (lf 14698127515)) (node (lf 58829979623499) (lf 1044953872214982698) (lf 58829979623499) (lf 58829979623499)) (lf 13651122103079349665842) (lf 128655075131446)) (node (node (lf 1368103) (lf 1008926170010091610) (lf 1368103) (lf 1368103)) (lf 1080987069898670284) (lf 3178785) (lf 7896017197248293535772))) (node (node (node (lf 872488965) (lf 8486322023603420708908) (lf 872488965) (lf 872488965)) (node (lf 132504104607919) (lf 8191237149027105013768) (lf 132504104607919) (lf 132504104607919)) (lf 123160269373654) (lf 3187075)) (node (node (lf 1187857) (lf 9150503893848021368884) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 8191291199919214952470) (lf 1581121) (lf 1581121)) (lf 1630363545429098538) (lf 10469802012)) (node (node (lf 87971467575436) (lf 8855401031261475225664) (lf 87971467575436) (lf 87971467575436)) (node (lf 8634058124478159274122) (lf 1044953873959813188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 974951) (lf 128656551526476)) (node (node (lf 26940786663433) (lf 8855473106447699329120) (lf 26940786663433) (lf 26940786663433)) (lf 14564352197) (lf 3178809) (lf 8633941003393546321948))) (node (node (node (lf 319495) (lf 8633995055385167888428) (lf 319495) (lf 319495)) (node (lf 12148170915) (lf 8781623031379431981064) (lf 12148170915) (lf 12148170915)) (lf 123709555343520) (lf 10470088732)) (node (node (lf 14026940553) (lf 8855446060660679245876) (lf 14026940553) (lf 14026940553)) (node (lf 14161633475) (lf 1044928583044513828) (lf 14161633475) (lf 14161633475)) (lf 7584211047) (lf 131952670539816)) (node (node (lf 105563922071696) (lf 963882477154910284) (lf 105563922071696) (lf 105563922071696)) (node (lf 13758931085) (lf 1071984268622544976) (lf 13758931085) (lf 13758931085)) (lf 136905708339416) (lf 15033204832)) (node (node (lf 1400875) (lf 6124949611188743929864) (lf 1400875) (lf 1400875)) (lf 103367511432038939215151126) (lf 3457357) (lf 8043555127638289121320))) (node (node (node (lf 614411) (lf 9150593961442522431532) (lf 614411) (lf 614411)) (node (lf 99517749035156) (lf 7674611223571009454092) (lf 99517749035156) (lf 99517749035156)) (lf 61029808365607) (lf 15436144742)) (node (node (lf 12147925139) (lf 8043699250522946633782) (lf 12147925139) (lf 12147925139)) (node (lf 1035945575395639430) (lf 7305793449980110340134) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 202317723467824) (lf 112162266251316)) (node (node (lf 29140078370853) (lf 8855419057754612645974) (lf 29140078370853) (lf 29140078370853)) (lf 16040714443) (lf 3227913) (lf 6715371533333206204444)) (node (node (lf 11068316686594672459788) (lf 8191029983444245594120) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 66526963769431) (lf 3514795) (lf 8043645199630836695080)))) (node (node (node (node (lf 1335429) (lf 8043591158634331406380) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 7674611221371986198536) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3482023)) (node (node (lf 385055) (lf 864790091213045812) (lf 385055) (lf 385055)) (node (lf 1400987) (lf 1044949472692011028) (lf 1400987) (lf 1400987)) (lf 136905372803303) (lf 1117019160485757030)) (node (node (lf 18143888236557) (lf 8634112154473037873206) (lf 18143888236557) (lf 18143888236557)) (node (lf 120410416455883) (lf 7969930285327948841008) (lf 120410416455883) (lf 120410416455883)) (lf 1859795) (lf 117660629778496)) (node (node (lf 100616656707747) (lf 1035947767908565082) (lf 100616656707747) (lf 100616656707747)) (lf 1080987069898653840) (lf 3162411) (lf 8633886960198017777692))) (node (node (node (lf 9463472261) (lf 7896071249239915102252) (lf 9463472261) (lf 9463472261)) (node (lf 106114751733905) (lf 7969885227341442498568) (lf 106114751733905) (lf 106114751733905)) (lf 1843297) (lf 3416479)) (node (node (lf 5435957261) (lf 8634040095779488186420) (lf 5435957261) (lf 5435957261)) (node (lf 1441187618913386528) (lf 8781650060673777647638) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15772246187) (lf 136349911810076)) (node (node (lf 2214846487) (lf 8634058116775067467840) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 1044949476047454278) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 123159664394326)) (node (node (lf 97318121824421) (lf 1080990361923141732) (lf 97318121824421) (lf 97318121824421)) (lf 14497235140) (lf 3326265) (lf 9150503880653881835548))) (node (node (node (lf 1368199) (lf 8486466138791496826924) (lf 1368199) (lf 1368199)) (node (lf 12282388627) (lf 7305586270103599759372) (lf 12282388627) (lf 12282388627)) (lf 7181492323) (lf 12080734260)) (node (node (lf 1543675923) (lf 1080962874132430900) (lf 1543675923) (lf 1543675923)) (node (lf 6778626117) (lf 7305793448880598712356) (lf 6778626117) (lf 6778626117)) (lf 132507192090855) (lf 105564659515436)) (node (node (lf 2885984291) (lf 9150593979034708475980) (lf 2885984291) (lf 2885984291)) (lf 6376005711) (lf 16712007896) (lf 136354475212896)) (node (node (lf 11745452195) (lf 7674476113383164837896) (lf 11745452195) (lf 11745452195)) (lf 135804250415303) (lf 3424599) (lf 6715425583125804515368))) (node (node (node (lf 1663115) (lf 8634112148975479734316) (lf 1663115) (lf 1663115)) (node (lf 3691307031) (lf 7674728317161321299980) (lf 3691307031) (lf 3691307031)) (lf 13208400238163494748198) (lf 16644104312)) (node (node (lf 810733704834072708) (lf 8265105215404137693238) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4765294601) (lf 8191246172719034187814) (lf 4765294601) (lf 4765294601)) (lf 16175145137) (lf 12080414772)) (node (node (lf 95119098552483) (lf 8634085150467459645526) (lf 95119098552483) (lf 95119098552483)) (lf 8781650092566125297862) (lf 3162383) (lf 6715389547731715719196)) (node (node (lf 11879686309) (lf 7453178234893030866952) (lf 11879686309) (lf 11879686309)) (lf 15101272279) (lf 3457381) (lf 8633995053186144632872)))) (node (node (node (node (lf 1597575) (lf 8633886968994110799916) (lf 1597575) (lf 1597575)) (node (lf 62125695672361) (lf 7305703361494888349704) (lf 62125695672361) (lf 62125695672361)) (lf 6510338135) (lf 3506547)) (node (node (lf 1433745) (lf 9150449850652492824628) (lf 1433745) (lf 1433745)) (node (lf 4362575901) (lf 7969786155846221561878) (lf 4362575901) (lf 4362575901)) (lf 136355549880550) (lf 1117024658312331376)) (node (node (lf 10478020867438799962124) (lf 918839883811356736) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416439491) (lf 7674737355146901635140) (lf 120410416439491) (lf 120410416439491)) (lf 991349) (lf 126456722931776)) (node (node (lf 127005875298467) (lf 8634112174264247173210) (lf 127005875298467) (lf 127005875298467)) (lf 1794259) (lf 3522861) (lf 819740900799725596))) (node (node (node (lf 10000375941) (lf 8486367059599694495788) (lf 10000375941) (lf 10000375941)) (node (lf 8855301943827497320616) (lf 7674755336560062316552) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1585320401054597152) (lf 3539325)) (node (node (lf 3288604689) (lf 981883681524891700) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 8191291202118238208026) (lf 5033746499) (lf 5033746499)) (lf 1925293) (lf 105564391079976)) (node (node (lf 6375596055) (lf 8855446067257749012544) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920055308) (lf 1044957172628963398) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16712130743) (lf 131955757547606)) (node (node (lf 128104984289445) (lf 1117024657037197412) (lf 128104984289445) (lf 128104984289445)) (lf 14497120404) (lf 3211591) (lf 1035913683048103964))) (node (node (node (lf 79174032212100) (lf 8486484153190006341676) (lf 79174032212100) (lf 79174032212100)) (node (lf 3557187621) (lf 7674539165976971395084) (lf 3557187621) (lf 3557187621)) (lf 15772442819) (lf 12886007872)) (node (node (lf 12013707411) (lf 8855491096656953032756) (lf 12013707411) (lf 12013707411)) (node (lf 6912925767) (lf 8191246171619522560036) (lf 6912925767) (lf 6912925767)) (lf 1080995317913600174) (lf 123156845821996)) (node (node (lf 12013838499) (lf 9150621000632472748108) (lf 12013838499) (lf 12013838499)) (lf 6375989319) (lf 25636552798) (lf 16643981412)) (node (node (lf 33538393350187) (lf 5903633718300100444168) (lf 33538393350187) (lf 33538393350187)) (lf 9076798002144061571270) (lf 3391835) (lf 8855247895680004816936))) (node (node (node (lf 95118293082253) (lf 9150666019036560490540) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421737) (lf 8191246158425383026700) (lf 3691421737) (lf 3691421737)) (lf 131407277777095) (lf 1035920282332479528)) (node (node (lf 118209782145171) (lf 8855401025763917086774) (lf 118209782145171) (lf 118209782145171)) (node (lf 5973352517) (lf 8191327237512327004198) (lf 5973352517) (lf 5973352517)) (lf 974965) (lf 136351522422836)) (node (node (lf 95119098552453) (lf 1080981565830103126) (lf 95119098552453) (lf 95119098552453)) (lf 62128917192781) (lf 3227927) (lf 8264916049926136627228)) (node (node (lf 1433647) (lf 1044923083607244808) (lf 1433647) (lf 1433647)) (lf 136354476007638) (lf 3424615) (lf 8486466136592473571368)))) (node (node (node (node (lf 1335443) (lf 7527091331768779194412) (lf 1335443) (lf 1335443)) (node (lf 91882494649641645491159056) (lf 7305793433487435923464) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 123710025195727) (lf 3424633)) (node (node (lf 1433735) (lf 918833286741590068) (lf 1433735) (lf 1433735)) (node (lf 1581239) (lf 7674737329858134196246) (lf 1581239) (lf 1581239)) (lf 136355549880488) (lf 100066027552796)) (node (node (lf 88521223397517) (lf 8043744292016778559552) (lf 88521223397517) (lf 88521223397517)) (node (lf 8043708269824413548682) (lf 1044946177378304068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 991351) (lf 117661435084876)) (node (node (lf 8486322024707362447494) (lf 1035951066443448416) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14430134467) (lf 3309873) (lf 8043645193033766928412))) (node (node (node (lf 13221666949) (lf 7896125292435443646508) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 1044949471886704648) (lf 1466419) (lf 1466419)) (lf 123709622460577) (lf 3441023)) (node (node (lf 11879456909) (lf 9150566944242804670516) (lf 11879456909) (lf 11879456909)) (node (lf 15235326147) (lf 1044943975939096608) (lf 15235326147) (lf 15235326147)) (lf 131957100478636) (lf 123156577386536)) (node (node (lf 106113677893777) (lf 8634112159970596012096) (lf 106113677893777) (lf 106113677893777)) (node (lf 112713566560397) (lf 8191327260602071187536) (lf 112713566560397) (lf 112713566560397)) (lf 1117028512710705334) (lf 126458467762266)) (node (node (lf 1044931881915957412) (lf 720652914045222924) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 48934106488855) (lf 3490121) (lf 6641602578033813061672))) (node (node (node (lf 92368641532036) (lf 1008900881242652716) (lf 92368641532036) (lf 92368641532036)) (node (lf 93091568025196665124454420) (lf 1044925282898968588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1603345245797105700) (lf 14362435670)) (node (node (lf 14161207443) (lf 7896071254737473241142) (lf 14161207443) (lf 14161207443)) (node (lf 127008023044291) (lf 8191291207615796346916) (lf 127008023044291) (lf 127008023044291)) (lf 62129856716849) (lf 131952938975276)) (node (node (lf 15235080355) (lf 8265123247394833252438) (lf 15235080355) (lf 15235080355)) (lf 14966989007) (lf 3318163) (lf 131957099724906)) (node (node (lf 33538393350181) (lf 7305586267904576503816) (lf 33538393350181) (lf 33538393350181)) (lf 9076798002144061472918) (lf 3318163) (lf 8633895973994342301736))) (node (node (node (lf 112711552966797) (lf 8043600170231632674868) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120623145) (lf 8191327223218675843084) (lf 8120623145) (lf 8120623145)) (lf 135805726941351) (lf 963870384875814966)) (node (node (lf 117659959222406) (lf 8634058111277509328950) (lf 117659959222406) (lf 117659959222406)) (node (lf 1477229061658427460) (lf 7674728333653995716650) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 974899) (lf 119858981978166)) (node (node (lf 774711505958748292) (lf 9150621006130030886998) (lf 774711505958748292) (lf 774711505958748292)) (lf 132506252353743) (lf 3391773) (lf 8855211860285916020764)) (node (node (lf 3154468903) (lf 7969732104954111623176) (lf 3154468903) (lf 3154468903)) (lf 1558297154224275482) (lf 3441003) (lf 1035920280117870632))))) (node (node (node (node (node (lf 1106053) (lf 7084360466799689891884) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 8191102041038283653128) (lf 11745452199) (lf 11745452199)) (lf 122060489244874) (lf 3408241)) (node (node (lf 7527046286980775231620) (lf 7896071253637961613364) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1405158271735988264) (lf 8191246162823429537812) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 9076843046387410583718) (lf 136348502524004)) (node (node (lf 14698111123) (lf 8855446061760190873654) (lf 14698111123) (lf 14698111123)) (node (lf 99740291179273090748661770) (lf 7674728336952530599984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651) (lf 131953610063926)) (node (node (lf 56628540153895) (lf 8486511200076538052698) (lf 56628540153895) (lf 56628540153895)) (lf 1008921229322190992) (lf 3244321) (lf 8264952078723155656732))) (node (node (node (lf 1409359877) (lf 8633895976193365557292) (lf 1409359877) (lf 1409359877)) (node (lf 106114751766697) (lf 1044942874816839688) (lf 106114751766697) (lf 106114751766697)) (lf 123160269373646) (lf 3219847)) (node (node (lf 1140957193) (lf 8043744285419708792884) (lf 1140957193) (lf 1140957193)) (node (lf 4362575921) (lf 1044949472826228758) (lf 4362575921) (lf 4362575921)) (lf 1630361895557480490) (lf 126454307012636)) (node (node (lf 86321998758028) (lf 9150548936441364922432) (lf 86321998758028) (lf 86321998758028)) (node (lf 1679437) (lf 1071984267817238596) (lf 1679437) (lf 1679437)) (lf 974935) (lf 131955086458956)) (node (node (lf 2751782921) (lf 9150621011627589025888) (lf 2751782921) (lf 2751782921)) (lf 14564352149) (lf 3211577) (lf 8855301932278463594524))) (node (node (node (lf 581639) (lf 9150503889449974857772) (lf 581639) (lf 581639)) (node (lf 12148170899) (lf 1044957168468213768) (lf 12148170899) (lf 12148170899)) (lf 1859683) (lf 11275395112)) (node (node (lf 11879587985) (lf 9150593965840568942644) (lf 11879587985) (lf 11879587985)) (node (lf 15235375299) (lf 7674638258362913259556) (lf 15235375299) (lf 15235375299)) (lf 7449960551) (lf 136350717116456)) (node (node (lf 123156108116112) (lf 8634040108973627719756) (lf 123156108116112) (lf 123156108116112)) (lf 936861435992506508) (lf 16712122600) (lf 126458870415456)) (node (node (lf 10994466657705893576714) (lf 7231754255613330292744) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 103367511432038389123694614) (lf 3490125) (lf 8264916056523206393896))) (node (node (node (lf 1155211) (lf 1035922479141126188) (lf 1155211) (lf 1155211)) (node (lf 12148048020) (lf 1044928581433901068) (lf 12148048020) (lf 12148048020)) (lf 61029808136231) (lf 15704580202)) (node (node (lf 10537312389) (lf 8265060179407863906358) (lf 10537312389) (lf 10537312389)) (node (lf 1035945575865442438) (lf 7674728331454972461094) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175194345) (lf 117659824472116)) (node (node (lf 55528357437477) (lf 9150566962934502342742) (lf 55528357437477) (lf 55528357437477)) (lf 14966972615) (lf 3260681) (lf 7084306414808068325404)) (node (node (lf 97318390292645) (lf 1044917586049024008) (lf 97318390292645) (lf 97318390292645)) (lf 8120901719) (lf 3375461) (lf 8043699242826365239336)))) (node (node (node (node (lf 1597573) (lf 8264952087519248678956) (lf 1597573) (lf 1597573)) (node (lf 1958063) (lf 7969759126551875895304) (lf 1958063) (lf 1958063)) (lf 1826911) (lf 3506545)) (node (node (lf 81605370723245044590002182) (lf 8486367063997741006900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11946770586) (lf 8191327227616722354196) (lf 11946770586) (lf 11946770586)) (lf 132506789404841) (lf 1117021359509012586)) (node (node (lf 15944730714125) (lf 8855473083357955145782) (lf 15944730714125) (lf 15944730714125)) (node (lf 120410282221763) (lf 8191291214212866113584) (lf 120410282221763) (lf 120410282221763)) (lf 1859763) (lf 119859653066816)) (node (node (lf 127004935774371) (lf 1053962166686482522) (lf 127004935774371) (lf 127004935774371)) (lf 1728595) (lf 3195179) (lf 9150395794262824747036))) (node (node (node (lf 10000343173) (lf 8043645201829859950636) (lf 10000343173) (lf 10000343173)) (node (lf 132504104607913) (lf 8191246156226359771144) (lf 132504104607913) (lf 132504104607913)) (lf 1585320401457315920) (lf 3441021)) (node (node (lf 2214731785) (lf 8855401024664405458996) (lf 2214731785) (lf 2214731785)) (node (lf 12953460897) (lf 7969732114849716273178) (lf 12953460897) (lf 12953460897)) (lf 1071985919098699946) (lf 94569274638376)) (node (node (lf 6375612447) (lf 9150566950839874437184) (lf 6375612447) (lf 6375612447)) (node (lf 44535388872717) (lf 8781587036667273412678) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 14362116182)) (node (node (lf 128104447402149) (lf 1117019159478976612) (lf 128104447402149) (lf 128104447402149)) (lf 14497235092) (lf 3350935) (lf 8265105201110486532124))) (node (node (node (lf 1630343) (lf 8634040091381441675308) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 7674521151578461880332) (lf 1466531) (lf 1466531)) (lf 15772475619) (lf 12214255623)) (node (node (lf 1812127763) (lf 1116991671688265780) (lf 1812127763) (lf 1812127763)) (node (lf 13758931139) (lf 7674728330355460833316) (lf 13758931139) (lf 13758931139)) (lf 132507192058063) (lf 112161729380396)) (node (node (lf 2886000675) (lf 1035940071327170636) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 25502318652) (lf 15435874404)) (node (node (lf 8633859947400709554314) (lf 7969624018563054534664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 119311441649815) (lf 3490135) (lf 7084360464600666636328))) (node (node (node (lf 1155085) (lf 8855473077860397006892) (lf 1155085) (lf 1155085)) (node (lf 16577388711) (lf 1044942875085275148) (lf 16577388711) (lf 16577388711)) (lf 13208400242012120989734) (lf 16644137080)) (node (node (lf 1237015) (lf 963870382527004726) (lf 1237015) (lf 1237015)) (node (lf 5973352519) (lf 7969930279830390702118) (lf 5973352519) (lf 5973352519)) (lf 16174948529) (lf 126455917625396)) (node (node (lf 99517145063587) (lf 8855446079352376918102) (lf 99517145063587) (lf 99517145063587)) (lf 1712209) (lf 3244303) (lf 7084324429206577840156)) (node (node (lf 11879686285) (lf 7674539163777948139528) (lf 11879686285) (lf 11879686285)) (lf 16711885015) (lf 3506533) (lf 8855355982071061905448)))) (node (node (node (node (lf 1204363) (lf 8855247897879028072492) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 7674638242969750470664) (lf 62126769446957) (lf 62126769446957)) (lf 6376087639) (lf 3252619)) (node (node (lf 1695889) (lf 7896125296833490157620) (lf 1695889) (lf 1695889)) (node (lf 4094074925) (lf 7305793441184017317910) (lf 4094074925) (lf 4094074925)) (lf 131957033582760) (lf 92369446043676)) (node (node (lf 10478020865789331144716) (lf 8486421113790339317824) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 129206509461699) (lf 7969885260326791331908) (lf 129206509461699) (lf 129206509461699)) (lf 958565) (lf 128655746220096)) (node (node (lf 6715398561535624495238) (lf 9150621008329054142554) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1728707) (lf 3178801) (lf 9150404801462079504412))) (node (node (node (lf 11074117765) (lf 8633941012189639344172) (lf 11074117765) (lf 11074117765)) (node (lf 8855234388183685070992) (lf 1044946173351772168) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 123710025179345) (lf 3359103)) (node (node (lf 5436219409) (lf 8486484157588052852788) (lf 5436219409) (lf 5436219409)) (node (lf 13356277955) (lf 1044949473094664218) (lf 13356277955) (lf 13356277955)) (lf 1974477) (lf 112161460944936)) (node (node (lf 1318945) (lf 1035933474257403968) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 8781650087062056714310) (lf 114912724082885) (lf 114912724082885)) (lf 16577781975) (lf 136353804124246)) (node (node (lf 128104447385737) (lf 9150639029324633423974) (lf 128104447385737) (lf 128104447385737)) (lf 1761367) (lf 3293511) (lf 1053928081826021404))) (node (node (node (lf 756683911430455428) (lf 8634058105779951190060) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3557187605) (lf 7231862344203410636812) (lf 3557187605) (lf 3557187605)) (lf 15772442787) (lf 12886040640)) (node (node (lf 14161191059) (lf 9150639001836842729524) (lf 14161191059) (lf 14161191059)) (node (lf 98531217821735768159698950) (lf 7969903257133114802212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317645164718) (lf 11543543852)) (node (node (lf 15235063971) (lf 8855491109851092566092) (lf 15235063971) (lf 15235063971)) (lf 7449862223) (lf 25636487262) (lf 128658296356966)) (node (node (lf 26941055131661) (lf 6272568599774962565128) (lf 26941055131661) (lf 26941055131661)) (lf 8191327264458147414166) (lf 3440987) (lf 7527091329569755938856))) (node (node (node (lf 112710479126669) (lf 7084369478396991160372) (lf 112710479126669) (lf 112710479126669)) (node (lf 8120623157) (lf 7969930265536739541004) (lf 8120623157) (lf 8120623157)) (lf 135805324288199) (lf 1053936880133685292)) (node (node (lf 100065692762246) (lf 9150548930943806783542) (lf 100065692762246) (lf 100065692762246)) (node (lf 5436383241) (lf 1044953871946547238) (lf 5436383241) (lf 5436383241)) (lf 958547) (lf 105565330604086)) (node (node (lf 99517145063557) (lf 1117010363385938006) (lf 99517145063557) (lf 99517145063557)) (lf 7584096337) (lf 3277079) (lf 774704904525938716)) (node (node (lf 3288719403) (lf 7231862342004387381256) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3457383) (lf 8634040089182418419752)))) (node (node (node (node (lf 1597587) (lf 7896026213243641315372) (lf 1597587) (lf 1597587)) (node (lf 97318524526761) (lf 7453367386077380771848) (lf 97318524526761) (lf 97318524526761)) (lf 123710025162959) (lf 3449251)) (node (node (lf 1695879) (lf 8486421107193269551156) (lf 1695879) (lf 1695879)) (node (lf 1581231) (lf 7969885235038023893014) (lf 1581231) (lf 1581231)) (lf 1925227) (lf 105563585773596)) (node (node (lf 86322065875085) (lf 8265105220901695832128) (lf 86322065875085) (lf 86322065875085)) (node (lf 8634004080183119200394) (lf 7969930296323065118788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121147495) (lf 123158993305676)) (node (node (lf 8486322024707295297670) (lf 1053965465221365856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430134419) (lf 3424565) (lf 8265006121918684200988))) (node (node (node (lf 13221798021) (lf 8043699245025388494892) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 8781587002582412951560) (lf 3691421747) (lf 3691421747)) (lf 123709958062288) (lf 3473791)) (node (node (lf 14026940557) (lf 1008905279289163828) (lf 14026940557) (lf 14026940557)) (node (lf 13624729795) (lf 8191291205416773091360) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 11275108392)) (node (node (lf 123705863938193) (lf 8855473088855513284672) (lf 123705863938193) (lf 123705863938193)) (node (lf 13758980237) (lf 1044953874765119568) (lf 13758980237) (lf 13758980237)) (lf 2039929) (lf 128657491050586)) (node (node (lf 1044928033423917192) (lf 999910175803162698) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 47834326425623) (lf 3195211) (lf 6715389554328785485864))) (node (node (node (lf 106507) (lf 8486511174787770613804) (lf 106507) (lf 106507)) (node (lf 99517816152213) (lf 7674593209172499939340) (lf 99517816152213) (lf 99517816152213)) (lf 13134604253569890156580) (lf 15033491552)) (node (node (lf 14161240211) (lf 8043645207327418089526) (lf 14161240211) (lf 14161240211)) (node (lf 127008023109831) (lf 1044949473765752868) (lf 127008023109831) (lf 127008023109831)) (lf 202317723713616) (lf 136350985551916)) (node (node (lf 15235113123) (lf 981902373222563926) (lf 15235113123) (lf 15235113123)) (lf 16040730831) (lf 3416479) (lf 136355146301546)) (node (node (lf 26941055082509) (lf 7453160220494521352200) (lf 26941055082509) (lf 26941055082509)) (lf 9076798001593970114710) (lf 3408225) (lf 9150404808059149271080))) (node (node (node (lf 6346382602072256233604) (lf 8264961099116549947444) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362510377) (lf 1044953870201716748) (lf 4362510377) (lf 4362510377)) (lf 135805189808295) (lf 1035927978913873974)) (node (node (lf 1269787) (lf 9150566945342316298294) (lf 1269787) (lf 1269787)) (node (lf 1477224662940811272) (lf 1044942877098541098) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 811091) (lf 123157516910646)) (node (node (lf 810740302977712260) (lf 8855491115348650704982) (lf 810740302977712260) (lf 810740302977712260)) (lf 132506252353741) (lf 3473693) (lf 9150359765465805717532)) (node (node (lf 7449468967) (lf 7231871349203642138632) (lf 7449468967) (lf 7449468967)) (lf 1558297154224209946) (lf 3457387) (lf 1053934678895788072))))))
set_option maxRecDepth 524288 in
private def p22268 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x116022818a8c1b0dd4198425d8a320972184c0650611180e3d3877c8beb0a4c5a544618a2e118222dc51708b5117628b845c8bd7187c30945e58c3e17d22e6c61f0b9916e630f85b88b83187c2f545b38c5a17022c8c62d0b2115f6316857c8b53185c2d445a38b66168a2cac5b30b29160e2d985828bc717942f145db8bca176a2e7c5e50b9d171e2f285c68b7b17942de45818bca16022ffc60d0bfd17de30685f68b8b18342e245bb8c1a16ea2f6c60d0bd917e631c86108be718e42fc45d18c7217ca2d7c5af0ba117262d785c88b57180c2d5454f8c6a153a318c6330a9d1856318854e8a0b185428246118c221412057c0af00822fc22eec0450bb9161606780430b0930360268c0c82bb14cc0ae420780d6081a5bac0c916e9021e03380868107019c0414197809a065a18fc06d063d0c8e0368322833f01340cf419b809a066a0ccc04d03310676026819c839f01ac0e742e3809e0b8a07ec04b01f9016e024805a8103019c040407f80ce01fa042c067010903ee02580fa81f3012c07c40df80d2037a084c06902110b9602782e485cf013c17342e1809e0b822a2c5310a892a3e15f8a8e980f00cc5bb4b53809a2d4a2c6c20f180d07262c681c897e32fc40284bdf80962f7a5f5c4550045164e306859281ef012c07b458f97d6163a2b6c0cf026207e4022826d034615b260ec03116ed15ae21c8146834b06942b54c1b884e10a460cc39b0819305e0648388982b07e405881a5000b04c41368004982710544244c1181a6008a02bc03100ad303e406885b050220ba5f1c15102f92dae0198b6a97bb032c1ad80a297a30e445b4462781960d74051405d806606e402e458b856a162a2eec1fd17a116d62da85bf8c4e16fa190c06d064103ce0638146811f023c5f180f2864b01b4192458b89420c222b5c0b1000906262b2859a800b01042b585dd0b160624002800317b915ae02085690af215aa2b6c56d17a13006278823697e3300409d4be7872210441fe4bc9809a2f220e3c063038d03c602080af025a04ec0788be70b0d07ae03380bd03d62fc2606c201032d302e25f848a979308045e445d58c5a175230ec61f0c3915c62b8808e8b2f173c2f286408b1b16342cb821a9813149c20a85548c4b1894158402d805a02e402a46258176189231bc6390c6e2ee202cc03100b1301e1af80a2980b0dac2134c03805e01622dbc0b90b6d2e360188b8c9803161c2b2c6170ac92ffe064843d02952d96282854f16ca18425fecbf70aa92fee28a8bf997722fde2a78b650c6d2fd65ad85e697b714145ed85e697e72df422e462f8c5e153a5f8c03700fd2fbe313858e97db05041584bcf859a2dfa2dbc067005a01fa2cec02d005e049a2bac58b0bba16da2b7c363085515b62ce85888ac7010c01280a7179d156e0178b768ab3010c05881ab011e15b42b785590ab6158c2ba856b80a20004078407380e6086c2b58beb8c4e16625f4c06d06b2028a5f3c6170ae92f9626186c497c715d430b856e8b3b2e14078455d8aba16725f0c26303012f3626388128c4b019c0908bcc8ae718942b94bcf80a2023c5e785628b0b04c407840538092014a05ac0b50276023c5e7858497bf034407b45778aee180c2c44bdd81e201442b986250ac52f6e31c861097b314945c94bd7808603c25eac55d0b152f4e0a084428bf718ec0c1c62d0bf505ee0bd800d03052f460a78188979f18942b64bcd806a01fa5e5c04d04162f260a8819680b3012402c4bc7809a082c0a88198978b18fc305c4e10ac315843054bc38a3a154c5aecb5d0a812f061f386d0977f0d9c2154bbd86ce10fa1c6c3e906ee0e320aec3ef0a91056e0ad815d0a252eee28f8540977314742aa4bb78a8214545dac55f0c3518a6314854e97670ddc5d8cba9085d2ebe29582d507852eb6120826297430284214462b8a9e10cc5d0862a975714d42a44ba98bbe157e2af862b0a9d2e9e5bd802297470e4c1f78ba2974b14a42aa4ba381d20eba5d0c62d0bbd184e3098504973f12345cec5310a8d174e31c85d28a8b12342a24b9b828211122cfc61f0b3d2e66119822501452e5e00e801f08b101de03b813f02492e5609e80770249081e10381ce9727154426f86370c7218121c6c541085e187430f85e0870b0e1404b838c82ab05540a9828e97230a3c5c7c06b02a608240e74b8d809206dc02c4b8b80da0d8415f83248b2f18942cb4b89812e051a5c3c2ef14612e1630185769707090c1304b818136027c0114b7f8a2e11845bec54f0bd6187c3174b7b82aa055c2894a8f809e0d841704a81951e2a041de8a8686f314c42a5434b86960de25bcc0c1028d2dde0608055809201525bac43b16e70d741c54b71893a0f7624b81b38a62152202bc049018606cc02b43d787ba14241eb4b6f87b20f5c29b8b6e863b01b415c831c96df0d6c5b6c04f056e0b8a5b5c049018a015218ec33706b20c725b4c30507f62d9e2a785d316cb18e43144b638c3617a631685e896c307845afc54f0b2618343184401860a10025aec61916b718e431b40df81be04225acc50d0a12121c240820d032d1e9e14a829b10711df63d382930ef92d5e1cb839900452d5610b84e496a70564103819e96a310441c883fa969f0f8c1b88b46969b0f9c1f4891e9697085c0f045418a2a15025a4c37306ee25325a3c2d505f9) (ReplayFast.packedGroup 6 0x2d742a8415982b2081a269c151033d134626880a109a534b601980548373030c0dc4d2b85d228ea5d4cba90869101620281089a53012c02783d7013e31642134b1b96360bdc5964d2787ea34961c983b283fb07e40fe4a0b85d227820fec1fd1415348e26284689a4313146514d059a0a0bf268fc5110a160f7a599cb1b05f22cca68ec2ed05e62c9268dc2f305e22cfa68cc09f01260d045768388946b28d419689cc9a2f0ce41c44d13965a0bec5994d058b7a188a244c5370ce11216244850709092bb600a8007096e0b4a047c131011d2b860b58460940f12dc258831e8357281c0d54aa18892116a503c65f0cea0dc425b86588cff149c5fe46758cbe0ddc33546738a6619c6027804b07260f6a278c04f0096012452089e5077a28ba0d5cd05009e013402580491a2e0f5c0d58a4113ca281c517826d077a2eac33e41ab9a0a15246828d170096013c1eb809f012614c429a854d035613c4249838b1a262bb433f44f18ce619c433a82d5154106ae04f8093009a069c0d58af109e22b8268bc09f18b610a268ac09f01260e2c25b83869a0b34141f0865f0a4a185a689c463013e0274049804f009a0e2c26b8af11656119c5a14d059a26027c049804d00921994248848d0c8e0e2c0ae84291476069c5784aed809a012c6824aa1809e01340258aa104da2bb230bc6170aa9344e68886510cbe0f845d286178c2e1902688c5350a8d343e003801309760602686c1050245342e33282d50cb53426328864704ea192a683c04d009609041384baf8c96191c13f865480e714ac0398bae9a0b2bc41368aa4837306e402d4d0397020b8a680c6ad0d3e0a0434d4571812e025426c413582b6065a021c043026a15c267fc2c70a25035606a800d048a03b267ec09301220ae401e802299f718542ff84a299f31b2c038869c99ef0e4c67ac53b0a2533ce1cb82d299e3112c22d4cef8736101c63683de99db0b3422d4c8b8826322c27f84fb094617ec2a84c8b8826322c66d4ceb8a3a1502670c29b19c133a60928123006a020a673c44919cb116c1988ce38b8e17ba670c07119bf18542e2833499bb14ec1ea4c6798ce128a66dc41307f5336622585e70be6128a308c6110c19335e260844d0945335601c808699a717043044cd182e607ca667c09b013201b403585070a623302666cae704da2a62665c37309bd33261ba8bb0998f08dc1584cc586e210ba1f8c3f118b5330e5ad8552998312bc25884d6997f17b42d04cb980ce01a465c4cbd81c2049a65dc3ed189132e60a08124996f112c22e4cb580ce01a40924cb3872a1032658c025008111c62388512995f18542b084de8c17182c30a4cad8c2a17b422d4cab82ce320a654c5ff0949306603680691831329e2f5863c994b026c048838a8b6b00e404143c389f213fc1e143098a26057c14742b596a20f9420885d50bbe10c2023c351056a011c2da830886a710e421440cf86a60ad42338046811f033c0474ca38a4a154a571c36905cd286e5ab8c948c6f18dc50d81a715c518de0d181ab14110f4e31b861885870e741e982c30a2532861cd8c42993f112c16b4c9d838e028c034828e993713842b08620993302540a541018262033c08041c780d60824051408f8086023a0a7c1d7029e071a64bc03f0045325622885390a25324e04b809509a9163e0fb821b0b1e071a648c4dd0439323e1e48c8d86ce0b9a636c36118d915fe14d8071066a15fc08b4c8b8bb619042ec85ff0986128c27c8550847707bc05e8082846b08ec04a8234990b32141584c8996b61542643c3771725321631384449907112422e4c818ba2179a63fcc0918fb10c463dc5e30c8131e61cd840898ef130c2a9457d8afa177a63ac209054531ce20e831e98e30e541d64c6f87e63162636c2bf05c531ae1d68c698a121522633c45b18cb17042fe4c6382c60982630c03d05a5317e30a856109c9317605f808298b714cc2a44c59872a0eba62bc243051d31561ca83b298a7090c1324c518486098a627c3930761313630a8c4b8bfe129a624c393075d311e1898406988b0b2c1d64c43820a1022620c41307fd30fe11782b0987b160c2a74c3b82e62e1a61cc0e7076530de1ca8406827f04fc0514c3581d20992619c22b056130c60a981ce985f03a41334c2d8c3a17f208ac139022930ae22584a68aff17142bf4c2980ce02ec051408180720202534c0b3014e02c45344c2788420e6c20344038806037a600c1b518010176061805c984b0e6c20d8406984705ec0be824504c5308611b80a107112fae22b8bea983f11642894bf185860b042894be187260eb25eec5d707f52e1e120826089e313c41c54b4b8546092414746278406189a3d3c0c300a918ce01380408bbb0dac3194585856e0b822bbc26d0b0a15dc02245058a0a17723bec26d0b0918e601082d28c6b2dec0be4633841e135a2e7c01d030116265bd81808a0b16242d582868393083c15140db803a036c5f040738b9e1412001c1d703ee018c039800303910aee15e82bb0a2518b601b81f1068a020a30fcbf70aa1185e2f1842e8ad32f542b480408c2703241c346118b8e18c22c5c03100a907260fb81c880e7017c0394563805e015222fc05f0ac50196032858a860f013c5ee405185f62e1a020c04100a10b5e28b845e82030184080418b80ca0c1a023c04705ad)) (q (ReplayFast.packedGroup 6 0x102407f83030c5e18542a785c10b8a160c13b829d11d2112c67685151b9a2072474c823066623a2622c94f0666219a08bc6150a9e17142c18116934f0e5463048659bfe372a3d6cdd1134d045625b8e2d17ae12e41ca8dbd0812311408a876f0a3221943d6877f02d618bc2e0891b859a327a432c39517ae36f42048e2d089612e462281150606219448d8e31107521961ca8bd71b7a10247158e2d089612e462281150606388c432894d1c6305ac0388e2f859a3782711c395081203fc7114e2d988a1d5208ac8cf10321e0425b878f112a03fc71588a5118e01c431885810229363e29b8512988b12e46c782810e262f5c3b78515072a31126a9c5151aa531861d68c59057231826f1c63100e216042e38116988b112c317861d0b8214742a08c4508b5363e25c8bd70f021454317861d0b821bb41ca8de31b1e0eb2715cd6b063e008400a800f1a8135ae04b83591ad50cce03881178666045c714c2cb01c20eca713c89d00e22042712c3e10759388e28c82910c62160431785c1022603841d982cb0eaa096c64f4e218a7234ba70fc3951c3b00fc01d83b29c370a8c70cc2490a6a144a615cc2b1aa5296e1978a5a9c2f104c6e4426b87ca09aa616cc2d1b9538561f08e13859a370a708c29317f937266e585fb1c051e066e4876b05261e023b7c29105320a5c3b7426b88222d442eb85cd0bd609ac1e2486d992221b2707c2971c1b05ac5bf4e0b913222cc64888b691cf2d9411f88e69c1336c415141978902122c24781969c0f0dc45904995931e26244a58c91132938166c386f086ff0d641bf4e03898e14942a84e0184ee2082615c44b19d6186c2f4818308ba0764615437f86fe0c826ffc5fd0b82320a6fdc2811bf5140630a862f0bda167c12e850108b937f66e585ff0c7e36d2633c4150aa12f3625c881108962f346334dfb84ee206a6fcc44d098e359a6fbc3e91aa537d620a8bfc9be709246f8c53904e137be14b8bfc9bdb0a445fe47cb90e637a43e54deb84ee1c126f4c5351b9d379e14f80a29bcb131c4694de387c233aa118c2310446028a6f0c33319c60b5a475c27311d5377e1998ce319e1201e402827b100d377628c8dcd852e37326edc5c108b9376601b80869b7736ec3174dd78a16151a6eac31f19ff0b1467f4dd39b9621c24aac9551ba318542ff8dca9b9f124c2a34dcd82d6368a6e5c44d098e128a6e3c44b1959170e6e385c29b930a6c14a88069b8f170422d4dc584ee1db265fccbf04b9370e22d8b6319d5370616384589b7f221413d88789b7b0e8c08384089b7717046764c9186e232426dcc29d0f2709dc3c94795853a1e526dbcb9f113d36d62638ca29ae312346b84db3882a18ec29385549b63092464a4daf857e0d8418f4dad84e623fa6d5c109169536a62098bfa97f3104c5fc4da788262ff26d2c1631b47112c5f94cfb889633ea192c33706b20eb41cb83950649368629b848a9b3f0d6421f4d9d80da2d5c1d683af0572038c0114b37898e2cda6cac999137626046ca89b69a9f149c20b8bfc9a8301b401180ed1a81312e1f487449283312c4a04c1180da0eb41d782b918211e366a7878c92bf10544af42b5826e0ad26cdc00f0572365a61cc2d1187136662e08cf0988b0f846224d979a7e0eca467c5150a2e233a6cac4c5166d05fe007817e9a8f0a046a348df84ee237a6c5c0151b15364e1ce80229b230a043894d5b9ab6223243ec27b10f9363e1658cf09b1b13e42a04d8b813e0c921eac53307a923f613b88fc9b131e2c14a888e9b0f0a0438b4d85898a2f0a6c1c0c9071536061b284d49aff18746754119987a04626bec44919592ea61bb8ba89af7181c26f4d7986ee137a59bc417166d35de29284c50aa135d61f08baa9ae7051c1584d718a62120259bc2d5166d35be26184c711a135b61cf85129ad70514221496b882e25aa6b4c0d104e1312e13f82811005176662585d89acf0b542344d658986081a6b1c3e10a9135862618bc29abf30244564d5d8bfe18fc2a94d5b84f622023cfc29905221e7a498c281126135664d4890584ee24126abc70d05aa1c526aac1391751354e2af8d518c3633aa616cc2d17753196632845c9a9f0a6414887a49a9b09f43704d4b84ee0a0c3594d1d8a2e34723c6c78d052a2242089c139022535261bb8c5e8f2b09dc3ca4d4784ee23822bec139086a15f40894d458dea348e371827b0dc134762258c4c800b069c00240db81a2036a673c5251a4532461668ce6991702dc64840038156000a0d2c1f903492c6e1b78b1a966734745994c018986322a1a8c0cb180101961a880649a5332ec694467387de19ca580c03f05a52bf65808afd05da28326a1c321063e0e546a0c2b9076534fe06980ec881704142054d3d823e0eca69dc105081214441474d398412073a69bc375085d2f5e0828d3097ab0fcc2a44b85898613822bcc44919d915a62488b9c83370b3423040cd889633b2046c1510335022e2878486811309b40d380cd004e022c5eb808d011215a4022408b804e069c2bc8b8517aa159c022808b008134d62888270979306b45e440bf817e021268dc29905362062689c53b0a720b9258dc2f11635079e14781e7172101465df8a3d00a2290a5dfcd1b1a250f461e88bbe9a672f0c336415382a605f2698c395081134be28982bb16bb114c01142078a3a) (q (ReplayFast.packedGroup 6 0x19c09348dd8dee09d435a48d38a46148446e48c191a62302163cb8b058d234e1528b4b04e61c22460cb4b0e35227e1bb8b5490db048c09380bb0295219e37f82730e211e2e148878a90cb18a42e9840090c309dc37f4855860a3002421c415123920c61c983ef07591ed626284de8f67121c241836986d20b823d7c6290ba6104c66d87ad89f62ff23b9c4170aa11c9626185270aa5160e28c862f0c2a167c2c9825d03c601bc65e437989220de2281c023049e34ba1eac2d519cd0d963148525098a105464441178666362c28181150de212e408b42c781ee0f7a162cb2116560bb451d41178a320ccc25b8323058e0b14007802106420d941ac80971716045418180830302045c392858307aa35c44ca877316a2176c318829710d221b44224773928e25cc64889788e4b26244d48861133e0f546b8816b12da268c20b82d515a9160e4cc8873136625640b58e0f0826296c56e4117822a0ccc08b829d120a0a742c186a9852e1b6a2c1c5190a3a2ff420988fc8b030a4414b883686ff2d6c6044333872a102407f8bd7022a0c0c25b84b90de21aa414c8519072a18c42c085c70e4a0ccc36d4197852e1dea08bcd87022b045408b83f3087e0d64192837f063e0e5415c83ac822f160c08a84b706420c8c16282b906b20d9425c82c7171635c41ea8303032e045c3b98e0b082637243d9889e822f045c3d687af0826377442187b3859a381a3d7c5171b9a21523d6c517098e372467d8413082a0a5c42441178a2e045c6e6885e822f145c2638cfb052e045a0cbc1970a321eb42ff8dc9131a253c4338971052e2f423d6c969133a2cdc4c2479581420a8a3c7c29710691e2e14b88308ed70a5c0b5876a8bff104c4af4583822a2e7c1ca8115096e36bc1ea84b906061e3c14e8582822f045c4254583872a102407f8bd70b0617fc3b987950f0632443c547958dde145c2638dc919f6105414d880a8ee7230408b88a88bff2f5c3ca85ff0d4e145c2638dc919f6105414b87728bff145c14c85ff0c5233ec11f8b5b098e302447847958a2e1e5414c8dcd19f6131c42f47958f5e045c3d94583832e146468d85828f1f04545eb8395081212dc3ca8d9b063e02843c782d28f2b0e546cd831f0142365c3c7c00d1b82386a2ffc44b0a320e543178cfb0bfa131c0b586d88b0718542a785c50bfe160c6e58c450f69065e45f88c9032e22aa1eac3ef07a9065e20a8dc8822b04546c581970a070dfc22184b706420c8c0508021003e003c16282b91ad621946a04197822a12dc19182c7058a0084190836501421e545c583030a0622f446384131b92234c6d88197110614dc4588b510bb619045d245038972045425b87950f1e0c8c16280211b16003c6ce832101420b1c1b2809717160c0c6a88503053a37144cb87ad052e37f443847ad8896146431786150c521eb42ff85d31b7a374c0b585fc8a07003c041814b024a03fc70485191b5a18a42e986150bfe18bc22589551ba605ac2fe850308021d0a6a8c5190042254c4358993134236a414b84131b62065c5b48537072225da3c7c115096e1e546f18323003e0c840848021058e0d945c583030f1e0a746a88dd11b51378e14c82970efd374628c86150bfe37346e94dbd8a06336a6d6c291052e20ea4cbcdfd132d36a64c989a11c2e26ba616c53908a6144a48bc03511d302f403f481d9b5a24ba3cac115096e0c8c16382c5001e007c010832106ca0d6405087951b162e2c181881d1ad60a7448b8d9d07c21bb46e28515185623a248bc321064600841b284b9053a0b1c00f8b8b060604246a88dfd10261e2c46088b7053636a240ec115096e0c8c15c82c500420c841ac80a1122e1e5408a84b706460b1c162800f00420c841b280a11b162e2c1818dbd103a36741f08c2d0dde36c46e2c1971b1314dc1fa481d88960c8c162801f0642028428a8303103a37f47048d889b7b1e5437648cf8a1a14244674dab88261474708488f911e0a4c4094d91901e0a4c4454d519a72142c245820b032d34e669c828e8f2b35443ca4d6b97a635026a8c29d097214546a882771b9a1b2a6a8c2770e01346e14c82970eed2d2e14082770ded245e2218d6b10cb0ecc08d84b9039e2d2a3cac115096e0c8c162800f00420c8405087951b160c0c6c88d1b1b3a0f8414088651aa2112c70485e919da245a68dc28110ca38243d14c6187d21174626cb630a811f160b587c4979b140c2fe4931849233da467c19509151e5628a81150606042c14c8795089612dc19083230142007c40ecdab038a31323cac10b022a12dc19083231ad6042c050801f1b56071414c8515060624c4140892b122a104c62684ff16d11e3e1918021064202840e7801f1b550456181839517ae102407f84b9096e04543ca88cf0f1e229440c8d1b1bc51e5608a879509721b7a3cac1151bba1d523b5c62f0bfb167c2e0825d1c520b5a08bc5270896131c6e582d50bfa17942344115896e12e45eb8115022e1dac3ca8788822f04541ca8409096e12e407f8303022e112c40e88091c2a269a474c4b9179a204c1658e25185920761818395081203fc25c84b7022e1e5628a8303134e0f84615433385360cca08bc5151022389c44e829b022d045608a84b917ae207414e8dc517ae1e5428a8dcc90cb1454263886504b233ea40ec1150532145425b84b9072a) (ReplayFast.packedGroup 6 0x36cc4914843852e1b6e46a8a5b060a25945a845f58826145c415891115722212281cc990da632640ee89970a061b6c28b82930c2a17b42fa88b9105f05ac0cd45f5993207744cb85f50a060a4c40ac51710620b2c6e346db929620fc6ee88988beb265c28b81dd1932140c2fa867f109220342938dec8beb145c149855f0c76302439545038a2e2224489892d105e0a5c30a85ed0b8a38aa27bc1af0a8d093e0ee8c99049e13dc28188430db6104c28b82930abe153c314863b0b2a174c5d2881502d617d40e28e370f5b104c14780ff0f5920561498217102a2282421c91d052236a2341cc09128d140e64c81dd049e13dc28b8683101a215c14885028d07145c10b82930d06252c40ac37518bd1a0e28b82930a07157c30384c31af113de34184f70a061c5a341c92d1c622222281c91d052e36a2127c51703ba32641278ba303ba326428186830db6300439fc3050d9d1a0e12188e51bdd140e3698af91abd093e5d1824e89ef20ac42a8836849f210c387871704863004182891111ca304a0eec4b709ee1d4c0ee84f719321cec12788cb0a3238ec721424f993213dc0ee824f12be140c36b873b0986104c6e5889e8a0714cc49c892b0d06223420985191c76157c31d8dc51aee0e4c1f788311892038c07388e1126e36c4281467785261b5a27bc4b709ee1d7464c84b7049e13dc3a081dd0e32257c20981ab096e1b7420985170a6612dc149855f0c2a18ec2f68e0307260fbc4188c4901c6039c16582cf193e140c0b588d089ef145c12781dd0e7e104c0d5892109ee19dc40a85810abe18ec6bb8c6489ef1cfc20984f6923b145c2af863b1239248639f89210a2e0a4c2af863b123a390e209855f0c7635dc0d5824f12be319271bc2490e093196299839307de20c462480e301ce0b3c2818756923b104c722473f99321b4c490824f19321cfc41882cb123a227a490c6cd1932093c0ee8921082613dc448829702d620c44c8c2cb16fd248649684c310620b2c6bc891d99a633c20eecba3049d075622584e103aa07746328e4089ef130c6e58d7889eb14cc1c988310ce6039c71b8308849f093c07f84b7193224742ff84f5132225d42938e4717cd13d648e8c99049e03fc2ff89210e76390c6f784f509ee39261fe8e478bb619042aa49218bfe2484609892a92c730244b18e458986155a719c06f05960c0c7194b67852e2d9a48ec24f01fe326448e8e438da61b445f389658bb61904604491d8a2e093c07f8c99096e247414986290ba637bc4b287ad0e812596209841512c937be14986290ba62be46af87ad8f5a0ff26afc2930abe18ec3958e430e7d247625b87191086145c6af855f0c5218ec2e9891d18260ff449184fb1bdd247648e892d1c87149c6f7c4c30aa1357e25b871910860a5c387899714b6304e2938be70bb619042a884c30e2d2d9e5b38be69627149c29488ee955b145c6e3467f8826304a2b6c5270a5221ea1d4c16b0b05093e1278c990752090c33f424f8ada0ea428882430492093c61c818115592be620984150e552ae62938dee955b0a8c04a80550416080c72148438826210a2b6cc990752090c28b8d5f114e094412480fb084a12dc15186f30986155c31d81831c82082c107820315f22ae4556856d162526365fb898c9c8706ec46e467f8dda146471d85ff0cfd0ea669c828f02be0ea470c8c749abb357472048dd91ba09cc13f86b2875321b41d383a918d5390622584a49c7f03e4138467f8cfe1cba71dc291052e20ca6afcd5f11aa2fda64cc10519323504650839b0842103418f82b9106135061ca8c42993304146a08533183232841cd840f081a06ac1878309049223f403d82a319320492184c3091a7135061ca8e3a988704146218d41081937d62938df49c7b16542f84e3b820a1034621830d08510cfe19f81249c73059c3584e37859e23f271accd309c938ce1b78346995318542258ca89c6314644178dcd125538b613986fc88d7061c2354e2b86e20b341988c9f060605ac4178cb3820a32ca714c2970d99389e1f785449c4704144364e1b82c62e0a70bc2bb05a52cde1488b369c2b145c6d1442787b20f6c1b38426841b0dcc1984135841a04d2708c09708511f5e14287d69c1709f437b4e098c1e10ba190c3630641381e1ce851291cb03fc4724dff848623965c88b828fcf239413a87e68c1f178c3074de3881e06aa6e9c039024d31d663a828e9ba305442434dcb8c0a2d6c2ab4895852622526e2c4c30a5215426dec363063d36a642a8b369b3b09dc37e40838246049c05d80829b3736b444a82931031365e10a8c5e9b172f7c5b74d7185020a0c35a4d6b84fe1b1a6a2c8c11a8935466048ba511ed0cce1998d4186c610a266dc21718bd05860098161039a028a65ec2e1090932d603480191a71324613b86ca9913012402681c0988b0fa41f188b0966f2024149888494b7202c1498886933f148c290887a932f090c4cac0e904c526261f186e6914f105420988a691ab205414988908f9f228c45d88d513121ebe18287ae8f7b1f3c14987bc930b2614375498d981222ba4c4c8170526224a4c2c3e50dcd25b61fa83ac92d317542af8969052622444428401111125a640a8809080220324afc091029632d24acc8fd004625560818d38929f0f9c396490590b62f9c42848fd849e0944011406780d2)))) (q (q (ReplayFast.packedGroup 6 0x4543a241e383c604543a441e3822a0ccc5d181e28867145c27a43338daa0ccc375816b1c290fe628b8bf286670a5c375424f87de152a0f1c24f0896145c08a8433053a078c4cb833307f215b442588ed115205ac294823f065b18bc1968b648adb112c28b85270722105c5b488e711350fe61fc884b052e22a21fcc29d0896145c20b86eb07220a5c4208821060a1f545ee4333889622cc429895d11f21b6c19941e3822a093c219829d096e17fc0f1856d0896145c3148b5b1a9e23b4454896f0a5208fc2618dc516ca0fe467d456d889622cc429895d11f20cce0b585170b0618ba0f1c44b0a2e1b6c2fa880f115223142b68417098607640f183328beb0a5c42588210bea218a2b6c8a9118a15b420b85568db722cc14b88528cef0a5c31745ff896e093c219829d022a090c6ff826101fe058c39c859111da25bc2fec5290b27130c28185528b23149c1c884171c9110ce12781150b2617e42c885170c2a17b42198d4f109622a44218942886722cc429816b0866327a2c8c1150b26093c2c84595803a25522c8c4b70bf2145c2c885951a9e1cb22fcc78b1b2116564598853131616543c5816b042e130c27145919252247c4458527082e1e2c5fe44e3889618ec31f85e90b22060c2b08c9f03ca128c71984e28beb149c1c884170ced16564ae87251315164e1218517022a13d638886d5052636941304433859a2522128c5f90bce32da127c1051a8214cc60c8ca107360c2420784211836092412881ab0bea093a199c87f1b8a2312127cca107360414299830904a209242108c1b183221b407b84f50b29078e2fd8e40822b057408a41e18896376a08ac1e1022a078c4cb8d410dda14641278433131d093e08a829d03c2078c4cb8d410dda146458985ff0e76157c3d7863b0aa2130c6fa8945096e25d20f1c1e1022a0ccc127842503c5160e11f85170faa0cb61c785fc83c7078c424873283c7145c0f1891d0f5e37d439a84b70e39078e39585170c2a164c2f6855f0c76094c14e8527082a15444b18741096e045c36d87e702f6160c64f8ad9065a12840f186d28b0705a43e24433853a157c31d84130865093e0828c430a220a3c0e281150666145c0f0829d0abe18ec604824f109e23cc0b5823f0b05093e08285170abe18ec60486290be60a3c0e28d1d1b6a390418184c30816103c5d2824f173e23c23eac23f0a5e17aa199c1e1022a265c19988a70faa12dc37885170abe18ec3f68e03173e22da3f6c5170f5e37d444b47d5853a15b428b855f0c761544378851709862632199c115053a265c2b6851703c204146218511051e34e400987ed06661f523f6c1050a2e12f45ca81c7061a1f56205840f17f91f3e2618c868cef08fc33b47cb81ee0f6a39fc4130dd11a0e2de85ee83c305740f0467f8b821782320c3ef189117d607b8595172a379a2cac5331b5e0fbc1ed41e183c2265c37682970dad078608a8d41084a07844cb85f50cfe104c14e8595052e12f408b864102d21a0c40f87c30a521b6a341c4130a4e1b6c35746418826190441e881f060a14a456c86db02f5190620985270db605ec39f8ad88b2b0a74209856d0b2a190436d86b102ce1b222cac29d0ada104c2ca81170db605ec34146db987e124c09b854d07c21aa663e85548d072b6418286e48beb265c2fa867f8d521bc22fac1e1132e17d408a4677994e37122fac4b7053a17d412c86418c82130c6b7881702ce15a43ea46418ada104c2a8863b030639040ec86c88beb104c14e8595052e1b742fa881f0a52155a2fac5270aad1656209829d0ada1bcc2abc4c30aa2140e5fa8cb6886730245d288f2849f30245d288f483c3350408a899703c2155c281824f096e10cc14b86d28867203444c8b9f116e380c6e484c70c7619042f481830bc632ac72087d303b230fc64f8137065210ca2abc8b9052e215a281c1e10986258c31f85611af1093e45d829710b1078633f8297114d077672085fb0aad045664c81dd03c20454281824f0e762e8c20987210b2a232c43485190abe18a4303863b0ba62e9448582490f5a07142fa89b11bd21ffc0b2821316c117d61ba8b548b2b104c18288550f5e372428c88c91c4e2332127c939122a24ac3d78519049d140e71d824f05262e8c408424f9746223208acc9903ba0784212824f0e76265c2ff85030b2a1464465830510aa26fc08a88cc8b2b157c3d7863b181225ca281c945113a149c28c8bfc849f078433b871283c3077464c853f0a2e093c4cb85030bea1a0c36d855f0c2a18ec2f68413174a07843d7875d0de220bc41387cb059a05a423041e18a2e18a42e9854f0b2a20544ab88a1108a23ac1248de90f5a1fb40e281e08db72cdc14882930f9e235420983051b920fbc2a288128d0732640ee824f132e140c2fa85170d061b6c3d787168db7205448c468383ba093c4cb8503193217d428b8e290d06104c3e78891060a37241f78545111d1a0e4158297110917d628b85f50d06104c36d87af0abe153c314863b0b2a174c5d28849115a23cc4bf82490f5a37a40e287f7109e07860b581e09093145c6fa46db85221b6a0f0c21303c1210e0b5891a8d0717d428b8b37082637d441e8517166e157c31d86831c0637346db87ce8beb104c2fa8843105a20e441b83051b922d4441a85d50a8a177c1f08cc49087145c42187af0abe) (q (ReplayFast.packedGroup 6 0x76427148278326127424041cd8b2a34e414781cd02b238fc15140839a72003404148218a920cb240cc8190236110240fc50b0a91207615b82e487070df41c18c9c900707042c581bc8fcf155431d85e9196e21cc4018cab136d160e1c0844287fb149c2c1423989c60e3c1fe82390fcd07666fe887112fa07644dc4819876a0d0421f48158a3a15b2409c51d02d615b2406c2030545201e2908bb68fff1f5413047f78986326c67547ed8686110a19fc105067e10323f2c4eb08891ebe2608d668f5b17a46bd41e183c218f42aa476b89861d8239fce3d03c9138e49787e510b6259c4cd82170a4e130c39f88bd02d6138c2a9473f92ce149c42d87e5125e130c10b855318c6138a36dc5270a5223da252c105051e082418f41d98986149c20b85511b9618ec28184e103060762219c42b06f61112128c44b0a2e05ac11f82508703025c215432197ee348218fccb5022a041469c80770026028c186841d0815058626081d482bf0e041bd80a2822b04543a2811502c2057c1248243058d05860b0829d132a057c08a82c78e0209dc37641dd84ee22d20b0c15f022a05840af811503ba26541638515050220446d588b4858f1454419888d12560a5c5fc41618492090c6a38d5a82bf1b6c08ac11502be090c1248161058e356446142c7858e05840af82430dd50b1e219816102be0924430416182be0584163831f049237aa18fc161022a1d7a163c15f02c2090c378426b82d60a5c65f8c9e82c3058421983e904d610cc0af82430e7e0cca15ac321058d09ae13584331942103c1f4833284d709ac0b0c15f086609240b08c9084d7057c2888c430866112c12482430a2e0454453826b101a20146228d65063d09ae0af82430a2209ac62188a7049210cc4cf844b0a2e04543748c45094a359437984b7063e1ac443d8879060a0ad461f426b8866112c0af8249047a144413584f51bf509ae219815f0492090c403876b0866057c1248243022a1814622826a8ed7057c2888c4289eb145c3b54433822a1b7c08a851702be08f4121844b0a221dac37a415f8f5a13d4219815f053a21823d6c4f508660a040af87108c0314341cb87b289eb057c27a45db8a6e144c2ecc45116b9063e229818f090d174e61680228b072d6c20b855483bb0e540828d41061214ec0ee443382be1d24219815f0dd510ce2c1815f08660a7436a826104c62e4408d85970d7a30fc3c5874a8b2f09f437f443382be10ca2c8c2cf0765160e0af8115132a231a27ec03f05a600840be43c58b2e0f120b0c44b0a3a13f20afc16107d2057a18fc51d0de612dc373831f0dc9057e0af83d302c112960b3856c87a7104c199c3d319d50c7e1c8833284d7267c135887705262eda135c99f0896145c13d888708220e4413583051b7e12dc1c6889282bf0c7c14e8583063e12940af8d9d02c1160e4ca831f094a057c37444a799da2262252c31f02c226546a086e9053a367218fc161132a045418f84a50a760e4c1848105094e303c28e8cf7088e13f60b58c60894f0e4c29d8309020a1ba2252c995022a350460784a502d635040b0851d050224b42258c60894b26546a086e8875332546168958863f05844ca860503bb041463a4161932a04543f68161063e0a741c98517082607741d480ff094a05ac14b862f0c62176c27e83fc894b104c4398829089614a425285550c7618fc2ea856118820c142508847096e35e443a44a58826129443a84b7108e0c142ec8c408753145c1478309038a146c29b855517fa18ec14b818310e621c42638e4083bb0e4c20988d7110614a40ee80ff0752155431d863f0baa158462083050942229425b8d7911b10ea646b844b1106104c25284a711b2180425b85db114a0c1462041dd91ae0a3c18481c50a6e37940ee431f82c20e4c3f68115132a145c1d4853b06121bd46d686310bb60c7a1d4c115132a0cb646086f482c30ea414e87ed022a265428b816101fe16442c1898111ee2144225823f0a5205ac14b832c8b23164445841618826145c14781c51aa218ec31e81830abe129c14b887310522144225839102c1129e46b88830896129c25283050ba623622c1c3f70722160a2e9c4b711490ea63f683f7022a265428b87af1b5a18bc31485d308261eb40e283a901fe24141fe816b071e13f627f8bcc8753145c2af863b1a9e155442884fd07511ebe28b881911621ebc6fa47ed822a1fb43fb874302bf32d40828b911a720a3c0ac815e8fef04546a087428fdb04543f687f7072614ec18481050e851fde08a85171a821f946fa89668fdb265408a8c75020a17fa3f3c591124d1f96497829310b51f560b7817700451f163f2827b0fb117ae5c8811b04c50c7e14687ac82c308fc29485ea82bf0414147815f004232841cd8421081a05845ca831e8f5f36b444a478b89860752392c39d192917ee2098742894b130c6e285fb09491b6e08a87548c0b1814140887c8c0b237c44445ff903a22f22face1b0ad9075628b81d50abe18a46d186070be613840ecc1d31c8107560ea86070bd2060c65b81d91c81160e28b8583089621cc5b389988b0717d414b89050b0620a22fac62f0c621f542ed8be711fd160e3ea85d68adb15045b18cb689eb04543a64333860a09aa11cc5170bae176c2e08631052632dc43940c7847202f4063812483c7330c302411583c6) (ReplayFast.packedGroup 6 0xac2409c3cd17e10e1e049809f070d0e761ce82c8867714ec703432d865a0cea30cc41517610cb630c8d710659202e70586b48fef090464a47ed883631e23f3c06900d60a3a36dc35d085101ee242807b151d0e6e1cd8cf48d1f01ec65e40d981b203da33cc3b30ce3144413141998416066230ccd710dc517ae10784d887830d9c171408f8782023a2e4c24119e9165650b8b0705da2c222c1cdbd0819160629c84a70a2515ee15b84e28adf0fa44a740dd84e2037428945038a7635b2271c245048e008a253c24b049a008a252c4d909e50ff64f383c114610e7e29d839f049a144a1e8cb570046038c1d743a987ce1b9a1a5c373168d0d0e57c8739082e1cb219fc53d0a250cee37a8d6b0e350cb614286b0863f1c6c184c70904f21b1a0e2c27b050a1aca0acc075024904fe2f582608203130c5c940c780ee0f8408084b700ee0f84063813f02b207140f086f105020f9c49141c580ee0f84063815917561d7a0acc07707c2031c09f815903c20c240e283e70502202a0e2c3e71059056603b83e1018e04fc0ac82490a2e0c7c1968bab038904fe1248cb5027e0452184c3090f160a041f388ae86131474184816b196e179c5ad8c7707ce2492184c3e7110d04fe65d83930a760c24338813e865b031c3c587611aea01da18fc0c703c309244ca41c59b36138c6a7885082b30924252413f8542046c1e840c7818e265c05640c7932e0cb403b83e1022a358c284850b075e0eb419d831e80f714dc2414077932e01dc03d80c7097a0a7409f8115028209dc1418c3f0d6504fe08a8141038a0fb44cf82b109de2f4c20785551afe18f2063c077053a045403b8141018e04041f684b700f6265c09f82771bd63584383413f896e04540a0899f0a8218645ad86f1056208443fb81591771031e1ca833e80f701dc14e8077022a01ec06384bd028204fc08a814107e6078211cca9913b60bc454b41e1987e073638482750d8d031e14e811502020fcc3af83f30cda0fb425b8cb902820ac4108820302be2f4c20786db0aaa18fc2b080c7170a21d2063c16b0a0501ee03b8997018e12f403d81c5822a050409fc44509de0ac203dc115132e01ea063c0c7020304540a0844506820d0c1d68125072a0e4c1d440c7822a01ee1f986f480ef01ec1248077132e2d2c1248d2280f7073403d810100ee265c09f81c5018d04fe09f807a839b01ec08a810100ee265c1f680c7896e08e428b8ceb0c36031c675861916b6186c2f4844b196e05ac28e855519da20fc20b883c80f7040425b823900ee265c28b807b1a4607142b78ceb0c3618645ad81cd01fe046c1d7838f12d1073608a8d390542004c1c1843f081e2ee20e2c115096e32ec1c9853b01ce385c1d6407b8472145c08a83ed00f633ac30c861b0bd2112c2538ced07fa225a063c0c70abd040603b8101038a04046c38076838b0a0440986cc82b322ec20b88ae827f2d2c03b410180ee265c3788d610de502b65a58d2280f7031c2c14077932e01dc03d850b04922082041c105081901ee08a81e1096e01dc03d8cbb0726039c1d680830a76385a041c99703c2045425b807b1976039c03b8393075a0cb42998e1680f7078425b82390b2a01dc4cb85170ade03e40e68d9b02b2071403d832d015a0ebc04180ff027d02b608a84db085a042c090811b172234e45578a5915220a84009802102020e0c191857b15b62b5c2e480ad06560d2a0e6c07703c216040e645839172353c4564581896e08e42b78bab067515be08a8433888211141be842a87a3057c2224239822a0e540828d39004208e20f0c1e10ebe07843b0878b0dbd0ea621988188677046c63a41e180ee207c03b8bab022a12f403b8c7503c232ec418811b063f0d0422241e1822a01dc25e8c7510320414215837b088a046c0e6cc69075d031e2c088d480ef265c28b811507da0fcc6cd8077096e073412480c7010604140ac81c500f6145c1248083020a056407f813f07660b2c5be8c9e827f05641c7874310ca1ca2063c997022a0fb41f98077096e0734124813f020a145c6cd8159038a01ec08d83a701ce0a8418f8443081e10ac04f80c703c2149c292897c863f13bc2758383002601345d781810379071645888bd082e22c445e8bd1114904fe1d38249196a045425b83f31b360fb428b8d39051e0c2415080130042071428d8d13070608e40ac8323063e10e409f836d097e357218fc58319d108e65eb8c73081901ee6cd807a83b302541514077932e01dc08a83f304920cb20acc9991a9e2602063ccb5075101ee28b816b10a2353c42d40778b2a32d408a83f307da265c25e807b18720734150831f00ee0a3c0ac815f018e0ecc167833b068a388409484d105ca10e41b6813e82b31a4c347878b0cf1031e1f683ab0236047c221856f068d01de1508c39022a0fcc0e28159051a073c5c880770612031c61680550a3606ec0ec894111ad07666ae84c3098e26e20e6c11507e6265c196407b822a12f42ca83f307da265c2848397072a0e9c0e680ff01f20cb40ec81290fda01ec207842b07a22e041b588cf04e2063411c887311ae26040b585270fcd08e611c86f502d61b7a0ecc997022a0fb41f985090a1a0e540e6832d0542165407c83a517fe10e408e83471716360413888271b2a04541f985090a1a0e541d28347171609c4413830307da))) (q (ReplayFast.packedGroup 6 0xd5404740dd849a03722bec2950af901160ff8044827f090c09f40db8016036a326c64d0cdd0c260e283088c0b092c61640bb856e0b041d94081817602022ffc6050bfd250e01d8ba6867b00e415c833d05a511fe1ac847e924f142469a42eb9286249c17982ef05d628824a1c943143a0be417a8a2a943b2c5417d8a1c9287250c58b4a5d87e610fa52dc5070a1e257252cc0e701c6176227cc5150c5e2edc2e084f919d917861f48cc50bbe17842f4861d1b1a33b2341c683169d185e20a861694a714cc1274a238976045240cc22d1031287e28f8bb69437104c30b49db898a078a4ecc3f3075d0dae1b584d493af2524169499993320eb24dfc517089236ea4dec29b0c5d26ee22484689287250c59449b9872a387c31a482390460e2421f49b7936e26e426389ba936f130c26289b683cb0a6c0388b5f03c926c62248d7708ce339a3d6c4c30f5a33c20f1c1e309bd267e26288689333362c21f499587b603443e5498f83762636105819e903f207c130498b87e615324bec4c512f9261e2078d7693031794673497f84f21b8a4becdcb09c125d6082842a8bbb0dac2ee84b10bd502be09680ae92e7252422c8b97001a03b22bdc04f0af50cae510832b143d25be5f882e092d302540a24967892234424b2c0bb0109258e5fa8cf092c32cfc59282f714851fde06b8d928ba709043fb85d292bf034c084495d97e20b924acc2cd089633924abc01d001605f239fc73f08b925561ba84de905b0e4c1cb882c929f0b441d948a5914a2e1a305c5150c15252e1b98cae9293007c00780ec83af01b41b180a283a7075c5358a5d03a6299a4a3c961082a261a4a2cb89085111be16a846e9287249c17b8a2c9283113c24a4119937a0462434c44910d124e60658b72926f0b2c48548438596210a497c2270561077e0bc80eb04c9075e0eb8afb03b62b2a0ebc1df03ae2b12496c203046d11fe19b838888fb09bc289447b88f611fc289447988f211f2495c55d043924a600780548187012406180a288e70aec64b447188e611c203ac0750251249e4938a2305e22c7a493c2e905da28e20cec19d09a6070a492c7290dca0a0438540538066014a266c2951aa9120e26684829247030c696492185e20ba451346578726363a033c0e900cd05361ba8434816f02dc0a6464d8c9a195a48fc51719f52476285850f0901246e0c981c09233026448a82a28117142c045491584921f9a035c09b013201b40358cc092270e4c1f683da80d301ac0348c5692231484485cc4d19e12416186841d080d23fe14d855e91f3107422148f78e260a0437648ed89161252406c2af101923ae19a8ce308c1239e14186be91cb050422048e197b6116a431c6f502d61d52235c52d08d51306260886319ad237e0b38cb691b309c406e8cf701f1072e0e5828e91af27ec1798ad08c73003431c4035806a021a46ac8610dd5140e28180228aab38d4230412b826204ac4ea43c58a4e0f142aa4037806e3172468ccbb07da233e01e83ac918f0dac46348cb898a2f620c7c537031e21fc011435b86b60b9a464c19303792206249854c904710fc06484408a970fcc2a54805900a22040b28822900b05a40b38804918f083c26a48c3851a275a460c01d01d922f654a89d905e62a4a45dc01b05a522e654682f11511086e1fb810883ef075c0fb821a8313062410d48b7868213bc0658388916b05ac43e48b380e21b7a458c00b1161163e13b86f280c7018c0308a52829b05340e9858e9163007c16948ad8dd6105437348a984b6044434d48a782f62f8c452c2410076098a450c70d02721a8244cc2b91b790d3e1ab834f085d225e06880fa912b10746cf84069123102420683631bcd060601f8180911b375c13048838486144a43fc45105ba121a43ec517176e13e45f9487b89861eb465b487986e60b34434c4df19a6116a431c32909bd13c662684608907113c24144678bee18fa1dfcd050a81081e18d8406823f34845fa8c8281e3145c6544025809a01240038013045e06040dd4001804a000429f83f4804b03c432f4001813e10a432f8001004a03c6434866c804b196c025804f009a0f9443184f116622bd45548a81040e0222000c65b004a1a140d5809f085219b4008800710f6192c293865f07ca013457a804b1552013c59883bf10f213c408f812d05020a0c0788001015d047e32f83e518fd009604f842908ce196c32581ab0cbe19b42788011000e0f9443d83950812012c5548011000e03b408d811f158629f4096802505020a0c057487b821603b243bc27b0ca1216e42d887b066621da42dc65f10ee216c1f2865a90f7216c233c8630cbd081e233820690f32ee413683c490ef19b442d886d8cbe21a643181aa90cb0bb459146858cbe1054209868490c7105432d485b8a6619b4325853b10b309dc32848578a76341a429c40f06652146026804b0a1e141c138484f990211b2425c5391a0d044e14a81128f0307ec64541a584da06923b7c76f0f0115d606880f8819f008450d404588ce033c2ba80449093145c2af484782e60982422c24704c5210e0b18460908305cc5c14431827210c241fc06900da103241ecb3314850f6607a83db07820f62281c4a70a05109e28584268c9b0a04326482d8a72064c3d94829828230fa23ec47d0a25209e0a081289043309c0514819827a) (q (ReplayFast.packedGroup 6 0x15660008c108913000469740cf8002033a0e3c001038d11960008c2888770004313441980022e62051c0010145008e0008022881700045ab43db80022d621c3c4b9096201da195c4bb0966031a103c173044e099c0e1855b056106ae20c8c58813f00041d182070045027620584ad1a75024e289804f80022faa026c0010ffd0126000816f0faa11543b440138c1e2552008c2cf0759001e19589c680030004009804f000e0fcc40f4007809e00041f8804f00020fcc024840f009e000404f854908561424298866513b2013c000809d0022001c0768bed0ab208444be866a8093013c00080930a12001c008809d0092239407689d88093000429a8013009a01242a181bf1a11024e0278bd50001013e000804f002609840d5840f0e7e0a2c69880010d0a06aa027ca310001004e009865b0ce60002009c3b70002004c1f9886c802700042a4853102c6004c440887680970bb45734015889a1eba009c6650cc2047c3354001813a004c049804b0282000407482690c5a099a000c001002a19b2000c09d0026012c0a0866d0002027c1f0885317c222dc222404b8cbe19b4000809d0cce08bc108866b0cea0fa4012c4e51afe182200acaff0ca2214401240138cda199c04e80130002089c32486450536013c024801502c606d4330804b0cbe0fb45f08d1900a1012e1f4887c802b199c04e80150026215c3288523000208bc335804f00960984285873f1226103c1c6865e802b19b4009804f009a012c3258859124e214429d802507c20f6a009c66d000e004400980ed009a012c00a892710a200941f083ae804b02740268667000208bc0278af90a72122c25f8d32802b2164325401380262e1c4258163002a000404e8667045e1a4c343811f0d190056009884b10a6000404e8667045e2be2009c66d0c8a214c33e861d0002027433382270c9214544de4001891202740008bed1a29000624480010026024c21e814680270ac404e40018caa191c00080130912027404f809317da0e2c1c384bb0049000633680130caa004400380ed1a520054000401389121a2c04e8667056210f421d8c8909d611945f68049009a06ec04f80131a32208c1da83ad0966097c06f8d388ccf195432346598892370a244c6550d161224336801599760124026804b0c8e196457f81bb002a0ecc49388590cf5005600a80071a1e0b4a32cc853009a01245d681bb02c61962244c6550c8e19b402680490cce0f840e0848910a70f9c32d448989122f8457684948ccf1a2c429816310b610fc1f68ad70cb319f430d85e90cc2281c65b82cd0cce12cc32c4ad7853a027242dc68b10a6058c04e804f009a0124008800717da070407682b108720bac1658aed092a212c5034853809a01240dd468b809e012c345866d10b60e4c69483e110a6099c0b18bad07660b2c503c65115ae198242dc68b07ea000450382628d1719b432f804f00962bec1c983e90d16214e42d885307bd2bfe13b864a8d170274049868a95f7027404980010d1703a46b946558cda2bec32d865505062144345864a95f706841f386550506192c5c3884b10ee2be21fdc32907f52be6336866b1b0a1992264c4c904c92bd60748c35140f14441d74877800e004c25c817c8cfb19f42a0473f809e012c68f468b809a012c49385c88cab09f4328464389620452232c09d009a012411384648ab3027c00a8aed140e31c461b83f31bc5132e07483b2899314441d9446582e606ea20cc4391a1909a60748678813b2bd432a8877013a2be457a866d1706341c28d884b02c60f843328d850cd61984258868a813b2be457a8655009e01340258049013a09a449388510b92212c5c181630cda0a14321865b0cca342c32383e7145a2bac54f8c3b17860ccc32486610996132423284190526156422f873e90ef21dc3364af98c96195457a82810cd92bd604e804b009a249c4288e1895b3112416a845b1902339a518c6730001027604e82a282b304f40ac4921807a374a408c5171af91e2668d881105361e2206fc39501bd1a2e2a0861b0bd215b4641868a8cfb1484291867c91d70b344754865924228f44328b2c890f00fc61141358a1e142c2888487026a2472476c1af11d9248658d892114612b5e29184f095970a6c5bf450385aa2ce219dc0c10561023e19d850280c301840474797934226d44d98c0113251da628983a387460e8401147658eca1da43c8827d0f511da613c82850f2d1d963b2876904f61d9a523c4b50edd2216442829105321e62442c885052a1e0a106c2cd0419274e1f3873487fb1c6414086f2825b0ff4523412b825627ac09689d2958b05cc133462d8c5a04a208bc117186d21d65938aff09422c72438c86b10ea047c4384ac388aa0c6c25740d78a26098c06b84729573032c1c54113987a044a557c511072e0e643ea8c3495530a4c10981670e7d2a664a48d4280e70f8c1c8841100e5115e253802308ae33da45dc009117513361bb84cc952f005c0764a95898632ba2aec55d008505b60b681750045029e0538cb095272d6c6514a8195021c4a548c7190d8a09fc3794a898e961c6409c86aa95031afc13f86ec94d71474485458d81921632511c4b31445053e0fc814e94cf149c63341f7815607da43fc53710fd288608d895e80c7017c03148d187262342067c01b019d287628a8c2a811f) (ReplayFast.packedGroup 6 0x87c2658bb48a471dc450f88e2843f2eec381406781be02b403382cb14d61c0206fc923015a09ec06f8523146a087c3c88bb6843f24dc03340df8bea14fc0b98847158a091407586e90ce62d4c0cf821f01bd1ba625c8494840308040cf44cb852a0a4c3b6406780ce132a334c6e5060a1ba2160c2e505820eb2271c51109c5195608a876e80cf019c32a4591872e1642322c5170c5d156641f8644899f01a4313438d8a2a37da07dc3e712210056295801481a72c1c2fa806901a621041218b8317222e0c628817702de0f84074839912be156461b856f083a208206dc897108a03ea069cc5101d2036c2fa8069104614742a086230bc6186c2f4884118a2090c5c18b9112be0e64069804d02ee05bc0b1853f099e123c33483f5075a156416582cf186e1184207885d198a0e344a844cf8bea01a4411851d0a82186c2f4884118a2090c5c18b9112be0e64069804d02ee058c29f84cf07ea0eb416582cf08c2021c3908a7e899f133c33445f58f4a210408a88410bea036c3bd806910371c945c347a58bea01a412185da8ef71dec3c8c69f05361b323b8c7910536206a2fac84101b617d41f086930e67210c335c293052a1a622fac771048601a442085f50cd630d407485911722040c30e45f59082036c39987770f321dec46985f48ee31dc43ccc2430a72064c45b4771932e210406d87710eee036c42087330f32234c166890a8f33036c420877b85260a5413d876c8ee31dc43cc829b10551dc614982950ee11cce399883705361e92399c293052a1dea06dc84101b504fe287850b0a220b246c0848a81bf05cc5188cd081b7036c1208539032609c4034873281b7036c247882d045e30fc5c18243027e2e4406f84cf118f123c0a380c1019211e40e0482d81b6123c416484387ce1c322edc393197623442ed482d8546088c0c8445388a62aa2342c84304d1036e06d851d160e274c5db46699042241425e466380d2090c62880e50d15036e34282410a72064c1388b8701b6354c5c38163048214e40c98271112214741f0882d0cd2164c331482d970e05bc4528bad0c92229429c8193105a176416e8cdd118e3682399cb8311221c961208539032609c407a87250c391a164ca8d53048601a41f083e70e5e1ccc22584c310f21c741cc826104c60eb442c816f01ca1a124cacb050a6e0fb41c98cbb11a20eb4072899505ba01a42bd804c960f01a44114b059aa60fa436a87490f161d1257fc5110b22138a503c3c5140d138e12283c5129e138a57dcb050a0a2bda491c27b0e2d1f0631d8c76873314441cc839700991ef63de829705221f02447c22703851e3e491878f111d2be609a826294cf1c6414886f290bb1ec414d885c92d7130c53349478e0e09f436248e781f6225c1cc83ae906b06740e048338a3e239a3d0c947082625aa3bbc77710661e823b3ca590ece0a4c3b147a3906a1de414987a2906b0a5414d88348cc32e0c121866095eb08bc0e181c10416134a576c511048e1f2a54cccf90df10f6e6e883da91cf148429188f090a3103c42848939532239c62c48399976252442944cf848608bc41081910706133c279481790720a4c1488816907320e414b88928b1f163c3834ae78d6a09ec3594a99820e2a6256bc6b304ee1ac2557c4e315530f141314833853620ca54cc3951a62103420e813894b30a6c14a87c0946b09ec3894a31805a070a503c61d18a5064604a81911005272e26782df090926f620583ac934f089c5f64999852e0a6408a87788877110421d844492870cbc2214927850a1a5a1ecc53b07b110c620a84308eef0a4c14a87768e431a9439080710dad248e148888e873f2e5c1cf491385021bba47ec021001e05f21efc39307bd239e42c80ec91cb239c37648cf805e0eca23cc47909e5033e00780ce916f09c4448c24101f20344131487790b21562436c3e70d710f1607583c48ca3143432883ae90b71434228885905a60eb2429c8d110a5216646783ae90af23441f6885385a62f82428c303186d0f16072802281df105c1c8827101de0f12416c241175a35a441640dd81ba38fa425c1370d5120b630e8b8690473144121826102de05dc32485db81ca176a410c0690c4e1ffe0a1822d05611fde26189548fab0dd467041ab83562f5a3d7c43918b11cfe1c9873e8ed30fb45f0473f99760fb44cc469381d219ac1d7464b828232e432588e482732a646de4119827201c408c468d8a2e32b2321c4b90c8519863308b908d170e4c2ed44c9876613241cc839702f205c4011432f812e051201cc03904750ca602784ae800f001c51a8329065e272a343c0e915ea0ed41d7803f19e51a1616780228cfb0c2c55c467b8176022a33ac9a7186d19ce0df87a7037919b60df8923037919ae07486708ccf14344164665837a030c0df46618212257c4ab8c528cbf02f404243a3889201c4554400180020e8a047c001011d115e00084568cb700044a1465580022aba06bc00101ad05b6000816c8ca3000452c458d80021632325c001190908c6000823083af00040eb464980021fda2ecc0010bb1176e00085da8ba700042e9464780022fa2239c00108e516060008580831f00040c7464580022242316c0011041189e0008de687a300041e844e38002138a0afc00102bd0e0e0008382894f0004253461d80021f52307c00111f9))))) (q (q (q (ReplayFast.packedGroup 6 0xac40a380910fc101ee1fa800505d6217404c849700f6151c285826301d605f40108a348133026400281e9069511462128060869701a4102c04d097902660f481b30ade001404c834b007e06cc1528253093a2f8c0a988b70c6e036c347409983d206cc002809908a60d2c01f849d02fa2f8c010820513ed02660488099046d0d2e0f4800503660ec407583ad0a1214341cb849d17c61eca0d1c04b0346270c50a859505d2284a0f4c3f50ad20014298888a80f700fc1d58c22800b2e0c25c845100f6058c42082a504a6125c4c584bb03e207a40f68bc70c6e1284002868f1122239a002c4970c6e0ac421e834b092e0014264ca8f10c9128643686c686970b2c24b898b07c20eac5d686c7128e20cc2a0862109e216ec3f987fd06961faa002c2b10cf20014638882c800b15d424b8637087210f461b86c31442219457184a110ea29a417b8b1115e62adc55381f90009114603d817902e2210425c849708a201b45478aaf057212ec242c38510c911460f688410562251461b882c86d71534107c56f146101ee1b58a8f090a12e40bc817100da2abc00f82b908160eb41f98453108220ac2e98bcb00f6083c228448586d607b40b8817900da2abc15c84c9056112065c482b086d712e40f6817902e2210424084bb056222ec45882d30816174c15b8bcb0ce2216c0d9849d090a1634107836b087d216e1f983ab093a2be2338c481108205e425d82d3056e0e1433881b3093a0142338c8e307e913561b883770e4d12060f6817902e221040f484bb0562132433c80e504be19c463583ad10b612742848397081625bc5c0809909aa1202338c679056210e461b8a2104be0a3a264c17902e2051c04884530992102c12f83ad0a2614c41fa456f8ade242a1d8c67107611bf65178aee8b4f0e143ff8388808b09b40224041851216ac2b385050082029c51b458784da2a62194ca8f06d212ba183c6fb082e1bf20c5cd110ad202ca09dc38906be191c04d832882570e24183835f0909043657184ae8153127c4328a8f05ce2b8c14484af0692169c2d285a90b560a342df85730b0e159c4c18955000e25dc09580a9031604ec08689ec834b12cc1c2413394762ad45528c15161d01864e28a39026627c451689cf1432278c52080ab03f20182099c2f115622a7c5988b0b0266069251ccb0d14722a8c5948ab3167a07e45348060948b280c52f8a69196128be5868aa3156607e42bb4a25944a34ac5174a37805209b45254a118ab6099a4fec9fd15b60bc456942e185c22ef45c448f3890a110c1b3817d00420b82096c4a113ce04b413688f2940b00ec31a4505834e141414385ab0ace029c53182f714c928065028a0305de2802502c2f305f62ba24e2ca0515d60bc457748f984be2e442678a1111f2257a025c04b138928d6172886494632c94521883d05ee0d6c59f45858682161250fc095028d28460af84bc93ff14fc24a80d309391a3e5558af704da2bea102c0a1040a1a3a228c451090a360416449f782fa08dc0108157012e324c34748b7848214e445b49f388ee25be5f88b8112dd27ae4a889d5887a0ac24e4c9f913f60ba44fb49c5938a280a4e3ccd9196d27164ff82e91401270e0d3804b80960bdc1788ae48097012c57449c1938e273417489c89373284c1748a14816726340e04041851216ac2b38041014e02cc53882ed14d9266e17b82ed1539265601e803f04cd260e0538a7b05ee29ba4bbc9c1138a1df44e141f795fa16540fb89cc894328dc50884a11491256e51c8a190f0229124aac9d513e61df44f5483786ee20da2c2c43f00a20d9c2c243db8a1a14241ed495181963082474c4bd11d20d1a49ec977082e264a49bc983082e266a491c58b00aa03ac13349118986078a342c3ab059e1a12485c74d07c61cda469c385194a01361cc83ad075e0b3c07284e300990166601805904cd06de0db849685d7028446941b784c606dc072884100d205bc0da82b11712251442e82e70c4e2e44175895f19fa30da471c5310f49234e04b8b89198d03565e48c0d04c2035413347e1873221041218b8318a22e440bb816f01ca0eac4af8a07097a1f841878407068e384403f47a580d2090c62884530f49222e5c189b90cc1114e287845108a506de0db8c0291130dc44ad485d9572360c158483f868e12f241bce0909c920b66288b830486257c33081e9051d20ae420849c90472e246c148219a2214d412088a5170e05f40d788b68fc30ce436d8c368f4b0e9c289465d87ce19723cec3e70e5d1dc61ca858305721032265cc950bb216021bac65112610d3e1658cde83f7132c3b8412f990624f205ac37512aa053469b84e5069e07ec09780b488d7222414c879c889b1134263846a8f3f09f43f0477b8f3e222a3b6c4c319951a4e4af828e8d0b138c1314583872a160c698406780ce1c1449180678d0a1bdc03383e10e021a4c056869d052a386c70a46938d2602b2374c29105261b22342c27b0e261a143748769059633c42f3827d04ee2d6c35a86e30bea36d438a46858d0a019a374c84300cd1a161f487108a470f9c38e448787ce1a82184c29505221e1a134caff04c5037e3428c2e80cf019c06f81c50ded037e033853f0612037a10fcc2f01d2121c13440df84fa1ad2033c0df0e0a037c2918067015a17d410f4523908202b210fc5150a46) (ReplayFast.packedGroup 6 0xa740348399155e115407c845505920b6c05140a982e6223a031c06100f6068400282530a7e22344c58547173a34442598153040e05dc0b783850a12141c66780db03162abc5e484c90566021c15282c905ce2e241c280a880c32e0c03d80dd02a201a41cc83af01ba265403d8173000a018c0a881b700d20134043816f155e0adc15c801f0732125423180db036a06bc0b1894103420a94129825f08e611c428d84af051a0ac42068061085a0b2c0d38133087e103c0f4820f0666148c1b989d2841f28fc4f789e1140607fc2bb41e983d20bec0fb820589e21c820f4c5150dfa148c2438ce1178104ce1658b750a2a04cc0d1c79d090e2f04230829b16f904ce2788721034501861c2856f128a0182031c0dd00c6099c1d5881e80c703744ca807b000a12cc45d83990ad2207429f81a1054a094c0b18173035e06d403180870562036c0a885490a16098c099842d0ffe189c44a8a21051e12ac0d3c1a703d20a242d285a90ae6166c4bb895b1532280413688bd13c21e044f441e9851216942d585730ace029c0fb81e9149d07de17d82f114e507a6522877d14a9069e165836f16ea069c14485a50b5a15cc2d789770e4211842f785bd05fe0c041f583b9077a27920d3c2890b5a16ac2d78567014e068c17983eb14ea0eec52641a394fa2984528826d060d04ce4a2867514420e140ab845114020d0c099415789aa1d2c1b9871e81bb2e0c00280dd128201ec24a806907320eb403d816f02ee01a4557801f073206d400283f50ffe0ac433c856b04be027c4af89f3059204b6256828e81bb03745c1410d951e043206ec00500f605dc0b7806908162abc22a83ad0a86220a03dcb83000a12c400280dd00f604b20a9c5470a9a142c1d5826281bb068c06e8005034e12d4034895711fa07a42598bcb0cf203ac1e28153009e0ca40ab81f71462219425089510c6d07de1d3853d16f5055e1ed8157075907a647e83f50ade0dac1d88a43089e03ac59981530651069e0d180051316151c25983850a16141c13180eb096a054c47e832910c9068e24e84970a621e940d940dd800a037425a812d896613f206ec00500c6127403d88fd114e22dc172812d096603740abc9eb10c904b61fa836a80f712d40024063975a2eac29a83a716f612d44104041862a028a002cb8300f6010414e806900c605dc0b7822f07322abc002812d0382124c2478157075e097c29e82ba82af00140a8c3ab18a104b6117816f0416090c1c1812c800b018c020822f053a05bc034839900f619e412f8c3f075a10f409681c1091e0fcc0028dc1067d001603d867904be00140208063187e01a41cc83ad087230dc0d3412d835e11e44c64063800a010403184b709f9018e03d829d1796010403183ad0a1214341cb8549025a1ecc1728a3110ca12842778636825b139c24c84eb09160b842224063808201ec002867904be03ac14e80db1796018c1d383f307c204b41588439171e281447e8151093211dc02581a302ae0c0c0f4826d013308e44cd809883d31f6c3df87dd143a1f7a0abcc3714420a3a0a8c86506d213ca096c8fd1796018c27484ed10ca0b9415788f280c713bc4ea4041800a01a403d804100c6081403184fd16e21612031c0690d0a12f2020c07b000a19e40f48041075a01a41cc83ad072e1424286854901ba05445e587b305ca036c638867901d6054c03184bd064a0dec268842b166604b450441518696127206ec3ad0a121524286867904be039407580dd02a2102c4b781b7107a1974337404182ae010433c800503d2018a0fac26d15e5073e0e780950142133a0abc07b0cf2001421e82b10196080c03488f880c72194547883e808301ec002867903d20fcc0ab81b701b619e41d3825f01ca03ac1528253093a12544ff81a102de01a40d781b50ffe2abc22982b113e610e45c782c908e212f4187830b1442028c03181f50082289449b80ab03ee0ba450a84dd146507de50984dd145102ae4e08a3f142e07dc4f08357015615720f5c737082e1d0a0f4c1eb0c4906de24e8495035e22da0abc43d0562080c1a8407b80f62e0a06bc8e90c49026650589dc80f701ec04c83f5096e055c61f822f143e2e24309814701220e6406b84f3075e136412f88c681af055c0bb807b187e06dc04c83f50ade12dc5c48613000a021c117848f035e0a7406b40f98a7a220a06bc16f02ee051c0488aaf056e007c07c8b8901ae3164211810900c1035e0b78177155e0af412f853d01ad06de0ab807b187e051c0488399013225b20abc07b096e001427e81b701320fd400283b106d603ac5f1817d11fa055c3d98509075906de03d84b7000a23f45808099000a01ec1fa8c710762097c27682b1034f28845c8409980f62e7c04c84931bd22bd204cc07b000a02642a4850b11fa12dc13180eb05a631aa04cc07b000a02642a3850b096e098c1d588fd034e2e7c51a41a789de0ac45c48612813300142a18099001a2dec1d38c22813305f40758c508083012c4e1804080f7026403d81b70ade069c4698495041e290c40e8bbe834f01ec0db8099000a0a94129849b06d600fc24d856f12ae054c5f18a4315ee069c07c868e836f01ec04c854d0a92142c0db407b813200141fa807b02ee05bc0f481b50a8e1424285850700d2098c55784bd07560ce426488e886730d6c19c82c883d3)) (q (ReplayFast.packedGroup 6 0x164cb800480870fb43b482bb10a5001614e804300960ac40a18069000a189c20f873e809701a40218005055e0fb421d4043800a057414e8043000a12dc025804d00d20164636805f00da098c0328d2480db001402c84b701d6039403682e31a0605c4175406d897623f202fc069000a099c13080eb00ca138c16c885d068e12ec25980d680b30b7422984e30cad01360258043096e00141c98069009a1a141e68d2701ca016402f865b04be2fc202fc261048a1254059822100d9016616e805e8097010c034826900d2010c25b804b00b22e0c04680e5093600141c9807b01ee02943428b6f127218dc0548090814b126c1c983ad07c2024455c84bb03d1024631b81a680f70144342886480b312dc00283930a6e01645bd849d026a098c07584bb02f9016605282608097010c25b800500d201343428d2701ca012c02c816f0c3a12540598221045a21945b980f70c8e0f7c283839c80b301a40268685000a0e4c130850f048a138c24a82c9016619f4432404b960e0012021c00502ba001402588a5175a2e1c021838500f60164120853b17e20e4c0728b7b0cb6340c45d849d08f637c41e7813280b30904002853b17e222945d68b8702de01640728d0280f701ec0258bad00860e1424e808880f7012c0218059092a012c5d68043070a022202ccb8702c60904002872502e6034c34a86910d122d2443d404b80960574002404b812201ec025822d044201a4002805902de05dc55782d90145016602c807b00960884021849500d9024602c8043070a125412182630113036c432406d84c206fc122819e80b3012c03d8059000a01a4110822d05be028a02fc4530cae091c1228a0680b3012c034807b000a114c32b8247048a281c0078059179206d40c74059809601a400284530cae091c1228a07001e14dc576807b0442010c1c2826707560e7443281b100be12a409f404b98a2090c021807b01d6039402c849b070a0014130804b00da05c46818bf1056e0f34099406d83d201b2025c04300b201ec0f6804a80b301ec06a8043000a118c0488263093a04d4131838500b2265445d857a80b3313c1e7805902ae2a3457980891479024600280eb0cc501ee628804300f6024412f8b8281330bb4568409181ca03ac034800504c21a2c0b78495016501ee2408043070a0014152809904ce098c122807b03a205e4048849d155e02ac046863701f22c445798a3d151a07e405881890c6502ae16e813480f7099c034807b04c6099c0028385093a04d40328c4f17960f3c31b80590d6603e40fa409984860262052c49d0269026607280eb00860e140028261013205c424e80910d160f14046863701f202a459f83ab1026062a048c0911ae5026613080e501d6001402180690d1601ee025806d91fa0b8a025c4fd0315010e002815d000a010c117822b00962e1c5d6853b0726281202fc5370bb2122a025c04b00860014034822f00da2e0c1218c5100762f7c331805f06c20d9c16c8c37155e257c0aa405f80be01ec274836c80f710844af84b103cd017e1b1805f07ad01b6021823300d208940514065932a15ea02fc3ab09322192025c1b700870a740328151056201b4002806507c2051c0528b890c26287c23284db054a094c1218c51170600ec33184b90962037426c84d3172230c424c8a210342081c0218cef081e012c04c826d06661c22021c3cb009602641368505138207f4512805f034602ac021892b1371019614e806480db2f7c42280f680cb2e0c1588c5117be00ec1218147014a02445c48613143e119426d8005054a094c10781a1160e2bd442081af02de192425881cf09b22e4403683ad10ee0fdc5b6807b1402019417d82f3153a029e2c38a7080cb07f4053821d0b3616642d485bf00ca09b41434065918627744f4806513bd029e50b82ef142901ee4e2807b03f208742cd85990aca2fbc0a780a703ef07dc53b414f939e053c507420f970612e425884fd18e21982103c3c91b5e30da102c2b5003e0c8a0f4c0a1012e08da0dbc4ef070906b656082f11579016602c89e6834f1b143638d850d81068e1aa834d1455062e24c848482e7113c32b41538a522442099c96102660be417a8a3c8267289c17d8b2281f303e4095c37106ee1fba07cc7fb06e61fa206ec4b1094902a636383e90d79021e60e8a10800b265c002407b94322c341788b0a80db090c031c95f1a71018625784bc80b32a9c17b8a9a800b00144918059045a0cea002c00509622e0c036800500c212cc45d406180f60184036816f01ba07040b18995059602a40318399155e007c167808701f202cc1218c5109120eac28d812b0a2a068c1028a7e82571ab43aa8acb0dbd03e600f824104de11ca06ec07b045a08840d6816f00da26540318061053a01a4557801f056e0b3c06e82430a7a11ca06ec08b0256098c06dc3ab00a101b603d8061000a01b45c3826104ce070c0df80690a2209140758221045a2abc0cf80db151e03e2036c06100f600140bb816f00da04cc05981c102a6006c048809b05ca12cc06e4153975a03941208399009e11f2099c07b00c201b40e0816f02ee00140348399155e036c54783170622169c43240db889e0b24121847a80db01ec0b7817700c2001411680db00da2a3c55780f9862e0c4406ec38910c9036e03d822d044205bc0bb8063000a) (q (ReplayFast.packedGroup 6 0x68e2f480cd0de102fe3d887b90fee1eda042c579039100d666a80bf12ca00d40428c550345073e2628cca83930fa46628371059a033420984150662011c17e41c585021baa0e0c9130e2906de1f3884305021b9a0dacb4d050226120d3c4c30c1506960a08ce88347110c22283ed0701065e44c8c70832332ec468839307da25241ec80ec81030204158418f87d21baa0c5c373066905360a68782831314743e0417982f20a6414b869882f31b2414d869a82ef0fa40aac1550eea0a5c3c34155853605520b7c6f10532065c37841558532203a0a8cdeb0de1053e0a687930f05053614d82991011051e2d9860c827f001404741358d7e0a1438940d585760352099c0010c6904663a183050e51044e18f810d838a202a06bc95313260c144d940d596f6307a069c5cb078502ce380827d0d7d0246000821e811f023c1428e0a811f000457340898a5a061c4278caa810f059c1fc407f83be09840b88aae80c7165c35e401f8d7a0f9435c401380260532000c0010ad2007c03180d70cde206c000406380021e6400f400180020574031406d87e62eaa031c01f026a000429a813e8003018c25b800080c7007c5c380d702c601b2027c5e700972d6c69040018002078400f4001803e000429d8243170601a40b7804f108e0e7c239804b028e31440708dd901ae0014418807e80032e0c1218847009e007c62880e11bb2035c002800100c637a403fc0590231018e1218847097900060278b830486211c0258b91020e007c1508c5100d218740bb816f000237640b180d7000a044c25e8de9070601640318c71112a111416585eb0ab604cc5bf895313661eec4d78071098e023c06a406385420e0c6f48113020e0eac08680d30121013e258804b170605bc0bb8c5101ca01a40008aaf06361034002814f01fe035c121884700b2013c07081630226021c165807f16fe254c3dd808910d5012e6288243108e2e0c0bb816f00d2018c059801f0096115455740b3970602cc628816f02ee090c4238063029f01a4072840b009e386400f40b381ae090c4238b83000a016462880e11bb2046406b8243170605dc034816f0816211c628806301ca013c557869302c60014258814f05960eb425680b2829f21c402c8b7f00fe24ec4d7893d042e25f2052c2d50149034e18180d2827f09040728e3f09ee04fa0a4c4170c3d04660a4871b0dbe1ca435681190e9904ce4398aad10d5035e42080d6821b33fc71f8133035e177408641478736370461240878002021a09acbad003d035e002801f0482051c00f8241029e04d45c3816f01ae054400d845919ed05465d6816f01ca14ec12084730726389206bc01f029e2e1c0b78bad01ca090467b845501ad053e09a865d027e05dc0b78163026a001400f81e10e66102c71282cb16fe1e72062c0e501d6008c15d80c4826b007c1208005026a051e29c81930bea113c46c41359706058c00f81e1000a04d209fcb87003d04d609a851f0f46354a09ac5410c3617a45db877719061e8a059c3ab01660b22046c8b913a1016602c808d107504ce2218c37065e3752089cc6d186e0f041618c8c811b0164046410d986e107421b823109e5042605b84e081f3296c08640f78142067a06ec76b0ebd036e1d78c490a12180206bc069140d03560fb89ce81a71d7c6fe875a818b03ac4de40b3991e0d6c4a182e6816313143ad401f932e007a055c10507420c6c20640a5889211a4640845c813f054c3a8409588ce3482048c5090a0e0b22047c08f05de0bec519408f947e0bcc597408d852a1dfa043c31b059101fe3018b7f136901ee0e18201037d01b63b0875b023e1d5202cc29b05261ea2024c4490eb5007e0028049003e00145c1816f00b201ec44085490a12314403483c5002201b4220844506ba01fa03dc01f07e6016603d8b8302de007c0028059054625a411187e5010d016662880e500d22e0c0b78243003e01ec0bb840b078a0044002806d00b102261b9857e80b3111402c8675083a01fe0ec838880f72e0c0b18243108e0014022807b096e12c40338729179e1d5203dc00500da31441d580e500d22e0c0b783c5003e05dc1218847000a076403f807b086e07241518c7500b208242028ac3107d01ee121800503b2314400f80e500f6110a043c1c10322263203dc2a300b2028468b8c3680db25a4151401f80d22104002801f00ce01ec1218b8318a22e4407080ff00da220402286ad0e9a1c6c3aa8517022501b60028c5104860a8c5c180951246088c5c880ff01c205bc03383e100da26340e08493096e1ca4356874d0e360dc42be407b803e00141218b8318a20a8c0b7817701ca0f1404a80a1081601fc02c838b00f6004425e407b875620fc18784bc80db1e94035c5311b11019610282c88093076449140458cd61e4200fc4b1170605bc0bb8aaf000a0114121801f0092027c02fc7950851012600f8058808b00145c1816f02ee2abc22a801f081606841db824318a2198c289898d0a6612545ef805f1246031404a809700b2135c259831b00920eb415b81570089017e0028b8302de05dc1218c510cc6102c55784550a2614cc24a801f034a016402483ad056e022202cc10918e9013629289da809701ac047404982ee05bc02483cb013d0106020862c800b2e0c0028057010e0ac2022cb45154e2bcc59d80451659) (ReplayFast.packedGroup 6 0x36c4097403596f20ac2017c29d006a14fc196864d02aa00bc02388d102d9011e0178155038212e41fe851f0ed20b2c262817f1542267c2f382ef0ba226ea017c1550a7e193419680350306064c0b68175037e00bc333894f008d05b60c9887f0ce6129c0d1816c808f060c29f832d006a199c0a8819307d2055429d81a707fa0ddc3268925070a0b3459f8b230c0a22c433683ab008d060e29f81c102a20fa40c14155806a14fc19681550326199c0c581ab8cda06fc4678672831706dc29f832d02aa064c0b1851d0ada062a0aac1c1089206dc0aa853f096e384c4924155836e070422483fd1776186c31085e90bee15840aa8aa0834f14fc1968229090606f470281631029060e5dd861b0bd21124676814789762492023c16d0cf611ca00fc01f050a2d3201ac4b9006a14fc24e40358972011c01a81470976089c5f680010305051e00083fd0976051a0d1c0f51be1051e000853f124a0dcc16681a6808f0a7425d80010a7e054449283e9059a0714000853f006a0edc24a83fd08c60b342f0837107d2147467584130f5a0efc30d8047028d00d625d80350346269c000853f124a000416681b7035607162478659038106ae00082cd07fa0dcc0d3c7ad096a38120d1c29d0a7e0fd4000892502a217842078675068506362ba8df0806b0a7400084bb0069062e7028539089e092446c4035836e14fc6808035124a058c16684f909e20a6414a8521110d05460e28710829f0074125818d1c7d02161d58128804b00140218025010a2fb41138142825b00441e84025808604b40a1808517da192c414821107c2163c0a786e506e600920a7c0430c960f8413b86cb016b0a5c45a40858086190c09682a50316163c46a8043021633ac30d86210c4617a42d985bb0ac2178c05a80850dc902d613b814f0ca6193c05a412d808612dc0a8864b09660f84096858e82a312cc2c781511ac2062e1f488d482ff33ac31085610bee186c2f4851d08922a843da84c505d211a2096cd6102a102de1a28d3c815b00840bf408f835604140558cb301ce183c09640438086023c0568043800a062c0d182770de209f402182a5016d068e0c58043054a050c0d08705016f12dc25d858f02f202da0c5c4b3008503c63ff818a816f130c28b8e15034e03c405b8cae831724143134043808600040c5800503a5062e0218001006a058c0c58067179e12d40d141d383a609ec3cf41d38fae236a0d1c53f0eca07ec13e8a5883170014021414d99062a4c2f34043829a010c0a7414d80861b9207dc03b0b9e03b2066c6390301010e021803502c603ec06686f1006a058c65b8e150bd214743e0814302f212e40f440fb85322f3a066c0cd096a05e2066c03502c62f3a021c69b04ee1a7201ac1a3006a23dc01a814d0316010c5c38884808705345c3818b03a60a4414a804301f61e12021c0350316074c523878d0086033418485ef06e20fa42f182a90869074e01a818b03a607b407dc03503161dbc16680fb096a1e320f6c88705321e6a0e9c03503161dbc021877b096a1e341b885e112b2103c1818305186e11aa021c14d0a760924021418b834600d429f818b12490726493869e8317062c0d1cb870299062e0c580350a2a18bc2e080cd1c09062e01a853f065a05346a983e1006a062c29c844f0326236428881e6831726fc0e04177889e16020a6c035029a04320aac7b505d2339a0a6c0350a7e04fe0008d44806b0a7401a813f028502fe00086ea806b05340008155006a02fc44e82990f5500d601a8001029a0fa43d88299117d02fe0a6800102aa1e2401a8ceb0c4215840bb80bf0346233205fc299096a02fa0bbc14d0002055425c878882ab00d40e4814d829a0fa401a871f031600d4351829902ee055428a855f0c0e1d2c3b684b50e91062e0bb8155029a0fa400080351136231425a86f10313112c261887882ef0534000803502ee05341f480350e3e145431785c1006a062441786d48313055401a814d000205dc1f48001006a145431885c711361a8c40788c500e2226c166818a82ab12e40a68001006a05dc0a683e902aa00d438f4155829a0fa40aa803503a638040c489bf10bd074e28a86150bda20bc0aac14d000200d425886f1155a0b2c1f0800117c226120a6cd53029a0a646dc80351aa6053414c86a319d6188c2f186210b76186c2d985e9010905366a9800103a605540a688a30347358425a86f082ab33ac30d8d53000200d40aa84b50345055667586230bc618842dd861b0b6617a4000808502a9074e25c8d53000205e20e4cc4b1aa5071e22483d4806b0a7401a4189845e123c464418387da20e201ac035000a050a01ac001058e074c0e381d3000200d40f48179096a1bc422581891ac2130c0c183e10946072433441d380020b1c01a81e903da07d425a851504ee074c38241f584ee1be4365816b179d07b60008d5307c220e41d441e98002163a0e9c55f0311071e13b82990d39053e13b86f8806b12e409f80350287352c6a68ad6806b08bc00082c7029e0f840bc80351072079c5e0839508662fec0a1840f087e0df427581c703a5053e0008ceb0c3617a4258814f1aa5079e1d7885913ae0eb2044c4490111010600d804080230e5c00841df91da127209cc3630271074628b88e0826704cc2c4416f8a4e185a0a7c16f019a053a0e4c3951125)))) (q (q (ReplayFast.packedGroup 6 0x8640f2871f0f16053e2598748808b002c0a481e1008a19ac28b814f042621242d88607113e2a24156414f8cd61b7410c8d48808b078428b87190d9a01141bb8d9682931af40f087670d6a145c36286af06ee336a06dc29d01b614d42a3848d02ba0524005812f0a2e02a413f86e91bea1b9a054c00b0e1a02a40a6c37f0bcd052600587bd025e04060ae800b0291036e14e80c502ba002c5488235025e05ec0a6814f0202036a0a7c21904fe22b456483771c222dcc56340db80162a4409786e30d9a0a5c28b870d01b6105466484b30e15053600587bd001604bc0a4c517028f37d435c412f8d7a1c4413f86ea82030f8c38640c582c62e1c06240f5833235a471f40ef8d7a1ae436080d10d6d031600580bb825e1abc0b486c88077252405d400b922a000400c800b007637a414e84b91b3500ee00c8001053a00ec0058d9b096a1d7c2258761098621e40a3403b80da002c14e80010076299a04ac4c7029900ee005829d012a03144b3800100761b8c15386ef178a328a062c00b12ce0a4412c811f0e29025625a829d0016000440b80c5000202542fc40c592ce1e3a04ac525098a0ddc0f1400b853a002a039c0e712420eca027c2af037500460b580a48017002c0ae800b0a6a2f54005801112ce01ca008c00b1bd2004406280db0a2e259c077804f15420b2c63883e1012a35241558ba881b71c5c38880db0e1903be3ab87470e62036e20a83770a4e0402062c5170e6a37d43a5401180160574005853517aa002c4b3801100e737a40628425068601cc3a58095812a1cb2039c4491bd2000428b80db03061bcc39a853505aa0f8c039823d04aa25740778ad5035e2cd206dc5170e820d9439540c58e8e1e8428b87310eb200c61f18bb28023002c4b38de9096600c44df80108063145c3a387230c2a157c2e285df06e20b341988303186e103c21783e30e61004639380950e39002e005800101ea14ec65d8769002200c4062824912620aec4b9832b10ad031665d83930a76064c062848f10fe196c0d540318032000407a800b00221d7c4688cbb07da036c00c80010ec2130c2258393018a03b443c89250c0a00c2008c4b1001603d43b482cb00321d84008817d0eb5004600c80010ec203d400588d107260fb428b819302ee113c00882dd1b42249425f894a81eb006439b85170a4e053c3ad80f509621d7c2638149098e149c0008117081e15440b0c63d0bca37e207ac14f00321cdc07a80190ec205843ad414f8032000439b8527049214e40c98df3029e23642ba850d089e0ecc3af82cb02e61d8424784b9030206aa0b9c4c312c6154a0a4c1490e8503d600c875f0eb61cdc3b084d101ea006400087610eb6131c39b800b072a05cc4928905092a0b9c2814173898e112443c41618032058407ac743082e03d20b0c001098a11240b08879124905861ca8c47081e03d616a89b081b7145c2af86070c5217cc3ad87611022058426081470dbd022e42887428017022c000801900161d6c4df84b71249034616686830af1022e00580190ec21d3428b837702fe1d6a018c01107a20b4407383b48017002c0c983930116123c4e582491be60a8407a86650462132c018818e8117002c00c874d0a2e1d841bb824902e62a543af400b81a20fd424786670a72053c0c980db00160eb40628e3f00460adc045412d8e9a302439b40d1800200643b083f50a72053c0c985170016102c1d683af018a04b407640c5849a0344062412d825a19441e8801f056e302c657400b801621642888e3e834f11240e841a386e615520c1c377030506461bb816e831f123c48d4095812a071a0c5c4151361060e28b817f898a32ba0bec04f154105d62e881c682db2fd4550416786ee10544654151959a2b3c17889c8805f0ddc43d401f969222244d54019805e007c004801902a205f45c381510a7e055614e832c82a3007c29f8001053a1932097c16b1c7103160c98df0816b3024368401f853a007a049c16b012502ae06580a306fa08da049c5170a01007e04980ab000202d400f802f0d9a1ad40228167018a26443b440c5805e1c3402283e71aa5024e05580b5003e00bc142866b018a14ec12080010726234465d876901ca0b2c0498aad0d85031614280010d720f9c017866b1aa502a636686b519561c5200fc0ab000200bc00f80b501521b3435a80450726059c1fc84470b9102a6000802f0a7e0a1433580a91aa5007e0558001005e145c00f8ceb0c36188c2f180b50392031447f86cc818b145c47f80c4816b0784055c53f065a02ac05a812f0a76234465d80ed049a03d41388193032104be05a81b7005e1dbc6a940b5816a00bc09786cd01561da41658e0f0dc502d609781b7016904be01786e90156145c09783ed0ed20b2c6be8375038104be01786e9036e354a05ac02f0d9a02d437140ab82a202ac017876f071902ae0a883e902aa02ac38783d302a102ae017812f02a20e3432a8e230156039c071845682ab00bc14086e9031e354a097c02f036a04bc3b781550d9a21f40b586e282ab1dbc0da8281100e1b9a097c1b51a820d0c19940c5850a1f0c3e384310ec5011e4c08608807735bc378402f805e01a40178b87175a00ec0b8840b048200140f0800103922abc0b184b5008e0f841d680c5059614ec5bf82951085011e28e8ceb0ada21f430d82950bd2) (q (ReplayFast.packedGroup 6 0x14c4248854a80db12dc3728327018a1bac37680cd01361bbc37a8525089215e41f9815d0bce1b9c2e882d500da220423686e1030e1ac2062c327018a1bb2080c6eb0dca026c37a837102ba0402062c6e501361bd406686ef01a20312066c6e501361bd42a283f30dd60dc406641018dce26240b740cd87c20fbc0b786e6813714fc04d40cb819a1bcc03084b10196036e25c80aa819b1ac437682cd06e61eb437880cd096a02aa066c373059a155410a84b50d91032e3768097053a1b8435886f1196e179c2f485d10c0e113437780cb0eda1bca065c6ed0de232dc2f785e301961bac2a283e1198a389c45640cb891a14c42a540c582ba1b9a061c6f50137026c08940c187da110205fc1190ebd02f60898005012d02ee39488b30d5902de40287cd0f7e05ac3ed40ab81760592050c00b0e11018e2618108802b2ddc2ad894e802300cc008800b0e9a018c43080be802300cc0508b9d0e8e02ac2a385330e5a146c05b8749002a1d2c25c86d500221d1200acd2108ce005205bc033173a1d1c258874b1a4218fc2b081cf09661c7a055c4c5098e1d2c25887488143028401986ea8147287c5bc88348143016c01980010d7a09e400287108137002c038c025058d016e02d811300161c24012870080b7002c01986ff14a61bec20a805b0e0e0ddc4658b9d0e05016e005805b09621c1202dc00b14a61bec01986ff082a151c29880c50e05010e0058113004a1c22019c00b008600cc4c587088067010c02d803313161ab2019c98b0226001401980430e5212ec02180330e521bd436f87551bba12cc3af40338066262c02184b90ec20dcc0c687548067010c019898b0dbd00ce193804300b6026c06d898b022602843b080a30eaa08bc0388327059a02ac3ff80550b1600cc52b40ab8002070c0668a6e8147000402180a48143026c000804313160294038804306e623ac3aa409b8086026c13a898b0086044c00286f48137262c36340438a7e044c002805b0016010c0b840618016030202dc14900b62fb432581411972080c0308bd30146030c05e8129024a25d41e483ab10c9025e0058143039a1bd2030cbed040632e402d80cb0145016e04d80a1012e016c1ac835f02be0df40c1864b0156269c0d28103051a02dc2868060816f057c05b83b301ce04ec25e40ab8306002c02d8bed0142026c055800502860df40af836f13161ca43b08101031b0b343d684b50ebd060e00587948293262c089405b9316016c089c1130291016e04b8b9b17a600141f08367031a016c4d380b710ca00b42b18826816f05041d583a5104e048c05b85b480b705045f68b9b0306016c0f788650756209a0c6cbed045e0e1c080416d82da1c1a0c2c2a5029102ce00080b28183237406041658dae1bb40b286be830724b4158410998ee18fc2b08d5d0b26042448840b3801602ca0bfc52709861dca0bbc337063a11fc1c28639116233f463741138002044a0b8c00b058d05b637982730e31003600688c082c30fdc212415593fa235c17d82ef13f10306370897f0d61014e0608052829f06b44fa41138016044a033c02500cd05260058d44828f05b46bb413f827e0c7a09ac47515c504be09786cd0432084c36e412f842a084c38c40cf85ce0b9404b8928807700ec17240a590c61b7a00cc0551a5a233a005c915014a0064000800b000a057407240a5826a029400c8241031a065406740d781ae1e5a052c019025e029209acbad00310296000800b014a039609a8754814b09040008535175a03940528b86825f001400c412d858a289417882f716310406472875481eb0f8c35440eb882a0312022c3770089036e2db865f1bb2070a034c4111991006600c829d00d1031629381611c0501fe1738b3080330064005875480d3002c47b4059976221443084049882a01162178c7b1aed0066005829d1502259c005829d00321d4c37685190e2601fc3a74019801637a4540400b80320114337800b0092016403482410bb5002e03480c5009201a4120800b175a2e1c0c680eb17c501660348059018b2eb45c3817101ea01260348b87018a011400c81e100921c6c14a86ac8093058c024405980d20784062810101b6058c022801900b201a412083f9088e33da024c04907f1040603481e1008a006402c88490c7604b207ac241019f033c1e240db970e01a2062c00500d102d628b862881530a5c049406980160554022c04500d214d45ea80a8808b14d45ea804480ff0a441904045808a002c0548241175a01fc01080b5048214d4688815d091a03d205ac0a9008a090403f8bad0042002c0678535092e093c07a40a9808a12e429a8d63053a002c0978a91016a05740058a91025e03140548191110d031613f81910e1902d629a8d630016057428b8147016a0a440c887e2816b06443e840a9843222b441b40a5978e38fa022c0c5053a036c02280a902023444246851703c2057438886d50e5a1a8c3a382130a5602940f284c7029e1c7a054c29d018a036c022810103c20574054866b109218ec05a8213029230244504149909216c415640a9808a0a740ae8d11091a02a2080cd11091a002c08087f90892320c2f385d11a2212343fc82410a6a05743f8852b05aa11b40c28e3f01ca255c1324101801607843b38100808b002c14e80c501b605240f08517008a1c44351874b0daa) (ReplayFast.packedGroup 6 0x1cc0058027003e00ac01186910d02054c34a402b82ba0fb4013801f070a0eac007839300e6038c005802b0082134424a89b71689010600d85370bb20b74032402b8226056414f8040804f03a403140138ab6015405c8124801f0574007811b00a6044a007ccbb0c860e4c1d98079057a003c1458656801f004c65d80790b220e4c1d9800f004e0adc03386410016036408584950056047402e809280570e1404682a5029e055c02e8adf147a2c44553802b035202ba013cc0700aa02e4094401387260ecc03c82bd056e16440338005075e0f843208cbb0016036405680270026162c60e8074804f036403583df0cae041460281df1239004e0d08385000a0a940858495011a026c1c2801f147a2a9c01380af0e521d343b080b1002501e61c983b309760b4c0338087072601e470e8093851a07ca043c64100b9019e320811280c7002c033817080bb089c05e4053925e02f2011c0230c1e072a019c01f0066035c21a867f08b500f60a889c905ee0262019c9a9129a26ac0c489a080631124043401d8806216469f83ae802b00140248c6b0a9a007400a8bab09261c0413a86be803b005400e8752802b007400a8bab0e0e12e462d81b30a9a20745d5849300a60054129817b016e13ac0aa40158a9a09d400a849300b1005611f801508920b2c00e80c300620b5c2f885a304ba00cc04a84b50eb900ce14b801d0db900c600a844905960964346401d802a31ac165817d18b61cbc635801d09b6103c2a48509082a105c3a2873b087e05dc203401d803a316c397401d802a35dc31e85e50b9a00c426285490a3611bc16a801d19cd00c663582cb002a00c40198147133e103c1b7843e80672eac380403198d60b2c00a8c5b175605f44778167120100861a08384803b09b427f83c6802f0b94173802101ed005662d81b30a92146c061812b002a005c44080310066017400e803d12e101764bd886f082a0f8c425892e803b316c0d985490a3604ac00a80171102030c01880330a3200741bb80ef0e61007644081a10a92146c0d98c5b054a0074031803d096a25e201ec3e3032100ce0d082a5133a217c4d28063096a268a018c2970062024c4ce4031852e14640548971135a105401840178256030c0d98bab002e02a448482750ff9005e01985490a3606cc00a87f90f92316c3fa803d054a12d400b403d882a30cc09b80f48067005409581b318b62eac01988f11212240c4128169096a24340a68cb6806709d4095401d802a04ac2a485090366316c14c829713321de4437884d0966310c1f1841506ee0e142128b3c802f1b1440080630ff9005609582530a92142432580150976079a00ac5490a1227641d6803d0c9604ac12981b318b603b400e8181103a079c00b801500ba1d3c019816b02a901762a485090c9604ac12981e706820eb200bc5490a12276409582530c960eb401e80ed002e040a029c05d00a60ac2061c5490a1203841d740b3818602cc04d41658c562ec409b83e102520ed4037834e82bf0e5462a833d0819052637c87010dee0e8c36541438d8a043638382790e3100fe01f813281df0f8c30c40db84e6016a062ccb711be0164000816b0091025e024800100b101a616681a2806701a401983f10da100ce01986dd07e6031436c81750bce2a841658c6a806712e4019849300d3016400582750d9501660a186c500b20f8408686b701221afc04b81b301de1b0202cc1490d7e145c08686b70c5e170402c80910092096c0af405980d2016435c40698122057404b4059821a024406d80970a622e7c5ea810d0d6e1b141b986bf059a052428b86bd00d2016435d40db8122012400586b3047e025c35b81490d7e1b042bc85f10b4603bc12e80db0d89057e0cd86be821b12cc04880490d7e1b0c25d8ddd0d5d02460a186c50122043435f86c317ca12ec0ea86ae821b04340af81650d7a0fcc343416582be04340b28ba30d7105960a486bf02861b1404886c3109218ec4b54091896a0244086414382be12dc5cf86c10d7e1adc0a489be821b001408686c7000a1ad434b81430d7e1b1428b815d0d72059435e898b07e60f720b2c3e30999050e00286b50d7e2e7c0a186c082bf1b1c35f80c38016030a0a4c149000a1ad414a89970d2d052602482970d5e1afc25d84b509721adc36186c508962f9443c412b800a0122077c4db02920c9c23183b702560fcc077412b8d8a112409584c502be1aec63882cb08b621a42f3836f16b6261c21f415f8722105c4658d770c7617a42ea83fb154104ae19386c50d7a04ac0af86bb0822232a0afcc710596267a0a4c15d0d71050e34b8295096e26fc35b413f8016219a061c53f01850436005810c8277002c09f411980162372084c00b0bfd040e21d82b0820312e404840cd86e60b3467040cb84ba002c11f87088187009408940ab8a7e025a024c049012e01b60ae806d0de6030c05583770dd502ae03686f301860dbc373852714ba0dcc37286ed00da1bcc024840f09661bc42ab84bb0155030e37680490186032c37240c380da1bcc02484b309761bc4055887a809301b437980cd0dd6012437388ad0a4e04043e784b30de1012606180490dde124452940498186057403686f3019a1bac1bb86e713120122066c0c300da1bcc1f986ed018a1bbc06685090a660eb437382cb15b103365ea80c2818b))) (q (ReplayFast.packedGroup 6 0xbc00a8543003a00bc01e80150a860eac1d284971032002c696801f00e20abc011c129004600e200fc02f002a0eac01e8543074a007c0f884b5024e0a2c06a407180e2263a042c747082a1cc203ec41700f9020e380809f0ea501f6209872c80f31c34388871903161c4a03bc5b90c8901d60298073023604f402180011742075a033c067008b014c022407382ba00ba038c15b037501be5438a8305d22a2a036c1d90f2a0e2a035c3f708550006206800080d30c34000406786260002032c3190001018e083800080c304140004027804e117a02ec00b02d9003e139800e80b7124c017405997ae0002029c3950001014662a8000808b101c00040439a620002020c70104e61c4a01ec491005500de35083910d3a1a8435286a7047e14bc0d3401f9c3a04ca00dc0db0091000600d870f003e0002012c533003b373c015401b803a003e01380968003003c00580370002009447d400180360004005802503b9006e013801b000a1f4a01bc0270016003c08480010f89007e00a83f3002a0fbc395803300921ce401b8415002a0f84013825b00b215a439e80450e8212e439d801f0da500de20a801507c2009c02c85690e7a01143a084b90e7602a436940338002009c04840318ad200aa017c0b3001d00ae02c8027804e01240028031005609e4005802f1706058c08685290e26164c38b84b5025e12cc034870a806300bc002802b04fa003c01582790e262e7c0ae87151aae022425c86cc804f0a0c013402b805610b401b8033006201b201bc1a1017a001401581a10016016c1f989970a9214c45b887030d3a12e425b8148805f068401b402b808200f4019802f0342002c0a18b9f0016040425c87010e061a7401586ca808300cc29f802700d900f6019853f004e001403640338342028401e81a1006500f600280aa805f06840178005006f02ac0138048805f0684017803380860392017c033005e0ddc0d0800b0dee018438082190a2e139430385e9099a037c34e403389b606841f083dd00b500be00586fe804f009c017800b04ea1c040188b9f0e06057437d80eb01a21c1425986f8805f00cc00a83e1006209d400587070e0205a4017870502ba1bec20a84b5003e1b2a019c1a1023100c60d0811904ea002c00986fe804f09d4050401f852e146430c8e0f10920fe417480d2803b002c716401b80160a0c13b87d8801f009c024801b003a00c401b8395003e0a5c14c86df0d5a003c5eb808307ea065a00fc03300361d7c06e801f0606247c3aa401f803600cc01380490a32037401b8c37081e007c30f4037803a1d34019876100621ca400d875f10aa1d0a019c0310e5200743a6801b0ebe009c024851900661d0c2fd80370532190c356403796d213ec6d3403380361d7c3aa844b004e012428c839509721b7c05282970cee13d42cf8257019500c600d875f004e01243aa8ddd09761b7a00ec027003600dc019801d006202ec05f87290ebe1d54052844b1c5d00c600d8037003a02fc394875f0eaa112c25c8761059a170c106401d807a1d840138033006e00c438d801b0cde0e5408b8139083610742068419003a0d4c158403d806e1ca400d875f09861d542258878806700dc3948755059a0104082804100621c6c1ca8755028200dc019801b0ebe009c09285830ee2103420487ed057e0eb421b8737005a149c01e8173014a12e43b0404180361d7c3aa80310e36050401b8729017e0104092806f1bbd010600d875500621c6c0a0875f01fe01046cc85d68083006c01b80bf0e861ca43af840107fe0e4420780c10e6d00de00d80370976031c3aa40378976006c3af8755006e009c02486ad05321b7c0528040806f006c3af80e1004e1d542258cbb0e6e12ec25b80a50ec211742f38b5b01ba149c0bf89c701161542019c033097600dc2e080270092146402886ad053218ba028c05101c200cc018871b03e2209a028c03302c600c438d80270092014401b85f10b46032c14c86ad053a1c2413a89a70d8d014625d8032806f1d5400d875f02c6014464f4033806e1d84013817b00361d7c3aa844b02c600c438d805301c200cc25b872901760b346f080bf187e1ebc08b4053804e012401b876100621c6c14e8709047e006c36f87550ebe09ac25b8051859a1ca201bc02700921b7c14b801b0ebe1d540b184db006e010606585a10bda031201bc02702f61b7c3aa80310e36006c3af80490cde038465d8737001612f4384852f04a20e3c1c880f10e8500ce0708827018e01dc01b83e11735006e3aa801b09661ca200fc5290141006e0138049096a1b7c25887610a32006c06686ac8037006c0058027096a012436f82970e1214a428c866f17fa103c39f808f03d5006e0138049096a1b7c14b80a5064e12c43a6801f0036168c06580e1004e012428c8165081e02742fd4031804e0612015c29b0061009e002813a80470d14042401b8a2e153a009c3f3002900260048a96801f0574089800f0026048c0028137024e01f41c983af07660b2c1f08cbb02ba002c0af84b9096a01c406b803308961d7a009c4b90726009c1d680e302ba003c039800b005605642ac801300462f7c65c84270fcd004e1c983ad00e6004c071801b056e1f2c29b8bdf0c4e12541eb835d00a100ae48c8023056e1f2c2858c74804f12e425a84bb07da038c0ae8393001e) (q (ReplayFast.packedGroup 6 0xac00380290002016c004801b003e105416a800f007a2cd2000c00100660124003802900e600341f08011008600ec00286db00e6000c02689111436019c3ab4011870a055c002400f80720b9a003c011000300ac00580230002007c00980070062005c00c82d50892131402384de800300d40038005007e00042208031081e004c00788cb0e05004e01980350075001e01180068013006c00b400780160dbc0008031006a00cc2228003002a001c0248013098a0024690863d0bca11a42248744800f00541bb800705aa0f8c20a8039007a01fa00ac049002a09cc4818377121d005600a837700410006000800b0071002617482d50011004e483827300250026398800702fa007c47782731155001e00f804511e90006011801d0002001c005802d0011001e0178025000e01ac2858061004d000601b80250001007601a8025182e032400e836f006a0102022c273115d010e01d804906ee00a2020c32b0966020a000c001054500fe000806c807b000402f403b8002017201cc0010f2900be52e802e806f00044b44035910200ba018c379005d00b600081d88053000409f4027800231d2012cbab005d008e62d802e80430004499401f80021c3200ec001028900660008712802f000438a4015800224fa009c001126900461f9802e801300040a54005800200bc019802b00921464004849309722204002801100361b341f0870d052e1862004c001005e00cc024802b0016017400a8491002e09cc38180730df60b540048001005e00cc015801500161244024801704e61c0c02e801300e61bec16a83f3031604fa00bc02f000200cc015801509221c5402e800b00e61c3416a8017001300244738b29153a0eec4654017800200bc015801509221c54039870d05aa0fcc03c4015805e000401980490026017400d801504b2047c5ce8714802b00bc00080110066006c0248519005602d4025871506f20f8430c80730e19004e000800b00810026039881d0581001e5ea802e800b009401740038a4a149c3984001800a000c0008007068a3352003c0050002000c25d81ef010100160178073002a000400683ab0596000c0028013000e12d425c8009097622c4015800b125e2e244a28d43008a086c024815700fa00dc5458a79021e2ad2004c02f0002004c0104007805e0004009800716d6002c015800900410036018802e800f00ac003800d001600bc2b480010dba124c11784f3096200242b88d2c801b00bc0038569005e00041658003002a0014009807307c21b6436b86d10daa05e416a837700ee0bf2003c00b000e12dc0178001000600140bc80490ad20b2c006802f0026000c00082cb000a01240bc851900e638343a2872f06ca1d3a006c5190ea62df45704007805e0054001856900020e940098007143e301c0068543007e18e40cf804e801b00bc0008c070006004c50f8569055e20d2004c02f0ad2124c57a4007805e005400280490a32000c0bc8073000215a440e83ab0596004c1f08c3f02ae001c004800d05aa1cd439687d50e39003604287590e8e33243914009950a29c40888aba800f1a9c35086ab06ca1a8a000c02f003200040dc8003002600d2000c019000201440158007001600bc0098073092600541c28003104624bc1b7800507c20072003c02f00320004028803d0006001400980730076005a000c02f002a01cc00c803d000a000c4a482e5074e002400685430026000450f89450056124c41180170016010c0cf80f300c6196c0dd40018056002c0178015003224bc001803d000a003407d898f122e08b40d88073112e124c4a482e5074e00240098627003e008c022800116e60a341a38157000e00a41768027153900a66668a9914d9009e0538ae8800f0d1c4e68007141a27ec0ed86ce8047019403484bc803f00bc00a8019007a000c002892f129201cc24982e500260f8400b836f070a0076259804902f201f428c8bb10e8a1d2c36a874902d617f437f401782c2005a00cc01d056200bc00e802b0a8e14242b48003000a004c039822d045e006401687a7019e015c2b1894f00a205841c2815700fa01bc55f8a7911522b7200cc02f0a8e14241d9802f0056344400c85690006001400680fb00f50076157802f0006004c50f802b0ad2344401a8834803300bc2b48d110006004c11380a3125d000e01780131446000a00bc07d0259000e0178013000601cc00c80170a8e007428483b301ce0ac411d812500c2058414687a7173a00ac03e892f003e03e408a4017805e005c00e80030a8e14241d9801300e601d40b0807d02ae2d0200cc02f0026190a00bc02f0026190c017801314460e12001c02b005e00542a1810b002601cc15281a11b9e206400b802d003206e45c6805500a61674511828d070a05840f984bd093e01f40ab8b0314f2000c5874017805e004c039801700a60164214836300c2000200bc02f002a150c6e7803d003a004c039816100fa005c288895d1446007e1c281570589005e0178013002a01cc03e8161001603f42a18dcf034200f400e810b054a0ecc511838502ae28ec5528b2105da00a459580af026a005c1738abf16862bc41a4811b024207fc55a8a790262009a00ec02f002a007468883ab173a00ac40c8d2d0046082c00f819c804700bc00a802b003a344440c83ab1006007e4068022803b) (ReplayFast.packedGroup 0 0x1600cc0248073001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22268 : (runProg 6 (evenMask 217) (s22268,get4 s22268 0) p22268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h52 h54 h63 h64 h76 h79 h93 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s22268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5183,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1161 71),Z6811,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2320 u46 46) u61 61),Z3808⟩,⟨⟨Z295,(R Z5321 u114 114),Z295,Z295⟩,⟨(R u28 Z1407 28),Z7050,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2660,Z4364⟩,⟨⟨(R Z620 u29 29),(R Z5488 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u36 Z1844 36) u52 52),Z7668,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u57 Z2946 57),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z915 u114 114),Z5812,(R Z915 u114 114),(R Z915 u114 114)⟩,Z2071,Z3456,Z4939⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5215,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1213,Z6858,Z1213,Z1213⟩,Z2438,Z3862⟩,⟨⟨(R u71 Z332 71),Z5369,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u95 (R u93 Z1590 93) 95),Z7275,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,Z2735,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z689,(R Z5619 u114 114),Z689,Z689⟩,⟨Z1921,Z7809,Z1921,Z1921⟩,(R u57 Z3021 57),(R (R (R Z4853 u12 12) u76 76) u114 114)⟩,⟨⟨Z970,(R Z5841 u114 114),Z970,Z970⟩,(R u121 Z2126 121),Z3568,(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5261,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1265 121),Z6878,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2503 u110 110) u128 128),Z3885⟩,⟨⟨(R u71 Z365 71),Z5398,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1700 65),(R Z7481 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2826,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨Z800,Z5648,Z800,Z800⟩,⟨(R u118 Z1962 118),(R Z7846 u52 52),(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨(R Z1021 u92 92),Z6714,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2207,Z3672,Z5060⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5294,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6967,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2586 u52 52) u54 54),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨Z440,(R Z5437 u114 114),Z440,Z440⟩,⟨(R Z1813 u100 100),Z7585,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4784 u12 12) u76 76)⟩,⟨⟨Z859,Z5791,Z859,Z859⟩,(R u71 Z2016 71),Z3335,(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R Z1098 u54 54),Z6759,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2242,Z3760,Z5116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5197,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z6816 u52 52),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R (R Z2344 u110 110) u125 125),Z3828⟩,⟨⟨(R u7 Z304 7),Z5344,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z7156 u52 52),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,Z2664,(R Z4688 u114 114)⟩,⟨⟨(R Z647 u79 79),(R Z5494 u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1897,Z7713,Z1897,Z1897⟩,(R u121 Z2956 121),(R (R Z4811 u12 12) u76 76)⟩,⟨⟨Z938,Z5819,Z938,Z938⟩,(R Z2079 u100 100),Z3503,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1221,Z6862,Z1221,Z1221⟩,(R (R Z2452 u79 79) u127 127),Z3873⟩,⟨⟨(R u7 Z336 7),Z5383,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1618 28),Z7287,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R u118 Z2748 118),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5625,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1925,Z7823,Z1925,Z1925⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z982,Z5848,Z982,Z982⟩,(R u106 Z2171 106),Z3583,Z4989⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5277,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6883 u52 52),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u57 Z2509 57),(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R u71 Z369 71),(R Z5403 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1706,Z7519,Z1706,Z1706⟩,(R u63 Z2842 63),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5725,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,Z1977,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z4885 u12 12) u76 76)⟩,⟨⟨Z1046,Z6724,Z1046,Z1046⟩,Z2220,Z3696,Z5068⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5299 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z6987,Z1341,Z1341⟩,(R Z2634 u52 52),(R (R Z4036 u12 12) u76 76)⟩,⟨⟨(R u106 Z485 106),(R Z5458 u114 114),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u36 Z1819 36),Z7613,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u118 Z2908 118),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z879,(R Z5796 u114 114),Z879,Z879⟩,(R u71 Z2022 71),Z3357,Z4919⟩,⟨⟨(R u118 Z1109 118),Z6763,(R u118 Z1109 118),(R u118 Z1109 118)⟩,(R u36 Z2259 36),Z3776,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5202 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R Z6827 u52 52),Z1182,Z1182⟩,Z2402,Z3833⟩,⟨⟨(R u71 Z318 71),Z5348,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 Z1513 62),Z7211,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2701,Z4716⟩,⟨⟨Z663,Z5599,Z663,Z663⟩,⟨Z1903,(R Z7725 u52 52),Z1903,Z1903⟩,(R u121 Z2963 121),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z950,(R Z5825 u114 114),Z950,Z950⟩,(R u57 Z2095 57),Z3528,Z4953⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1227,(R Z6867 u52 52),Z1227,Z1227⟩,(R (R Z2477 u46 46) u64 64),Z3877⟩,⟨⟨(R u7 Z340 7),Z5388,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7379,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u126 (R u118 Z2800 118) 126),(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5632 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7827,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z3046 121),(R (R Z4871 u12 12) u76 76)⟩,⟨⟨Z1003,(R Z5857 u114 114),Z1003,Z1003⟩,(R (R u106 Z2186 106) u122 122),Z3615,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5283,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6913,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u121 Z2547 121),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),Z5409,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u106 Z1756 106),Z7547,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z2872 u127 127),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5740 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1990 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4890 u12 12) u76 76) u114 114)⟩,⟨⟨Z1076,(R Z6746 u52 52),Z1076,Z1076⟩,Z2226,Z3732,Z5079⟩⟩,⟨⟨⟨Z267,Z5305,Z267,Z267⟩,⟨(R Z1391 u92 92),Z7017,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2640,Z4130⟩,⟨⟨(R Z514 u12 12),Z5476,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u36 Z1825 36),Z7624,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2923,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨Z895,(R Z5802 u114 114),Z895,Z895⟩,(R u36 Z2041 36),Z3388,Z4926⟩,⟨⟨(R u118 Z1121 118),Z6775,(R u118 Z1121 118),(R u118 Z1121 118)⟩,Z2274,Z3783,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1200,Z6835,Z1200,Z1200⟩,(R u63 Z2420 63),Z3858⟩,⟨⟨(R u71 Z325 71),Z5365,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 Z1519 62),Z7267,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2716 u100 100) u114 114),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z678 u46 46),Z5604,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1911,Z7800,Z1911,Z1911⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨Z966,Z5833,Z966,Z966⟩,(R u121 (R u106 Z2119 106) 121),Z3546,Z4980⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5244,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1232,Z6874,Z1232,Z1232⟩,Z2487,Z3881⟩,⟨⟨(R u71 Z361 71),Z5393,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1692 65),Z7396,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u118 Z2813 118) 126),(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z774,(R Z5639 u114 114),Z774,Z774⟩,⟨(R u118 Z1953 118),(R Z7832 u52 52),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u121 Z3059 121),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z1015,Z5866,Z1015,Z1015⟩,Z2194,Z3654,(R Z5044 u114 114)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5289,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z1299 28),Z6955,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2556 u114 114),(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),Z5415,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1802,Z7554,Z1802,Z1802⟩,(R Z2877 u127 127),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5748,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2007 71),Z3318,(R (R Z4895 u12 12) u76 76)⟩,⟨⟨Z1081,Z6753,Z1081,Z1081⟩,Z2238,Z3738,Z5094⟩⟩,⟨⟨⟨Z290,Z5316,Z290,Z290⟩,⟨(R u28 Z1399 28),Z7028,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2652,Z4246⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5481,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u36 Z1833 36),Z7631,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u57 Z2939 57),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨Z907,Z5807,Z907,Z907⟩,Z2054,Z3428,Z4932⟩,⟨⟨(R u7 Z1135 7),Z6799,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2306,Z3801,Z5173⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5188,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6813,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2334,Z3823⟩,⟨⟨Z296,Z5325,Z296,Z296⟩,⟨(R u28 Z1409 28),Z7149,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2661,(R Z4446 u114 114)⟩,⟨⟨(R u93 Z631 93),Z5489,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1871,Z7679,Z1871,Z1871⟩,(R u57 Z2947 57),(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R Z916 u114 114),Z5814,(R Z916 u114 114),(R Z916 u114 114)⟩,Z2076,Z3458,Z4941⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5216 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1215,Z6859,Z1215,Z1215⟩,(R Z2449 u79 79),Z3863⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5370,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R u95 (R Z1604 u79 79) 95) u127 127),Z7283,(R (R u95 (R Z1604 u79 79) 95) u127 127),(R (R u95 (R Z1604 u79 79) 95) u127 127)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5621,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1922,(R Z7810 u52 52),Z1922,Z1922⟩,(R u57 Z3022 57),(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),Z5843,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u121 Z2128 121),Z3570,Z4986⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5263,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6879 u52 52),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R (R Z2504 u110 110) u128 128),(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u71 Z366 71),Z5399,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1701 65),Z7483,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z2827 63),(R (R Z4764 u12 12) u76 76)⟩,⟨⟨Z804,Z5718,Z804,Z804⟩,⟨(R u118 Z1966 118),Z7847,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3105,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R Z1022 u92 92),Z6715,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2210,Z3674,Z5064⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5295,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6974,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2613,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨(R u106 Z473 106),Z5438,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1814 u100 100),(R Z7586 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2902 u54 54) u64 64),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨Z864,Z5792,Z864,Z864⟩,(R u71 Z2018 71),Z3351,Z4904⟩,⟨⟨(R Z1101 u54 54),Z6760,(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u36 Z2247 36),Z3762,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6818,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R (R Z2345 u110 110) u125 125),Z3829⟩,⟨⟨(R u7 Z305 7),Z5345,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z7164,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,Z2665,Z4694⟩,⟨⟨Z652,(R Z5495 u114 114),Z652,Z652⟩,⟨Z1898,Z7714,Z1898,Z1898⟩,(R u121 Z2957 121),(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z942,Z5820,Z942,Z942⟩,(R Z2081 u100 100),Z3505,Z4947⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5236,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1223,Z6864,Z1223,Z1223⟩,(R (R Z2453 u79 79) u127 127),Z3874⟩,⟨⟨(R u7 Z337 7),(R Z5384 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1623 28),(R Z7288 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u118 Z2749 118),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5626 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z7824,Z1928,Z1928⟩,(R u57 Z3032 57),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z5850,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u106 Z2177 106),Z3585,(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5278,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1276 121),Z6909,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2512 57),(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u71 Z370 71),(R Z5404 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1712,(R Z7520 u52 52),Z1712,Z1712⟩,(R u63 Z2843 63),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5728,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,(R u7 Z1981 7),(R (R Z3121 u92 92) u122 122),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u93 Z1054 93),Z6725,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2221,Z3718,Z5069⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5301 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1344 28),(R Z6990 u52 52),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R Z2635 u52 52),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u106 Z486 106),Z5460,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u36 Z1820 36),Z7614,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u118 Z2916 118),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z882,Z5797,Z882,Z882⟩,(R u71 Z2023 71),Z3373,Z4921⟩,⟨⟨Z1114,Z6764,Z1114,Z1114⟩,(R (R Z2265 u12 12) u42 42),Z3778,(R Z5142 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5203,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,Z6831,Z1193,Z1193⟩,(R u63 Z2404 63),Z3837⟩,⟨⟨(R u71 Z319 71),Z5349,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1515 62),Z7241,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2710,Z4722⟩,⟨⟨(R Z675 u46 46),Z5600,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1905,Z7731,Z1905,Z1905⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4832 u12 12) u76 76) u114 114)⟩,⟨⟨Z952,(R Z5826 u114 114),Z952,Z952⟩,(R u121 (R u106 Z2112 106) 121),Z3531,Z4955⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5241 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1228,Z6868,Z1228,Z1228⟩,(R (R Z2478 u46 46) u64 64),Z3878⟩,⟨⟨(R u7 Z341 7),Z5390,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1659,Z7388,Z1659,Z1659⟩,(R u126 (R u118 Z2806 118) 126),(R (R Z4753 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z5633,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7828 u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3047 121),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨Z1008,(R Z5858 u114 114),Z1008,Z1008⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3620,Z5037⟩⟩,⟨⟨⟨(R Z188 u76 76),Z5285,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1288,Z6920,Z1288,Z1288⟩,(R u121 Z2548 121),(R (R Z3991 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),Z5410,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7548,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2873 u127 127),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5741 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1993 7),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z4891 u12 12) u76 76) u114 114)⟩,⟨⟨Z1077,Z6748,Z1077,Z1077⟩,Z2232,Z3733,Z5080⟩⟩,⟨⟨⟨Z268,Z5308,Z268,Z268⟩,⟨(R u28 Z1395 28),Z7018,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2644,Z4154⟩,⟨⟨(R Z515 u12 12),Z5477,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u36 Z1827 36),(R Z7625 u52 52),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2929 u128 128),(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z901,(R Z5803 u114 114),Z901,Z901⟩,(R u36 Z2042 36),Z3422,Z4928⟩,⟨⟨(R Z1123 u94 94),Z6780,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u106 Z2280 106),Z3784,(R Z5159 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5209,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1203,(R Z6837 u52 52),Z1203,Z1203⟩,Z2428,Z3859⟩,⟨⟨(R u71 Z326 71),Z5366,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u62 Z1520 62),(R Z7270 u52 52),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2717 u100 100),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z679,Z5606,Z679,Z679⟩,⟨Z1914,(R Z7801 u52 52),Z1914,Z1914⟩,Z3018,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z967,Z5835,Z967,Z967⟩,(R u121 Z2121 121),Z3547,Z4982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5245,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1234,Z6875,Z1234,Z1234⟩,Z2489,Z3882⟩,⟨⟨(R u71 Z362 71),Z5394,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1694 65),Z7469,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u118 Z2818 118) 126),(R (R Z4760 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R Z5641 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u118 Z1956 118),(R Z7835 u52 52),(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u121 Z3060 121),(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨⟨(R Z1017 u92 92),Z5869,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2196,Z3656,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5290,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z1302 28),Z6956,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2581 u52 52) u54 54),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u65 Z427 65),Z5432,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1803,Z7557,Z1803,Z1803⟩,Z2878,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5750,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2010 71),Z3322,(R (R Z4896 u12 12) u76 76)⟩,⟨⟨Z1082,Z6756,Z1082,Z1082⟩,Z2239,Z3739,(R Z5096 u114 114)⟩⟩,⟨⟨⟨Z291,Z5318,Z291,Z291⟩,⟨(R u28 Z1401 28),(R Z7029 u52 52),(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2655,Z4254⟩,⟨⟨(R Z543 u76 76),(R Z5482 u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u36 Z1836 36),(R Z7641 u52 52),(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z2940 57),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),Z5808,(R Z912 u114 114),(R Z912 u114 114)⟩,Z2058,Z3449,Z4933⟩,⟨⟨(R u7 Z1139 7),Z6801,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2316 u46 46) u61 61),Z3803,Z5175⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5193,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1165 71),Z6814,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3826⟩,⟨⟨Z297,Z5341,Z297,Z297⟩,⟨(R u28 Z1412 28),Z7153,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2662,Z4590⟩,⟨⟨(R u93 Z635 93),Z5490,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1879,(R Z7683 u52 52),Z1879,Z1879⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5817 u114 114),Z917,Z917⟩,(R Z2077 u100 100),Z3469,Z4943⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5217,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1217,Z6860,Z1217,Z1217⟩,(R (R Z2450 u79 79) u127 127),Z3866⟩,⟨⟨Z334,Z5371,Z334,Z334⟩,⟨Z1606,Z7284,Z1606,Z1606⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5622,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1923,(R Z7813 u52 52),Z1923,Z1923⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4855 u12 12) u76 76)⟩,⟨⟨Z976,Z5844,Z976,Z976⟩,(R u106 Z2164 106),Z3581,Z4987⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5264,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1270 121),Z6880,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2506 u110 110) u128 128),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u71 Z367 71),Z5400,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1703 65),(R Z7510 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2830 63),(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z5719 u114 114),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u118 Z1969 118),(R Z7848 u52 52),(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R (R Z3118 u122 122) u128 128),(R (R (R Z4883 u12 12) u76 76) u114 114)⟩,⟨⟨Z1023,Z6718,Z1023,Z1023⟩,Z2212,Z3675,Z5065⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5296,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6977,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2626,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u106 Z476 106),Z5456,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1815 u100 100),Z7605,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z875,Z5793,Z875,Z875⟩,(R u71 Z2019 71),Z3353,Z4906⟩,⟨⟨(R Z1102 u54 54),Z6761,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2248,Z3763,Z5119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),Z6824,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3830⟩,⟨⟨(R u7 Z314 7),(R Z5346 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u93 Z1487 93) 95),(R Z7165 u52 52),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,Z2697,Z4702⟩,⟨⟨Z654,Z5499,Z654,Z654⟩,⟨Z1899,Z7723,Z1899,Z1899⟩,(R u121 Z2961 121),(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z945,(R Z5823 u114 114),Z945,Z945⟩,(R Z2082 u100 100),Z3517,Z4948⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5238,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1225,Z6865,Z1225,Z1225⟩,Z2454,Z3875⟩,⟨⟨(R u7 Z338 7),Z5386,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1630 u31 31) u64 64),Z7291,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u118 Z2755 118),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5628,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z7825 u52 52),Z1931,Z1931⟩,(R u57 Z3033 57),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z997,(R Z5854 u114 114),Z997,Z997⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3587,Z5010⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5280,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1277 121),Z6910,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 Z2518 57),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5405 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u36 Z1724 36),Z7539,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2852,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5736,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1986 7),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u93 Z1060 93),Z6726,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2223,Z3719,Z5073⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5303,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1349 28),Z7011,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2637 u52 52),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5474,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u36 Z1822 36),Z7615,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u118 Z2917 118),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨Z891,Z5798,Z891,Z891⟩,Z2024,Z3382,Z4922⟩,⟨⟨(R u118 Z1115 118),Z6773,(R u118 Z1115 118),(R u118 Z1115 118)⟩,(R u106 Z2269 106),Z3780,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5204,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,Z6832,Z1195,Z1195⟩,(R u63 Z2407 63),Z3840⟩,⟨⟨(R u71 Z321 71),Z5350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1516 62),Z7244,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2713 u100 100) u114 114),Z4724⟩,⟨⟨(R Z676 u46 46),(R Z5602 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1908,Z7798,Z1908,Z1908⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z958,Z5828,Z958,Z958⟩,(R u121 (R u106 Z2115 106) 121),Z3534,(R Z4960 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5242,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1230,Z6869,Z1230,Z1230⟩,(R (R Z2480 u46 46) u64 64),Z3879⟩,⟨⟨(R u7 Z342 7),(R Z5391 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),Z7389,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 (R u118 Z2807 118) 126),(R (R Z4755 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),Z5635,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7830 u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3048 121),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z1009,(R Z5860 u114 114),Z1009,Z1009⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3644,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5287,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z1290 28),Z6927,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u121 Z2550 121),(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),Z5412,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u36 Z1773 36),Z7549,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2875 u127 127),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5745,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1995 7),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z4892 u12 12) u76 76) u114 114)⟩,⟨⟨Z1078,Z6749,Z1078,Z1078⟩,Z2236,Z3735,Z5085⟩⟩,⟨⟨⟨Z287,Z5310,Z287,Z287⟩,⟨(R u28 Z1396 28),Z7019,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2645,Z4170⟩,⟨⟨Z535,Z5478,Z535,Z535⟩,⟨(R u36 Z1829 36),Z7627,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z2933 57),(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z902,(R Z5804 u114 114),Z902,Z902⟩,Z2044,Z3425,Z4930⟩,⟨⟨Z1129,(R Z6791 u52 52),Z1129,Z1129⟩,(R (R Z2293 u76 76) u100 100),Z3787,Z5160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1207,Z6856,Z1207,Z1207⟩,Z2429,Z3860⟩,⟨⟨(R u71 Z328 71),(R Z5367 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u93 Z1580 93) 95),Z7273,(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,(R (R Z2718 u100 100) u114 114),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z680,Z5617,Z680,Z680⟩,⟨Z1919,(R Z7806 u52 52),Z1919,Z1919⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4850 u12 12) u76 76)⟩,⟨⟨Z968,(R Z5838 u114 114),Z968,Z968⟩,(R u121 Z2123 121),Z3550,Z4983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5259,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z6876 u52 52),Z1235,Z1235⟩,Z2498,Z3883⟩,⟨⟨(R u71 Z363 71),Z5395,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1695 65),(R Z7472 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u118 (R Z2821 u114 114) 118),(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z798,Z5643,Z798,Z798⟩,⟨Z1957,Z7843,Z1957,Z1957⟩,(R Z3069 u127 127),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R Z1018 u92 92),Z6041,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2198,Z3658,Z5057⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5292 u114 114),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1313,(R Z6957 u52 52),Z1313,Z1313⟩,(R (R Z2582 u52 52) u54 54),(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R u65 Z428 65),Z5434,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1805,Z7558,Z1805,Z1805⟩,Z2888,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5789,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2012 71),Z3326,(R (R Z4898 u12 12) u76 76)⟩,⟨⟨Z1087,Z6757,Z1087,Z1087⟩,Z2240,Z3756,Z5098⟩⟩,⟨⟨⟨Z293,Z5319,Z293,Z293⟩,⟨(R u28 Z1403 28),Z7031,(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2657,Z4334⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5484,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R (R u36 Z1839 36) u52 52),Z7662,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u57 Z2941 57),(R (R Z4805 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z5809,(R Z913 u114 114),(R Z913 u114 114)⟩,Z2064,Z3452,Z4934⟩,⟨⟨(R u7 Z1141 7),Z6802,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2318 u46 46) u61 61),Z3805,(R Z5178 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5195,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1167 71),Z6815,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2342 u110 110) u125 125),Z3827⟩,⟨⟨Z298,Z5343,Z298,Z298⟩,⟨(R u28 (R Z1415 u12 12) 28),Z7155,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,Z2663,(R Z4686 u114 114)⟩,⟨⟨(R u93 Z644 93),Z5491,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1894,Z7707,Z1894,Z1894⟩,(R u121 Z2955 121),(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z926,Z5818,Z926,Z926⟩,(R Z2078 u100 100),Z3471,Z4945⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5218,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1219,(R Z6861 u52 52),Z1219,Z1219⟩,(R (R Z2451 u79 79) u127 127),Z3868⟩,⟨⟨(R u7 Z335 7),Z5382,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1617 28),(R Z7285 u52 52),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5623,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1924,(R Z7817 u52 52),Z1924,Z1924⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5845,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u106 Z2166 106),Z3582,Z4988⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5266,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1271 121),(R Z6881 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2507,(R (R Z3978 u12 12) u76 76)⟩,⟨⟨(R u71 Z368 71),Z5401,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1704 65),Z7517,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 Z2836 63),(R (R Z4766 u12 12) u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5721,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R Z1972 u110 110),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R Z1044 u29 29),Z6723,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2215,Z3677,Z5066⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5298 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6980 u52 52),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2632,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨(R u106 Z484 106),Z5457,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1816 u100 100),Z7607,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u118 Z2905 118),(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z877,Z5794,Z877,Z877⟩,(R u71 Z2021 71),Z3355,Z4908⟩,⟨⟨Z1103,(R Z6762 u52 52),Z1103,Z1103⟩,(R u36 Z2250 36),Z3775,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5201,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6825,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,Z2401,Z3831⟩,⟨⟨(R u7 Z317 7),Z5347,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z7167,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2699,Z4714⟩,⟨⟨Z657,Z5500,Z657,Z657⟩,⟨Z1902,Z7724,Z1902,Z1902⟩,(R u121 Z2962 121),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨Z947,(R Z5824 u114 114),Z947,Z947⟩,Z2083,Z3519,Z4950⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5239,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1226,Z6866,Z1226,Z1226⟩,(R (R Z2475 u46 46) u64 64),Z3876⟩,⟨⟨(R u7 Z339 7),Z5387,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 Z1640 95),Z7316,(R u95 Z1640 95),(R u95 Z1640 95)⟩,(R Z2771 u125 125),(R (R Z4751 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),Z5630,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1937,Z7826,Z1937,Z1937⟩,(R u57 Z3034 57),(R (R (R Z4870 u12 12) u76 76) u114 114)⟩,⟨⟨Z1000,(R Z5855 u114 114),Z1000,Z1000⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3613,Z5022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5281,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6912,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u121 Z2544 121),(R (R Z3989 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z5406 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u106 Z1743 106),Z7541,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z2857,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5738 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z4889 u12 12) u76 76) u114 114)⟩,⟨⟨Z1072,Z6727,Z1072,Z1072⟩,Z2224,Z3722,Z5075⟩⟩,⟨⟨⟨Z247,Z5304,Z247,Z247⟩,⟨(R u95 Z1385 95),(R Z7014 u52 52),(R u95 Z1385 95),(R u95 Z1385 95)⟩,(R Z2638 u52 52),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z493,(R Z5475 u114 114),Z493,Z493⟩,⟨(R u36 Z1823 36),Z7623,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u118 Z2920 118),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z892,Z5799,Z892,Z892⟩,Z2030,Z3385,Z4924⟩,⟨⟨(R u118 Z1118 118),Z6774,(R u118 Z1118 118),(R u118 Z1118 118)⟩,(R u106 Z2271 106),Z3782,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5205,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z6834,Z1197,Z1197⟩,(R u63 Z2413 63),Z3854⟩,⟨⟨(R u71 Z322 71),Z5364,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1518 62),Z7265,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2715 u100 100) u114 114),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R Z677 u46 46),Z5603,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1909,Z7799,Z1909,Z1909⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z964,Z5830,Z964,Z964⟩,(R u121 (R u106 Z2117 106) 121),Z3545,Z4964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5243,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1231,(R Z6872 u52 52),Z1231,Z1231⟩,Z2485,Z3880⟩,⟨⟨(R u7 Z344 7),Z5392,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1689 65),(R Z7390 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u118 Z2812 118) 126),(R (R Z4757 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5638 u114 114),Z758,Z758⟩,⟨Z1951,Z7831,Z1951,Z1951⟩,(R u121 Z3058 121),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨Z1012,Z5864,Z1012,Z1012⟩,Z2189,Z3649,(R Z5043 u114 114)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5288,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z1291 28),Z6951,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u121 Z2551 121),(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z5413,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1791,Z7553,Z1791,Z1791⟩,(R Z2876 u127 127),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨(R u65 Z847 65),Z5747,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1997 7),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨Z1079,Z6752,Z1079,Z1079⟩,Z2237,Z3737,Z5091⟩⟩,⟨⟨⟨Z288,Z5314,Z288,Z288⟩,⟨(R u28 Z1398 28),Z7027,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2647,Z4240⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5479,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u36 Z1831 36),(R Z7628 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2936 57),(R (R Z4800 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5805 u114 114),Z904,Z904⟩,(R u36 Z2047 36),Z3427,(R Z4931 u114 114)⟩,⟨⟨(R u7 Z1132 7),Z6798,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3789,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5213,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1209,Z6857,Z1209,Z1209⟩,Z2432,Z3861⟩,⟨⟨(R u71 Z329 71),Z5368,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z7274,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,Z2719,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z683,Z5618,Z683,Z683⟩,⟨Z1920,Z7808,Z1920,Z1920⟩,(R u57 Z3020 57),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z969,(R Z5839 u114 114),Z969,Z969⟩,(R u121 Z2125 121),Z3566,Z4984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5260,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z6877,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2501 u110 110) u128 128),Z3884⟩,⟨⟨(R u71 Z364 71),(R Z5397 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1698 65),Z7480,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨Z799,Z5644,Z799,Z799⟩,⟨(R u118 Z1960 118),(R Z7844 u52 52),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3071,(R (R Z4879 u12 12) u76 76)⟩,⟨⟨(R Z1020 u92 92),Z6661,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2204,Z3663,Z5058⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5293,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1322,Z6966,Z1322,Z1322⟩,(R Z2585 u54 54),(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),Z5435,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1808,(R Z7559 u52 52),Z1808,Z1808⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5790 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2013 71),Z3331,(R (R Z4899 u12 12) u76 76)⟩,⟨⟨Z1088,Z6758,Z1088,Z1088⟩,Z2241,Z3759,Z5100⟩⟩,⟨⟨⟨Z294,Z5320,Z294,Z294⟩,⟨(R u28 Z1405 28),(R Z7032 u52 52),(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2659,Z4350⟩,⟨⟨Z599,Z5486,Z599,Z599⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z7665 u52 52),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,(R u57 Z2945 57),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R Z914 u114 114),Z5811,(R Z914 u114 114),(R Z914 u114 114)⟩,Z2070,Z3455,Z4935⟩,⟨⟨(R u7 Z1148 7),Z6810,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2319 u46 46) u61 61),Z3806,(R Z5179 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22268 ok22268)
