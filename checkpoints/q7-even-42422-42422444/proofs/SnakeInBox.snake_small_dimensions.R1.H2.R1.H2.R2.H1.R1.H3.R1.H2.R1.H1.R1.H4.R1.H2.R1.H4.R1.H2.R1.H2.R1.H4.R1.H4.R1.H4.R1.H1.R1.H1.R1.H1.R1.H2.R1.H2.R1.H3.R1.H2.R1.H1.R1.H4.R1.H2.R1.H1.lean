import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s34599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618266676) (lf 1071971067906162768) (lf 57349)) (node (lf 88859811120685952352403462) (lf 9150620983040286703660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 1117015860944126048) (lf 128106595147973) (lf 128106595147973)) (node (lf 3014736) (lf 891813890416492552) (lf 3014736) (lf 3014736))) (node (node (lf 900803498022609030) (lf 1008916277022687304) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452267) (lf 837769592289312822) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1130488178931875862) (lf 7449862223) (lf 7449862223)) (node (lf 210014640521278) (lf 7010438369321756573716) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013723795) (lf 774702705905336344) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629418) (lf 918836584605384762) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332425) (lf 1130512369530224682) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522861) (lf 792724804888477732) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 8412724187497681911832) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 9150539933640156676168) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1130517869235929162) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457387) (lf 15570763952) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335431) (lf 7113965579) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 1116994970222805044) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 1044949471886704648) (lf 2056419) (lf 2056419))) (node (node (lf 13758505101) (lf 1117004867103031372) (lf 13758505101) (lf 13758505101)) (node (lf 12550856883) (lf 900819987072614454) (lf 12550856883) (lf 12550856883)) (node (lf 6510223433) (lf 1130494776270176282) (lf 6510223433) (lf 6510223433)) (node (lf 3178761) (lf 101165002588180) (lf 3178761) (lf 3178761))) (node (node (lf 954846693886673028) (lf 7527091320773662916632) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548461) (lf 8412724206189379584058) (lf 1548461) (lf 1548461)) (node (lf 6107586635) (lf 138002266718282) (lf 6107586635) (lf 6107586635)) (node (lf 3350935) (lf 101166076330020) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 819749696221659180) (lf 14966841503) (lf 14966841503)) (node (lf 97926681079912863791333380) (lf 8265096220299510841420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288199) (lf 5460866824533992112136) (lf 135805324288199) (lf 135805324288199)) (node (lf 3449251) (lf 122057602613336) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 864793387331960843) (lf 4630618117) (lf 4630618117)) (node (lf 164929764360204) (lf 109958276907060) (lf 164929764360204) (lf 164929764360204)) (node (lf 5436448843) (lf 1130488178260787212) (lf 5436448843) (lf 5436448843)) (node (lf 16712130791) (lf 7674512144379207122956) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 9329000538) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 954863183674900534) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 138000521789476) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 1071938082557329428) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346057) (lf 7379562404179991855128) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 8412634137495366893632) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321375) (lf 134704134553680) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 855785095410728998) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 864785693569187884) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1035940071595622476) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355080093924) (lf 828744803935240200) (lf 136355080093924) (lf 136355080093924)) (node (lf 819738704125280280) (lf 114361558040656) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 319495) (lf 1116994971498381370) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 126450683035700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1103472078591655956) (lf 130305886822541) (lf 130305886822541)) (node (lf 1121531563521933496) (lf 855780695619387404) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1187977) (lf 126450951569419) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 7379562422871689527354) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 117112149942421) (lf 134702523793446) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227943) (lf 127555698081814) (lf 3227943) (lf 3227943))) (node (node (lf 10404368998033136959498) (lf 8265060162915189489688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744825) (lf 8486529200181396406336) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789603) (lf 1130512371275055172) (lf 15369789603) (lf 15369789603)) (node (lf 3211615) (lf 101166882308138) (lf 3211615) (lf 3211615))) (node (node (lf 29140078338083) (lf 8412670155297269645356) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503777987) (lf 1117009263874359380) (lf 15503777987) (lf 15503777987)) (node (lf 909419) (lf 7674593206973476683784) (lf 909419) (lf 909419)) (node (lf 837764092583575563) (lf 909834882774548548) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 548871) (lf 105562444922932) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 954863182198259764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147913) (lf 1130480481410842632) (lf 128106595147913) (lf 128106595147913)) (node (lf 811059) (lf 7231979435594699227144) (lf 811059) (lf 811059))) (node (node (lf 352267) (lf 109960223342664) (lf 352267) (lf 352267)) (node (lf 106114751783085) (lf 837769593363054646) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040730831) (lf 134701986791446) (lf 16040730831) (lf 16040730831)) (node (lf 17248821441) (lf 792723704303091732) (lf 17248821441) (lf 17248821441))) (node (node (lf 7748434236364146507923) (lf 864774695634239512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276699) (lf 918836585679126586) (lf 105015911276699) (lf 105015911276699)) (node (lf 48933972287513) (lf 1130525563669954602) (lf 48933972287513) (lf 48933972287513)) (node (lf 3473717) (lf 7453250307880231714852) (lf 3473717) (lf 3473717))) (node (node (lf 4228112407) (lf 1116976278525526040) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 109958277054536) (lf 13624729795) (lf 13624729795)) (node (lf 9003056068993060733092) (lf 1130534361910591562) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3441009) (lf 891820490170613828) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1597579) (lf 837769595309211702) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 105559156588596) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291179273090748661770) (lf 1130514566271811592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859763) (lf 1071984263790706696) (lf 1859763) (lf 1859763))) (node (node (lf 13758734477) (lf 1008922874092453972) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 9150485880549023481910) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 138001058578458) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 10256632912558071889926) (lf 8412535036313332006936) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362592311) (lf 9150620990736868098106) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287405265141786) (lf 16845766744) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3473729) (lf 936838888352776228) (lf 3473729) (lf 3473729))) (node (node (lf 12953313433) (lf 9150404810258172526636) (lf 12953313433) (lf 12953313433)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 6272559592575707807752) (lf 127008828350631) (lf 127008828350631)) (node (lf 3219847) (lf 104465953390654) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 954865381221548043) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 1008918473160097844) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 1130496974353940492) (lf 5436448781) (lf 5436448781)) (node (lf 16577781943) (lf 8781316788803793485836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 1026943869403299936) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 1035927976699183158) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586579) (lf 1103489671851704356) (lf 6107586579) (lf 6107586579)) (node (lf 3277077) (lf 792724803948953622) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462613) (lf 8412580072309605793816) (lf 101715094462613) (lf 101715094462613)) (node (lf 864796144299262110) (lf 8265096213702441074752) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 16443572408) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 936849888703545382) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 900814489514475564) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 1026937269984641108) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136355080077512) (lf 7674521149379438624776) (lf 136355080077512) (lf 136355080077512)) (node (lf 954846692946640920) (lf 127558248497246) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1368199) (lf 105562445135936) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 1035951066443415604) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 134701986775060) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 882806691430170636) (lf 2056429) (lf 2056429))) (node (node (lf 1712273) (lf 136348502524010) (lf 1712273) (lf 1712273)) (node (lf 136902151184567) (lf 8412580091001303466042) (lf 136902151184567) (lf 136902151184567)) (node (lf 134154714382484) (lf 1130512369261789222) (lf 134154714382484) (lf 134154714382484)) (node (lf 3424553) (lf 1071939182068957206) (lf 3424553) (lf 3424553))) (node (node (lf 12550627475) (lf 9150503878454858579992) (lf 12550627475) (lf 12550627475)) (node (lf 106115557171377) (lf 9150620994035402981440) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 1130525565414785092) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 96768432472106) (lf 3375461) (lf 3375461))) (node (node (lf 6778429477) (lf 1008900880974168108) (lf 6778429477) (lf 6778429477)) (node (lf 44535120453701) (lf 1117015860944044122) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960551) (lf 765686709349597192) (lf 7449960551) (lf 7449960551)) (node (lf 918828887084204043) (lf 1071964470836396100) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060433972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 100062672109620) (lf 2617548809) (lf 2617548809)) (node (lf 128107132035209) (lf 1103472077786349576) (lf 128107132035209) (lf 128107132035209)) (node (lf 2056437) (lf 7674728314962298044424) (lf 2056437) (lf 2056437))) (node (node (lf 1400971) (lf 112159246467148) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 7822284278442500816950) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966972615) (lf 1130512368188047382) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 7674593213570546450452) (lf 3252619) (lf 3252619))) (node (node (lf 10182981044251920580612) (lf 83568923934744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 8486457139288823463994) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66526963769369) (lf 16845832368) (lf 66526963769369) (lf 66526963769369)) (node (lf 3424567) (lf 882802294994272292) (lf 3424567) (lf 3424567))) (node (node (lf 1302679) (lf 900814488306352172) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 1008916274808094792) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 134705745363024) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 108863463030854) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 954863185889493046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 105560230330420) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 113263389532354) (lf 137997836812296) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 1117009263874179083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387137825643986964) (lf 8412634131997808754742) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085556881) (lf 1130514567479771162) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260685) (lf 1044943975133790228) (lf 3260685) (lf 3260685))) (node (node (lf 10268893331) (lf 7527109335172172431384) (lf 10268893331) (lf 10268893331)) (node (lf 4228341791) (lf 900825484630753344) (lf 4228341791) (lf 4228341791)) (node (lf 794709) (lf 134706147754094) (lf 794709) (lf 794709)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205))) (node (node (lf 1843353) (lf 8412553061706957799468) (lf 1843353) (lf 1843353)) (node (lf 125907840344261) (lf 112157300310092) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394278) (lf 7305577260705321746440) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408255) (lf 127556503666756) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 102263910252602) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1117004865827602484) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 1130507969470382092) (lf 130306155323595) (lf 130306155323595)) (node (lf 25233924214) (lf 7010456379322219577356) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 123152416636939) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 8486511180285328752694) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 1103496268921569316) (lf 1728707) (lf 1728707)) (node (lf 3277079) (lf 765694405930991638) (lf 3277079) (lf 3277079))) (node (node (lf 10268876937) (lf 7822320290746845429784) (lf 10268876937) (lf 10268876937)) (node (lf 21475369022) (lf 9150539929242110165056) (lf 21475369022) (lf 21475369022)) (node (lf 17248821457) (lf 1130512370872401982) (lf 17248821457) (lf 17248821457)) (node (lf 3211601) (lf 1071957877524906022) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 9150485875051465343020) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 8412724220483030745172) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545428901930) (lf 792723703497785352) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 1026904287253135384) (lf 1044943977952362558) (lf 1026904287253135384) (lf 1026904287253135384)))) (node (node (node (lf 4899086345) (lf 105560230330379) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 125351439925300) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1130507970007253012) (lf 5436465223) (lf 5436465223)) (node (lf 2105533) (lf 7674737324360576057356) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 6862963498122637312024) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 7527172404258653405242) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966907031) (lf 1130525563401519142) (lf 14966907031) (lf 14966907031)) (node (lf 3195179) (lf 7453250302382673575962) (lf 3195179) (lf 3195179))) (node (node (lf 1548443) (lf 8486457120597125791768) (lf 1548443) (lf 1548443)) (node (lf 17248559289) (lf 8265060189303468556360) (lf 17248559289) (lf 17248559289)) (node (lf 1603336999258325028) (lf 1130517868967493702) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539301) (lf 127555698245674) (lf 3539301) (lf 3539301))) (node (node (lf 94569074278532) (lf 1116987273641672748) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 126450951569498) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040902830) (lf 891809492369981448) (lf 16040902830) (lf 16040902830)) (node (lf 1008900883859898412) (lf 1044949476047454278) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1335429) (lf 125353654517812) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 102260621656116) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 134701986676744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2056439) (lf 891787498916200456) (lf 2056439) (lf 2056439))) (node (node (lf 9887797105876965343236) (lf 1026932871938015243) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 864791191127326774) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 134705744887830) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 936845489449074708) (lf 3449251) (lf 3449251))) (node (node (lf 14295408787) (lf 83569997676568) (lf 14295408787) (lf 14295408787)) (node (lf 12685107373) (lf 1026922976333479994) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601361141784) (lf 138001864065092) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3440955) (lf 96768029818916) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 94565113954348) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 1035937872572366920) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 138004682096728) (lf 128108608643271) (lf 128108608643271)) (node (lf 3252619) (lf 111062486286410) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 1035927979182309430) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 109957203165236) (lf 24741897609229) (lf 24741897609229)) (node (lf 112163810721930) (lf 1130534357481406472) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147447) (lf 7010429357724455305228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 126452897726554) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 954863182601158710) (lf 34638307680295) (lf 34638307680295)) (node (lf 941365585509941392) (lf 138004279803930) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 1044949472692011028) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 8412553050711841521688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691405487) (lf 900825485704495168) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338139) (lf 134703329247300) (lf 6510338139) (lf 6510338139)) (node (lf 3211591) (lf 96768164036646) (lf 3211591) (lf 3211591))) (node (node (lf 15101075609) (lf 7822284272944942678060) (lf 15101075609) (lf 15101075609)) (node (lf 125907571875973) (lf 1008918473831350348) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608659657) (lf 1044916486537379848) (lf 128108608659657) (lf 128108608659657)) (node (lf 774702707851493400) (lf 1071965575314260038) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 13221798021) (lf 1035930175722176523) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 116555346772020) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1130525561656688652) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956185273) (lf 8781343810401557757964) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 1026920777712959542) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973385237) (lf 1130534359360454692) (lf 5973385237) (lf 5973385237)) (node (lf 3244315) (lf 127555161210902) (lf 3244315) (lf 3244315))) (node (node (lf 828746454143238280) (lf 900803495471939608) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115691421873) (lf 105560230543424) (lf 106115691421873) (lf 106115691421873)) (node (lf 7181475939) (lf 1130525565012131902) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 891803991590617126) (lf 3539285) (lf 3539285))) (node (node (lf 15235113123) (lf 918828889097732140) (lf 15235113123) (lf 15235113123)) (node (lf 13490512067) (lf 8486529211176512684116) (lf 13490512067) (lf 13490512067)) (node (lf 15906480301) (lf 792724803009429512) (lf 15906480301) (lf 15906480301)) (node (lf 1116976279532273688) (lf 7674737355146901635140) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 684626317392527492) (lf 918844284475113544) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243183) (lf 136347495776308) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 1130525562193559572) (lf 6375989323) (lf 6375989323)) (node (lf 1153058959936815292) (lf 6124994653782087483412) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10403094675) (lf 774702704831594520) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261784) (lf 8412616119798322495546) (lf 136352328261784) (lf 136352328261784)) (node (lf 135254830104726) (lf 134701986955306) (lf 135254830104726) (lf 135254830104726)) (node (lf 3375405) (lf 101165405241370) (lf 3375405) (lf 3375405))) (node (node (lf 1548437) (lf 1026904284635807768) (lf 1548437) (lf 1548437)) (node (lf 4765294659) (lf 954873078205808712) (lf 4765294659) (lf 4765294659)) (node (lf 130307497681093) (lf 1130525565549002822) (lf 130307497681093) (lf 130307497681093)) (node (lf 3457383) (lf 936842186887659562) (lf 3457383) (lf 3457383))) (node (node (lf 1026915284114751620) (lf 9150593961442522431532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1026943867457142880) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 999895883427069960) (lf 131407076245678) (lf 131407076245678)) (node (lf 94565113888779) (lf 936859779073704010) (lf 94565113888779) (lf 94565113888779)))))) (node (node (node (node (node (lf 155653) (lf 102258474123275) (lf 1071984268622544976) (lf 155653)) (node (lf 100617059360931) (lf 1116987273641803820) (lf 100617059360931) (lf 100617059360931)) (node (lf 110514274869385) (lf 1035953265735155812) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 936849886690279432) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 1026930675263766600) (lf 1138699) (lf 1138699)) (node (lf 12819226791) (lf 8264979114614571089974) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1130493676490096662) (lf 14027448523) (lf 14027448523)) (node (lf 210014103650366) (lf 7453160227091591118868) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14161207443) (lf 9150359763266782461976) (lf 14161207443) (lf 14161207443)) (node (lf 1414164371814629402) (lf 8265060181606887161914) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375413) (lf 828753601907441700) (lf 3375413) (lf 3375413))) (node (node (lf 2080595991) (lf 1008889886529028120) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1008916274136957000) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 138002265997386) (lf 130307497435301) (lf 130307497435301)) (node (lf 3285391) (lf 130854233178222) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 9329000500) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 900825483422728244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 1130511267736879112) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 8781587002582412951560) (lf 2056403) (lf 2056403))) (node (node (lf 11610988677) (lf 116554273030155) (lf 11610988677) (lf 11610988677)) (node (lf 12282388643) (lf 8265042165009354391606) (lf 12282388643) (lf 12282388643)) (node (lf 5436416017) (lf 1130496975293464602) (lf 5436416017) (lf 5436416017)) (node (lf 3211529) (lf 127555698065428) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1008908578226700346) (lf 1564735) (lf 1564735)) (node (lf 6107521051) (lf 134704134488144) (lf 6107521051) (lf 6107521051)) (node (lf 3375425) (lf 127555698196516) (lf 3375425) (lf 3375425))) (node (node (lf 1302681) (lf 8264961094718503436332) (lf 1302681) (lf 1302681)) (node (lf 97926681115941660810297348) (lf 8412670172889455689804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805324288167) (lf 792710509358055432) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473785) (lf 15570698328) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 864793392365174842) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 1117002666804314164) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1103472078054785036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040055) (lf 666609716570521612) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 136348502523994) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 9150539923744552026166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107603027) (lf 134702523777060) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 6272631657866327261206) (lf 3178773) (lf 3178773))) (node (node (lf 48929945329673) (lf 7527136356769936703512) (lf 48929945329673) (lf 48929945329673)) (node (lf 7084410014100092207262) (lf 918839884214009920) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123160269275294) (lf 138002669437008) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457353) (lf 882806693175001126) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 9150449846254446313516) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167502018) (lf 9150621000632472748108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108541542600) (lf 7010438362724686807048) (lf 128108541542600) (lf 128108541542600)) (node (lf 837753097467133963) (lf 127557308973136) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 581639) (lf 900825487650652224) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 7114276916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 1130493676355878932) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1153058410180968632) (lf 909823891147931660) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 11879456905) (lf 126453166194790) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 7822284280641524072506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154714497220) (lf 138001058676774) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260711) (lf 855766398478565398) (lf 3260711) (lf 3260711))) (node (node (lf 10404369013426501148682) (lf 8412634115505134338072) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953575601) (lf 1026926275271098432) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 1130514570298343492) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 855780697632653354) (lf 3277151) (lf 3277151))) (node (node (lf 55528894275619) (lf 8486457131592242069548) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503843527) (lf 1026943867054456922) (lf 15503843527) (lf 15503843527)) (node (lf 7449960527) (lf 747672310840082440) (lf 7449960527) (lf 7449960527)) (node (lf 864785690750451723) (lf 936856480538820676) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 286739) (lf 109960223064116) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 100061598367796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 1130484879457419272) (lf 128107132035269) (lf 128107132035269)) (node (lf 679987) (lf 855758701897170952) (lf 679987) (lf 679987))) (node (node (lf 614411) (lf 1117002667811340360) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 9150422830154240180278) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 138000521674774) (lf 13893198023) (lf 13893198023)) (node (lf 141303889002688) (lf 7674584206371291693076) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1220629) (lf 900803493190074392) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 9150503897146556252218) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 138004279935018) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522869) (lf 7674611236765148987428) (lf 3522869) (lf 3522869))) (node (node (lf 6375596055) (lf 819749693805723692) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 1117002666804461640) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 134704133767248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457393) (lf 936856486444400708) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 837769595577647158) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 1008911876090232884) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385855918090) (lf 1103496267042521096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 1026937269984591883) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 837769598262853778) (lf 7822338321638029361206) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 1130507970409906202) (lf 123709085573321) (lf 123709085573321)) (node (lf 3178765) (lf 7674737328758622568468) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856673923078) (lf 819738702179123224) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4362592287) (lf 1116994970223198266) (lf 4362592287) (lf 4362592287)) (node (lf 794715) (lf 138003608895582) (lf 794715) (lf 794715)) (node (lf 3522881) (lf 1044949473765752868) (lf 3522881) (lf 3522881))) (node (node (lf 15101075615) (lf 7379535393577343860780) (lf 15101075615) (lf 15101075615)) (node (lf 125907840311491) (lf 1008918473160212556) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 792714907404632072) (lf 131407143297191) (lf 131407143297191)) (node (lf 3416479) (lf 127556101013566) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000343173) (lf 954865384912748602) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 1026932871938015284) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167947789) (lf 134701986709516) (lf 5167947789) (lf 5167947789)) (node (lf 2023607) (lf 792716007184711692) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 1026943869671735392) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 100062672404534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 1103490771363348516) (lf 1745107) (lf 1745107)) (node (lf 3162391) (lf 828753600967917590) (lf 3162391) (lf 3162391))) (node (node (lf 10268893321) (lf 8486367048604578218008) (lf 10268893321) (lf 10268893321)) (node (lf 864796144030826654) (lf 8412670166292385923136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 134706147819630) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293515) (lf 101166210547750) (lf 3293515) (lf 3293515))) (node (node (lf 11476967587) (lf 8265042159511796252716) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1035944469373599828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 792718205939564552) (lf 61030076604459) (lf 61030076604459)) (node (lf 83572212580376) (lf 130857454469230) (lf 83572212580376) (lf 83572212580376)))) (node (node (node (lf 1630343) (lf 1008911878976176192) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 123152416636980) (lf 4228243499) (lf 4228243499)) (node (lf 1062963875027648652) (lf 138000521658388) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056381) (lf 909828289194442764) (lf 2056381) (lf 2056381))) (node (node (lf 14027202705) (lf 136347495776267) (lf 14027202705) (lf 14027202705)) (node (lf 136901614297241) (lf 8486367067296275890234) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967005383) (lf 1130514568285077542) (lf 14967005383) (lf 14967005383)) (node (lf 3457321) (lf 1044957169407737878) (lf 3457321) (lf 3457321))) (node (node (lf 837756402512576650) (lf 954846689926742040) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559217) (lf 1116998268758081600) (lf 12953559217) (lf 12953559217)) (node (lf 195719848542276) (lf 134705745264708) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391845) (lf 127555161374762) (lf 3391845) (lf 3391845))) (node (node (lf 55528894341157) (lf 1026915279752085548) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1035953265466703962) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960527) (lf 101166882029576) (lf 7449960527) (lf 7449960527)) (node (lf 954857684640038923) (lf 1044946177512521798) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1106053) (lf 9328869428) (lf 1106053) (lf 1106053)) (node (lf 19864535076) (lf 1116992771199516724) (lf 19864535076) (lf 19864535076)) (node (lf 1044949476249747652) (lf 1130493675550572552) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2007267) (lf 882780299661443080) (lf 2007267) (lf 2007267))) (node (node (lf 1663115) (lf 112159514902604) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 864791190053584950) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 1130514567211335702) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 7674611227969055965204) (lf 3260675) (lf 3260675))) (node (node (lf 10182981059645284720644) (lf 1008889885857579032) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9224218816401005428890) (lf 954865382698156090) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526426767385) (lf 134702926528574) (lf 66526426767385) (lf 66526426767385)) (node (lf 3522871) (lf 891809494249029668) (lf 3522871) (lf 3522871))) (node (node (lf 1564831) (lf 954857684640104492) (lf 1564831) (lf 1564831)) (node (lf 8338874188302428700867) (lf 9150593976835685220424) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 1130534362313244752) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 999907980739330118) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 100064886997046) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 1116998268757737524) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 1130525561388253192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 6272559594774731063308) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 123154362794074) (lf 1187979) (lf 1187979)) (node (lf 1387137825643986964) (lf 8486421108292781178934) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085524113) (lf 1130517866014703642) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293453) (lf 7674755343157132083220) (lf 3293453) (lf 3293453))) (node (node (lf 12282175639) (lf 7822257240352062128152) (lf 12282175639) (lf 12282175639)) (node (lf 4228309023) (lf 8265042170506912530496) (lf 4228309023) (lf 4228309023)) (node (lf 794701) (lf 138004682637422) (lf 794701) (lf 794701)) (node (lf 3227973) (lf 101166882275366) (lf 3227973) (lf 3227973))) (node (node (lf 1581201) (lf 837764095804915756) (lf 1581201) (lf 1581201)) (node (lf 112713432342661) (lf 1117004865827717196) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076843046387410583718) (lf 7674512142180183867400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441023) (lf 936857586492899398) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 1008908580441292858) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 116554273030196) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1130512367516958732) (lf 114912724082829) (lf 114912724082829)) (node (lf 206716307161176) (lf 7305604284502109274124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 1008906379203444790) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 134701180977188) (lf 1728659) (lf 1728659)) (node (lf 3293463) (lf 101166882144278) (lf 3293463) (lf 3293463))) (node (node (lf 12416393365) (lf 8265042148516679974936) (lf 12416393365) (lf 12416393365)) (node (lf 21475369022) (lf 1008911876090445888) (lf 21475369022) (lf 21475369022)) (node (lf 140752589668560) (lf 1130514569895690302) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244369) (lf 7674728331454972461094) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8486511196778003169364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630361895557480490) (lf 7305649318299359805448) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1035911486239457304) (lf 936853182003937342) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 4899151881) (lf 1116998269764829248) (lf 4899151881) (lf 4899151881)) (node (lf 7449600047) (lf 1117018059967332404) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1130512368053829652) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 1044943974596919308) (lf 2007277) (lf 2007277))) (node (node (lf 5570207763) (lf 7379472332187444281368) (lf 5570207763) (lf 5570207763)) (node (lf 1116998273120780440) (lf 7822320309438543102010) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577716375) (lf 134705745018918) (lf 16577716375) (lf 16577716375)) (node (lf 3244331) (lf 891809493577941018) (lf 3244331) (lf 3244331))) (node (node (lf 10403094669) (lf 954846691000483864) (lf 10403094669) (lf 10403094669)) (node (lf 17248559281) (lf 8486421118188385828936) (lf 17248559281) (lf 17248559281)) (node (lf 195719848296484) (lf 134703462678598) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359079) (lf 7674728333653995716650) (lf 3359079) (lf 3359079))) (node (node (lf 125355869642914) (lf 8412724198492798189612) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 1117019159478976602) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407076245678) (lf 909823890879496200) (lf 131407076245678) (lf 131407076245678)) (node (lf 1026915279751708683) (lf 999907975236354118) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1597573) (lf 126450682724363) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1008908577555300404) (lf 58827831877675) (lf 58827831877675)) (node (lf 1044949476249747592) (lf 138000521560072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023651) (lf 1044943974328483848) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1035940071326973963) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 5436465225) (lf 138004279771158) (lf 5436465225) (lf 5436465225)) (node (lf 3482023) (lf 96766956077076) (lf 3482023) (lf 3482023))) (node (node (lf 14295441557) (lf 1116976278525083672) (lf 14295441557) (lf 14295441557)) (node (lf 1548475) (lf 1035930175722438714) (lf 1548475) (lf 1548475)) (node (lf 6376087635) (lf 134703463399494) (lf 6376087635) (lf 6376087635)) (node (lf 3473723) (lf 999895885306118180) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 1130534363252768862) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375481) (lf 127556906254410) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 100064618692662) (lf 4630585349) (lf 4630585349)) (node (lf 164929764409380) (lf 1008916274136809524) (lf 164929764409380) (lf 164929764409380)) (node (lf 113263322349706) (lf 1103463281961631756) (lf 113263322349706) (lf 113263322349706)) (node (lf 974951) (lf 7231790286609372577804) (lf 974951) (lf 974951))) (node (node (lf 1695889) (lf 126450683035659) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 8265096208204882935862) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 1130534358689366042) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 8781587009179482718228) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 8486340027006813945880) (lf 1253401) (lf 1253401)) (node (lf 106115691405471) (lf 7822338327135587500096) (lf 106115691405471) (lf 106115691405471)) (node (lf 6376087631) (lf 134703463465030) (lf 6376087631) (lf 6376087631)) (node (lf 3227975) (lf 999895885440335910) (lf 3227975) (lf 3227975))) (node (node (lf 15101075601) (lf 864785692495446060) (lf 15101075601) (lf 15101075601)) (node (lf 125908377247941) (lf 9150593979034708475980) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 6124994647185017716744) (lf 136904835915977) (lf 136904835915977)) (node (lf 774702701744422923) (lf 936859785516154954) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 7231862348606289805445) (lf 102263641948218) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 1117009263874179124) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1130534357749841932) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410315284712) (lf 828753600296828940) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1187981) (lf 1035953265466703883) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 1035927976967716918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1130496976098770982) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 855785094336987158) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 9150485864056349065240) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 1116998268757950528) (lf 12953575613) (lf 12953575613)) (node (lf 7181492323) (lf 134705745215550) (lf 7181492323) (lf 7181492323)) (node (lf 3178841) (lf 936839987864404006) (lf 3178841) (lf 3178841))) (node (node (lf 8338730055520019054755) (lf 9150503889449974857772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893181639) (lf 9150611997831264501844) (lf 13893181639) (lf 13893181639)) (node (lf 130307430383788) (lf 828753600028393480) (lf 130307430383788) (lf 130307430383788)) (node (lf 94561490010123) (lf 891820484265033796) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 7379382255801213173892) (lf 954873081225707592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040468655) (lf 7379535399074901999670) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 134705744871444) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 6272568606372032331796) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013707411) (lf 8264916047727113371672) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115755) (lf 8486403096093294919738) (lf 34638576115755) (lf 34638576115755)) (node (lf 135254024700054) (lf 138000521838634) (lf 135254024700054) (lf 135254024700054)) (node (lf 3391789) (lf 127555698114586) (lf 3391789) (lf 3391789))) (node (node (lf 1548429) (lf 1035911484024766488) (lf 1548429) (lf 1548429)) (node (lf 5033730115) (lf 8265096218100487585864) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 134705745281094) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 104465954111550) (lf 3359083) (lf 3359083))) (node (node (lf 125355869642884) (lf 8486529189186280128556) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 9150612004428334268512) (lf 48933703852041) (lf 48933703852041)) (node (lf 24696963152) (lf 127555161096200) (lf 24696963152) (lf 24696963152)) (node (lf 94567328989228) (lf 1044949476315889738) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 548869) (lf 102263909990452) (lf 130857453863000) (lf 548869)) (node (lf 127005875298467) (lf 864791188308672564) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107132035271) (lf 9150621013826612281444) (lf 128107132035271) (lf 128107132035271)) (node (lf 974899) (lf 101164197281800) (lf 974899) (lf 974899))) (node (node (lf 106507) (lf 1026930675532202056) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 8412553067204515938358) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 1130494776001740822) (lf 14027448519) (lf 14027448519)) (node (lf 17249018081) (lf 8781325800401094754324) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013756563) (lf 819738698689445912) (lf 12013756563) (lf 12013756563)) (node (lf 1414164371814563866) (lf 8412634134196832010298) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287332377) (lf 1130517867088445482) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391797) (lf 7674593222366639472676) (lf 3391797) (lf 3391797))) (node (node (lf 4228112411) (lf 9150593950447406153752) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1026930672914874440) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229124) (lf 1130525565817438282) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375473) (lf 936853187909517374) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1204363) (lf 136348770959412) (lf 1204363) (lf 1204363)) (node (lf 96218878664867) (lf 918839882200645684) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829979607107) (lf 1103490769484300296) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056371) (lf 127552476348424) (lf 2056371) (lf 2056371))) (node (node (lf 13758472325) (lf 116557561413716) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 138000521707546) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227913) (lf 7674701299961603538964) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 819738701105381400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 1026922976736215098) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909905995) (lf 138002669371472) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408193) (lf 7674728330355460833316) (lf 3408193) (lf 3408193))) (node (node (lf 1581215) (lf 8412535047308448284716) (lf 1581215) (lf 1581215)) (node (lf 117111478853827) (lf 8486457149184428113996) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 7305541231908302716936) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539321) (lf 130853695766616) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630683653) (lf 918836583665713163) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 954875276826345524) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1130493675819008012) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 136347495645195) (lf 1433735) (lf 1433735)) (node (lf 105015777091763) (lf 1008906378532306998) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704933395) (lf 138001058660388) (lf 5704933395) (lf 5704933395)) (node (lf 3195157) (lf 792723704437309462) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 7822284261949826400280) (lf 10268893333) (lf 10268893333)) (node (lf 864796144299327662) (lf 9150503900445091135552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1843297) (lf 16443179096) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 891813892429758502) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 7527172396562072010796) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 1117004865827848268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117020816129425608) (lf 7231799291609604079624) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 900803497418096664) (lf 15570763864) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1122439) (lf 918839882200645643) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488437388) (lf 136347495645236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 1130494775867523092) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056379) (lf 96766419206156) (lf 2056379) (lf 2056379))) (node (node (lf 14026940553) (lf 1117019159478976523) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 864793389076840506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134154714497172) (lf 1130507971215212582) (lf 134154714497172) (lf 134154714497172)) (node (lf 3309863) (lf 909809594007109654) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 8486421091800106762264) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744817) (lf 9150611986836148224064) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007331) (lf 134703328460868) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 882802295396925482) (lf 3318163) (lf 3318163))) (node (node (lf 3557138469) (lf 954857686116761644) (lf 3557138469) (lf 3557138469)) (node (lf 8486430125394151096454) (lf 1035951066443415642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909415) (lf 792727002032717832) (lf 909415) (lf 909415)) (node (lf 900814492534374444) (lf 8781587035567761784900) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 548883) (lf 109960491499572) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 1008906378532012084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 1130485978969063432) (lf 114912455598217) (lf 114912455598217)) (node (lf 1666396739890462770) (lf 7305793433487435923464) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1155211) (lf 1117002668079775816) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 7379562420672666271798) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972619) (lf 138001058545686) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 738671708655091732) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 918817891967991832) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 954865381624414266) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526963769417) (lf 1130534359763107882) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359031) (lf 101166882258980) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 837764092583641132) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 8412724213885960978504) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041038983332) (lf 138002668650576) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 107763951403076) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 900819990092513334) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 1026926274868150324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385788735498) (lf 1130517864806744072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056518695862450) (lf 5682263784414951669772) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253969) (lf 1035944469373550603) (lf 253969) (lf 253969)) (node (lf 169328347856932) (lf 918834385582129206) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085556937) (lf 1130511268944838682) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 891794095985967124) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 9150404799263056248856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 7527172407557188288576) (lf 4228341815) (lf 4228341815)) (node (lf 745557) (lf 16443572400) (lf 745557) (lf 745557)) (node (lf 3547567) (lf 127554355396644) (lf 3547567) (lf 3547567))) (node (node (lf 1253521) (lf 7527109346167288709164) (lf 1253521) (lf 1253521)) (node (lf 125908377182403) (lf 1026932871938129996) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 828743704423596040) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359103) (lf 909834889216999492) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074084997) (lf 102263641817146) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 1035940071326974004) (lf 130303739125901) (lf 130303739125901)) (node (lf 12248998395249496195084) (lf 138000521592844) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 1035951066443415563) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 1116992771199811638) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916739) (lf 1130512369127571492) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 7674593214670058078230) (lf 3211543) (lf 3211543))) (node (node (lf 12416393367) (lf 864774698452910104) (lf 12416393367) (lf 12416393367)) (node (lf 860289795624386718) (lf 8486457142587358347328) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101321425) (lf 138004682702958) (lf 15101321425) (lf 15101321425)) (node (lf 3375437) (lf 999900283486847014) (lf 3375437) (lf 3375437))) (node (node (lf 12013838499) (lf 8486403088396713525292) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 116555346821204) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098570) (lf 7305604282303086018568) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 1008889888743620632) (lf 7674728344649111994430) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 1122313) (lf 1026926277485690944) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 1117015860944044084) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 134702523645972) (lf 1695823) (lf 1695823)) (node (lf 2105589) (lf 936849886958714892) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 136348770959466) (lf 1204243) (lf 1204243)) (node (lf 136902151184537) (lf 864793390150582330) (lf 136902151184537) (lf 136902151184537)) (node (lf 14161600663) (lf 1130517866820010022) (lf 14161600663) (lf 14161600663)) (node (lf 3522857) (lf 792723704705744922) (lf 3522857) (lf 3522857))) (node (node (lf 1269909) (lf 8265096191712208519192) (lf 1269909) (lf 1269909)) (node (lf 12953526449) (lf 7822338331533634011208) (lf 12953526449) (lf 12953526449)) (node (lf 195719848542244) (lf 1130534361507938372) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424613) (lf 855785095679164458) (lf 3424613) (lf 3424613))) (node (node (lf 125905692565667) (lf 1035922479141044268) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 125351439925338) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927759) (lf 855780695350951944) (lf 7449927759) (lf 7449927759)) (node (lf 94567328858156) (lf 936857580050448454) (lf 94567328858156) (lf 94567328858156))))) (node (node (node (node (lf 1138821) (lf 123154631229492) (lf 1138821) (lf 1138821)) (node (lf 19864535048) (lf 864793387331960884) (lf 19864535048) (lf 19864535048)) (node (lf 936859236700815496) (lf 1130494775062216712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2007251) (lf 8781532959386884407304) (lf 2007251) (lf 2007251))) (node (node (lf 1155085) (lf 1008918475777507404) (lf 1155085) (lf 1155085)) (node (lf 105564995960976) (lf 8412580088802280210486) (lf 105564995960976) (lf 105564995960976)) (node (lf 16040845519) (lf 1130517865746268182) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 765693306419363860) (lf 3318163) (lf 3318163))) (node (node (lf 10268876947) (lf 1026904284635496472) (lf 10268876947) (lf 10268876947)) (node (lf 9224227823600260169882) (lf 9150539925943575281722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900407449987481672) (lf 138001461411902) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3359035) (lf 909823892758544420) (lf 3359035) (lf 3359035))) (node (node (lf 1826975) (lf 94564040212524) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 1026930673317609544) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 138003608223832) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473779) (lf 127556637818950) (lf 3473779) (lf 3473779)))) (node (node (node (lf 872488965) (lf 1008906381418037302) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 918844280247222324) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 134705744773128) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991351) (lf 792714907673067532) (lf 991351) (lf 991351))) (node (node (lf 1187975) (lf 123154631229530) (lf 1187975) (lf 1187975)) (node (lf 169328347742228) (lf 918834386655871030) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322191048) (lf 137999044771866) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326221) (lf 909808494495481876) (lf 3326221) (lf 3326221))) (node (node (lf 12282159251) (lf 837753099614896152) (lf 12282159251) (lf 12282159251)) (node (lf 96111964126363120197550110) (lf 8412616123096857378880) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 696397) (lf 134702926594110) (lf 696397) (lf 696397)) (node (lf 3342661) (lf 891809494383247398) (lf 3342661) (lf 3342661))) (node (node (lf 1843345) (lf 9150422824656682041388) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 8412724216084984234060) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 666607517547266056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473791) (lf 108863999901766) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 1026922976333217803) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 1008922871206674484) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 1130514566540247052) (lf 130305886871749) (lf 130305886871749)) (node (lf 25233924184) (lf 7453178237092054122508) (lf 25233924184) (lf 25233924184))) (node (node (lf 5435957261) (lf 1117015861950873696) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 1130525563267301412) (lf 1744981) (lf 1744981)) (node (lf 3326231) (lf 936845489583292438) (lf 3326231) (lf 3326231))) (node (node (lf 101715094446217) (lf 8412616101106624823320) (lf 101715094446217) (lf 101715094446217)) (node (lf 21475369022) (lf 1026926274868363328) (lf 21475369022) (lf 21475369022)) (node (lf 1859683) (lf 1130517868430622782) (lf 1859683) (lf 1859683)) (node (lf 3342673) (lf 882796792335859750) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 918828888023990316) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106405347334) (lf 1008922871877861460) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906676941) (lf 7674584199774221926408) (lf 15906676941) (lf 15906676941)) (node (lf 83571944275992) (lf 1044949475510583358) (lf 83571944275992) (lf 83571944275992)))) (node (node (node (lf 79791760533807327459983364) (lf 1116998270033264704) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 126450951569460) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (node (lf 2007229) (lf 909804096448970764) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 7527046284777389129752) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475160) (lf 900822186095870010) (lf 136351858475160) (lf 136351858475160)) (node (lf 135254830104774) (lf 138004279902246) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260715) (lf 936845489851727898) (lf 3260715) (lf 3260715))) (node (node (lf 12684845205) (lf 9150539907251877609496) (lf 12684845205) (lf 12684845205)) (node (lf 9445602264933595545776) (lf 918844282260521032) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425541) (lf 138001997561926) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408231) (lf 882798991359115306) (lf 3408231) (lf 3408231))) (node (node (lf 1026915284114751620) (lf 8486511174787770613804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 136347495776346) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040706222) (lf 936845488643768328) (lf 16040706222) (lf 16040706222)) (node (lf 1026915282369413164) (lf 127556637098054) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1138823) (lf 7113965575) (lf 1138823) (lf 1138823)) (node (lf 90067113590792198824411146) (lf 1026922976333217844) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044949476249731208) (lf 134702523547656) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023635) (lf 909801897425715208) (lf 2023635) (lf 2023635))) (node (node (lf 9887797121270128132100) (lf 112157300195339) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959857203) (lf 7527172402059630149686) (lf 3959857203) (lf 3959857203)) (node (lf 5436448841) (lf 1130534358420930582) (lf 5436448841) (lf 5436448841)) (node (lf 3547567) (lf 127555161194516) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235077) (lf 6863008534118911098904) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953559213) (lf 102261695660090) (lf 12953559213) (lf 12953559213)) (node (lf 6376087627) (lf 138001998282822) (lf 6376087627) (lf 6376087627)) (node (lf 3522875) (lf 127555161325604) (lf 3522875) (lf 3522875))) (node (node (lf 12819095703) (lf 7379517379178834346028) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1117002666804592712) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 134706148212846) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408249) (lf 114361021169744) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 100064887128118) (lf 1409392645) (lf 1409392645)) (node (lf 164929764409356) (lf 1026930672914726964) (lf 164929764409356) (lf 164929764409356)) (node (lf 1679437) (lf 1130484879725854732) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 7305577262904345001996) (lf 974903) (lf 974903))) (node (node (lf 1302667) (lf 9060565082) (lf 1302667) (lf 1302667)) (node (lf 65425170161703) (lf 8412670160794827784246) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008921229322158224) (lf 1130496975964553252) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260687) (lf 999880487445659668) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 837753100688637976) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372719) (lf 918839883140268096) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 138001998348358) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260743) (lf 127555161341990) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880251703440) (lf 8265006130714777223212) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 117111747289221) (lf 1026932872340865100) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899593) (lf 6272568599774962565128) (lf 136904835899593) (lf 136904835899593)) (node (lf 774702708119928856) (lf 127556906319946) (lf 774702708119928856) (lf 774702708119928856)))) (node (node (node (lf 73735) (lf 102261695397899) (lf 73735) (lf 73735)) (node (lf 8707709976289488486564) (lf 123151745499188) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1130485979774369812) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445854497302812360888) (lf 7453250294686092181516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 11879456909) (lf 125351439925259) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 9150620988537844842550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704818709) (lf 134701986922534) (lf 5704818709) (lf 5704818709)) (node (lf 3162407) (lf 936849887629803542) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 7822338305145354944536) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 8412724209487914467392) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 138004280098878) (lf 15504023779) (lf 15504023779)) (node (lf 3277145) (lf 1044949473899970598) (lf 3277145) (lf 3277145))) (node (node (lf 1351717) (lf 954857685043019820) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1035944469642133588) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999)) (node (lf 94567328546860) (lf 8191246189211708604484) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 900799099506311300) (lf 954873077803057163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 7527109351664846848054) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 138004279754772) (lf 6375989319) (lf 6375989319)) (node (lf 210014640652382) (lf 792716007721582612) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161191059) (lf 8412490000317058220056) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 900822187169611834) (lf 34638576050203) (lf 34638576050203)) (node (lf 135254830006422) (lf 138001058709546) (lf 135254830006422) (lf 135254830006422)) (node (lf 3440941) (lf 1044943975536443418) (lf 3440941) (lf 3440941))) (node (node (lf 12684796045) (lf 83569997987864) (lf 12684796045) (lf 12684796045)) (node (lf 5570601027) (lf 8412670170690432434248) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132933) (lf 138004280164422) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391851) (lf 111063023878218) (lf 3391851) (lf 3391851))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 1035951066711900256) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 3014766) (lf 1071953477465128968) (lf 3014766) (lf 3014766)) (node (lf 1116987273641295883) (lf 999913472794493008) (lf 1116987273641295883) (lf 1116987273641295883)))))) (node (node (node (node (node (lf 155655) (lf 105557411659787) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 900819985864507444) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1117019159479009382) (lf 114912455614601) (lf 114912455614601)) (node (lf 811091) (lf 127555697967112) (lf 811091) (lf 811091))) (node (node (lf 221195) (lf 1035937872303685643) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 8486340043499488362550) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 1130496975025029142) (lf 14966989007) (lf 14966989007)) (node (lf 17249018049) (lf 1044919785877618708) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 837753097467363352) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 8486421110491804434490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865737) (lf 138000118513706) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424565) (lf 7010528450110397169700) (lf 3424565) (lf 3424565))) (node (node (lf 6375596059) (lf 9150611964845915668504) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1035937872303833160) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229092) (lf 138004280197194) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408241) (lf 127556100948030) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1335435) (lf 837769590141796359) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 954868679756480564) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 1130512367248523272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 1071931485487562760) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1008922873824018516) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 900819988146356278) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 134702523695130) (lf 114912858317001) (lf 114912858317001)) (node (lf 3260681) (lf 855765298966937620) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 8264961083723387158552) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362592315) (lf 1035930175990972474) (lf 4362592315) (lf 4362592315)) (node (lf 52232909840411) (lf 16443113560) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440961) (lf 7674737337554715590692) (lf 3440961) (lf 3440961))) (node (node (lf 1843359) (lf 8486322023603420708908) (lf 1843359) (lf 1843359)) (node (lf 125907571876035) (lf 954875278302806092) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 6124985639985762959368) (lf 131407143526567) (lf 131407143526567)) (node (lf 3187075) (lf 130857454403694) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 918836587893719098) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 112156226453556) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 1044916486805815308) (lf 2023655) (lf 2023655))) (node (node (lf 1695879) (lf 136348770959450) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 1026920777310224438) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586627) (lf 1130507971080994852) (lf 6107586627) (lf 6107586627)) (node (lf 3227925) (lf 7674584207470803320854) (lf 3227925) (lf 3227925))) (node (node (lf 84122774184073) (lf 864774697379168280) (lf 84122774184073) (lf 84122774184073)) (node (lf 864796144299327646) (lf 954868680159297600) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338129) (lf 138003608961118) (lf 6510338129) (lf 6510338129)) (node (lf 3195211) (lf 909828290939273254) (lf 3195211) (lf 3195211))) (node (node (lf 3422904355) (lf 7822320301741961707564) (lf 3422904355) (lf 3422904355)) (node (lf 8412634141899923931268) (lf 1008922871206723668) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136355080093896) (lf 7305586267904576503816) (lf 136355080093896) (lf 136355080093896)) (node (lf 900803497686532120) (lf 130854232637528) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 1237127) (lf 954868683447631936) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1026943867054456884) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 1130496974890811412) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2105595) (lf 127555161128972) (lf 2105595) (lf 2105595))) (node (node (lf 1450129) (lf 1117019160754192486) (lf 1450129) (lf 1450129)) (node (lf 106115288719513) (lf 8265006138411358617658) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098995421161226388) (lf 1130511269750145062) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3408169) (lf 936831191771381782) (lf 3408169) (lf 3408169))) (node (node (lf 12550660251) (lf 918817893981454360) (lf 12550660251) (lf 12550660251)) (node (lf 17248559295) (lf 1035933474525855808) (lf 17248559295) (lf 17248559295)) (node (lf 1035953273856082082) (lf 138001863344196) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342687) (lf 936845490925469738) (lf 3342687) (lf 3342687))) (node (node (lf 6778363941) (lf 9150539918246993887276) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 123152416637018) (lf 1646665) (lf 1646665)) (node (lf 909359) (lf 7231889363602151653384) (lf 909359) (lf 909359)) (node (lf 900814492802809900) (lf 999906875724726340) (lf 900814492802809900) (lf 900814492802809900))))) (node (node (node (node (lf 548899) (lf 112159514787892) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1026920777309929524) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 1130488177992351752) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023669) (lf 7453367386077380771848) (lf 2023669) (lf 2023669))) (node (node (lf 1269899) (lf 954875276826345483) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 7527136373262611120182) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714443) (lf 1130507970141470742) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907))) (node (node (lf 10182836929063844724740) (lf 954846689523826712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150620029082) (lf 8265096210403906191418) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287234073) (lf 16443179184) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408183) (lf 855780697230000164) (lf 3408183) (lf 3408183))) (node (node (lf 1302683) (lf 864785690750517292) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 8486511190180933402696) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 1130525566220091472) (lf 1892455) (lf 1892455)) (node (lf 3539313) (lf 936857585956028486) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1597603) (lf 918834388870463542) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 1035933474257109044) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113813212455107) (lf 134699301928968) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053))) (node (node (lf 647185) (lf 116555346771979) (lf 647185) (lf 647185)) (node (lf 169328347856916) (lf 8265060179407863906358) (lf 169328347856916) (lf 169328347856916)) (node (lf 114912724066449) (lf 1130512368456482842) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244301) (lf 8191246162823429537812) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 7379535382582227583000) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341807) (lf 7822320312737077985344) (lf 4228341807) (lf 4228341807)) (node (lf 745549) (lf 16846225584) (lf 745549) (lf 745549)) (node (lf 3178821) (lf 1071984265669754916) (lf 3178821) (lf 3178821))) (node (node (lf 1581209) (lf 837764094731173932) (lf 1581209) (lf 1581209)) (node (lf 117111747322053) (lf 1035940071327088716) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394310) (lf 7010429355525432049672) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 936856486981271620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 102260621656075) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 112157300195380) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 134702523580428) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 6272586616372495335436) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 123154362876000) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 8412724203990356328502) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1130514568150859812) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 792727002972241942) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462601) (lf 7527172385566955733016) (lf 101715094462601) (lf 101715094462601)) (node (lf 1581121) (lf 954868681233039424) (lf 1581121) (lf 1581121)) (node (lf 17248821471) (lf 1130511271360757822) (lf 17248821471) (lf 17248821471)) (node (lf 3178833) (lf 127555698212902) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 900814490588217388) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1117009263874228308) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 7674539163777948139528) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 1026904286984699928) (lf 882809986475393086) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 1677860873) (lf 1035933476472012864) (lf 1677860873) (lf 1677860873)) (node (lf 4228243495) (lf 1035953265466703924) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 138001058529300) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 127555697999884) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 774702702281457688) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897432) (lf 9150449853951027707962) (lf 105565532897432) (lf 105565532897432)) (node (lf 16577716423) (lf 137999850078246) (lf 16577716423) (lf 16577716423)) (node (lf 3162411) (lf 828753601236353050) (lf 3162411) (lf 3162411))) (node (node (lf 1269901) (lf 8412670144302153367576) (lf 1269901) (lf 1269901)) (node (lf 141300197695665) (lf 918844281186779208) (lf 141300197695665) (lf 141300197695665)) (node (lf 1603336999258325028) (lf 1130514570432561222) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 101166478983210) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565637) (lf 94565114265644) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852103) (lf 1117018059967332442) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040902862) (lf 882802293115224072) (lf 16040902862) (lf 16040902862)) (node (lf 1008900883591462956) (lf 8191291226307494019142) (lf 1008900883591462956) (lf 1008900883591462956))))) (node (node (node (node (lf 1204357) (lf 125351036878859) (lf 1204357) (lf 1204357)) (node (lf 19864518664) (lf 900822184887795764) (lf 19864518664) (lf 19864518664)) (node (lf 8560226109437932765320) (lf 1130496974085505032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 2007219) (lf 7674737322161552801800) (lf 2007219) (lf 2007219))) (node (node (lf 9887652990688889487364) (lf 1008918476045942860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105564995944592) (lf 8486367065097252634678) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297862) (lf 1130525562327777302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3350935) (lf 909823891684802580) (lf 3350935) (lf 3350935))) (node (node (lf 117108257235091) (lf 1035911484024455192) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559227) (lf 1008908577555562554) (lf 12953559227) (lf 12953559227)) (node (lf 12691792317210304249880) (lf 134703329181764) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3391803) (lf 936845490522816548) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 1008900880973856812) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 9150611991234194735176) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012120989734) (lf 16443572312) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539315) (lf 1071965574777389126) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409359877) (lf 1035927978913873974) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 954873077803057204) (lf 1417261) (lf 1417261)) (node (lf 113263389532298) (lf 138004279656456) (lf 113263389532298) (lf 113263389532298)) (node (lf 8121147495) (lf 828743704692031500) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302673) (lf 125353654517850) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 9150503894947532996662) (lf 1499191) (lf 1499191)) (node (lf 8265082710607389065360) (lf 1130525562596212762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162383) (lf 936830092259754004) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 8264979098121896673304) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 8486403099391829803072) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 138001461477438) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 936845490657034278) (lf 3162439) (lf 3162439))) (node (node (lf 1843393) (lf 7379562415175108132908) (lf 1843393) (lf 1843393)) (node (lf 117111478853765) (lf 8486511192379956658252) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835916005) (lf 8191020976244990836744) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539327) (lf 127556637884486) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221666949) (lf 1026922978950807610) (lf 13221666949) (lf 13221666949)) (node (lf 103915460010125) (lf 1026937269984591924) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1130517865075179532) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456441) (lf 8191048000041778364428) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5435957257) (lf 1117015860944044043) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385285) (lf 134705745002532) (lf 5973385285) (lf 5973385285)) (node (lf 3195163) (lf 96767090294806) (lf 3195163) (lf 3195163))) (node (node (lf 12416393353) (lf 8486403077401597247512) (lf 12416393353) (lf 12416393353)) (node (lf 2621505) (lf 1035933474257322048) (lf 2621505) (lf 2621505)) (node (lf 6913040483) (lf 138001460691006) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 7674737338654227218470) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 8265060173910305767468) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 9150593983432754987092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676909) (lf 1044925282630533128) (lf 15906676909) (lf 15906676909)) (node (lf 83572212711448) (lf 1071984267414585406) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 110511187370117) (lf 918844280247222283) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702695) (lf 1117019159478976564) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 1130517865612050452) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 6051207677487115059220) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780440) (lf 8265042167208377647162) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122059885166742) (lf 1130534359494672422) (lf 122059885166742) (lf 122059885166742)) (node (lf 3309867) (lf 96767358730266) (lf 3309867) (lf 3309867))) (node (node (lf 1220749) (lf 1008889885857890328) (lf 1220749) (lf 1220749)) (node (lf 1597507) (lf 9150503904843137646664) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 1103503967784779846) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424615) (lf 1044943976610185258) (lf 3424615) (lf 3424615))) (node (node (lf 125355399856260) (lf 1008900881645305900) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120437257) (lf 8486529217773582450784) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 96766150770696) (lf 131407076245678) (lf 131407076245678)) (node (lf 1035922479140667403) (lf 1044957172628963398) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 1204359) (lf 9060565044) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 102261695397940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 138001058430984) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 936823495189987336) (lf 2023603) (lf 2023603))) (node (node (lf 11611021453) (lf 112159515033676) (lf 11611021453) (lf 11611021453)) (node (lf 3959873587) (lf 7822320307239519846454) (lf 3959873587) (lf 3959873587)) (node (lf 6510223437) (lf 1130493676758532122) (lf 6510223437) (lf 6510223437)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))) (node (node (lf 14295408773) (lf 7379517368183718068248) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 1116994970223067194) (lf 1581245) (lf 1581245)) (node (lf 6376087579) (lf 134703731834954) (lf 6376087579) (lf 6376087579)) (node (lf 3277119) (lf 1071953479344177188) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 7822239236948668891180) (lf 14966579351) (lf 14966579351)) (node (lf 97926090784102505085681668) (lf 954875277229064268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777063) (lf 138004683096174) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424633) (lf 127557308907600) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 1035937872303685684) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921925) (lf 1130485979237498892) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 7453151215494289850380) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 7114276875) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 8486457137089800208438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 134701986906148) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293455) (lf 127553281654804) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 9150422813661565763608) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691372703) (lf 8265060184905422045248) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 138002266783818) (lf 15101321423) (lf 15101321423)) (node (lf 3293511) (lf 1071953479478394918) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 8412580083304722071596) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 9150611993433217990732) (lf 125907840311429) (lf 125907840311429)) (node (lf 1117020816129425608) (lf 792716006916276232) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 83572212269080) (lf 1071967774337515594) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 188423) (lf 102263910383674) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 125351037190196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1130488178797658132) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153058410315284664) (lf 101166882062348) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14026940557) (lf 1117018061242564708) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 1116992771199942710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544182333624451366932) (lf 138000521805862) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211559) (lf 101165136805910) (lf 3211559) (lf 3211559))) (node (node (lf 10404224882845061103626) (lf 918817892907712536) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575609) (lf 1008911876761583680) (lf 12953575609) (lf 12953575609)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 1071984265803972646) (lf 3391835) (lf 3391835))) (node (node (lf 3557072931) (lf 8265096202707324796972) (lf 3557072931) (lf 3557072931)) (node (lf 15503794375) (lf 9150621005030519259220) (lf 15503794375) (lf 15503794375)) (node (lf 7449960551) (lf 7305658325498614562824) (lf 7449960551) (lf 7449960551)) (node (lf 819749699509993516) (lf 7674755369545411149892) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 900803497552822404) (lf 1008916276754251848) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819226795) (lf 7822257256844736544822) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1130534358286712852) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652350) (lf 828744804740546580) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10403111059) (lf 8486276976612030644248) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 9150485882748046737466) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568218308758) (lf 1130507971483648042) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3457325) (lf 6272640672762163413028) (lf 3457325) (lf 3457325))) (node (node (lf 103364428988556) (lf 1116976278525394968) (lf 103364428988556) (lf 103364428988556)) (node (lf 5033746499) (lf 954873079279550536) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132901) (lf 1130534361642156102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3441003) (lf 12349472856) (lf 3441003) (lf 3441003))) (node (node (lf 6912663591) (lf 1035922479409578028) (lf 6912663591) (lf 6912663591)) (node (lf 114912455614661) (lf 9150621011627589025888) (lf 114912455614661) (lf 114912455614661)) (node (lf 24696963152) (lf 855785093397463048) (lf 24696963152) (lf 24696963152)) (node (lf 1116987274916986924) (lf 127557308186704) (lf 1116987274916986924) (lf 1116987274916986924)))))))
set_option maxRecDepth 524288 in
private def p34599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd328d6c233046200ac06490b4a3570db40b78c4d0472330286ac19721a946a601a803718a205cc63851a7853e0cb418151a5850e468e24485f4a13f1ebc3d6909e8d8b1b143d486a28d3f0a7434f51a19946172c658519f81c2052c03c5037a06e303a8cec4950be9466e24480cea33346441a651978cca0674166834ca32b0a1c2fa51938cca0bb41758344a31b019c0ce918ca323032c2fa518fa2a2414a8c6c2cd027145c60ab90b6a24f0a748b845eda24e018435e86e3016217b410050f5843e02c487a86f08ddf1e9c377518b81b201e28c4cd0320de34028c3cd81205e36128c2c43722d610f401a8098a30707142c88200a3031e64370517f990e319c60b917d827a04928bdc14f00f11a963cc86a4a2f330a48378c26a2ef017c09351758b9633aa8b9c47b08fe33ac8378ce8a24b017c8925171855a421c181516f8f5e1c528b6c0cb069945ae049906f086e314c2298d70a2d30ab48b3d09d0ca1000e0258002a2cb179456d47058e0a0ab28b1c6650c4a18640c990f105c20d328b0cceb0b2235ba356c7a90d59457e6508cb10b2241bc657515da01e1da28adcd7109e2363a86fc56d0c1a437c3b451598dbe455e3d486f0a2ab1adc3d386aaa2a719942f08b26a2a319ac024804b02fd437624190dca29f11ec23f8d6e8d2f1d0405886970d811a46348914d8d7602c28a5c0b107a61aec8a4c7990e75451e37287650e7d4516030806319d1450e0df8234a283164489f50dd811a437289fc37f07ad44f60158234a273199415b9139068944ee0db8542a2730d7c688513788f611fc89acd2120de347286ac08f21a944ce8378d78a2631b3c092504f809a413a897c483019d44b689580b0a25344a4058512b8d9e1e6435d51298d7a449e8318124a24b02c435d86910d9e04b2891c183030e325a890c0870112328a88bc193222d447e6528183191544763d386caa23704ec03c50d3a1a61a8288cc28300d20b2c1045117850619941a682cb1a214456332835d22270b2c1a25111829e13ea887d0f31a6544360c18124a21716e40fb46dd8f4e1b72884c06500f144168799104a20f1ea436b51058cd619a4332826104ca024413f9100a2070994880c1cb046943fe3d38736a1fb11c4031818721f702c435d90f98d221cec1e850f78dae43d63d486b8a1e7064c332827906c60d22866c6250c32019c03482e1219943c6332819306be0d22877c0b121db1aec875c6910d9e049a874c1992169439e07b8138a1cb1b443c186e2a1c71ea436250e1880e13d286fc7af0f2107ee04881faa1bb114c21b50598126416234ac6950dc9436e83784fea1b31ec43bec7ab0ef9435633290d483f709fc11841f383e600640fd50d786be0d1286ac0ff02d5434e3d386b6a1a311f423c90cf9afe41bc6c450cd8cca030c062834ca197188c81f50c9816e02e41a650c780d20a0c862c1c9041101fe032807ea18701a414181c904151e2e2fe869b8d361e2a860c6690c421844026804f0b1542fe31a90990cfd42f600d802f03e142ee0279030a17314b44f850b781c201e285ac6652167023c0b550118c6a4042858c6230c320f9424884f8a15f0e04333903307ca12442a950ad8c6a19421a3c6230c3213ea1a2c34701920d12855c64b05ce04cc15182de8e2718cc1d784e28d3b1a74389469f86061c5434f879b0ca1421e8438714a15318cc32f50a783a6075431650a58c5e16ec32d50a3a11e426684c87aca14304cc17040a1814211aa84fc6350d0142763ce909b8f561c1234cc79f0d321c9c1a850998d3e1e6c32950978c8a18bc34382e90cbd425631a8652a127417401850918d3e1c8a847c63d0d0142361a982c10e461c363d7870ca11718cc265811b09c942263d690878f5e1c0a842c29b055d420e02a81f4a1031a6438882c08e0f1e84383507f8c42184c80f507d84fe08b283dc27d045d41e62ea83bb08c512fe33e85fb0f5a1ebc3c244b5896a02ec25f50778c62138a83ac1cd039641b2839c30f20da02440e5827f045d41c603280e300f110ce1c48432a0df024c24583890875198e34286628627199418c8312a0db1994189506b8c861982834c31d0cf1419e1f78e1a80070194070815100f500060028003000211c41f783d1024e419639e90638f061b42830c3e50b4316642d0862ca0bf03040638030a0bb07340e7862c89ef191c27b806b09160f9282dc09318664166246843aa0af190c32d5055892a033a829c0e100ca41460ab8078a09f0194208807ca09b18bc331504b8a9a412624384bca08f0194207807ca08b039c149504381ce0db414a504184f617da219c093091610ca81fc61909f113f627e861d09ed40f62a88678a077152c33c5039890e12f405b8542a06f30a42938c32a06b13e427b8647206540a60498383205140ce242806b07fe0e041f25027890a409a818c06501ca103403e502f832a15342438542a05b0194242840707c940ae03280e5081a01ea814c44f090610ca813c4070979409631c85110ca5408e2ec86230c2a40861908678a03f0c7c33c501d850208c280dc1d104594066328856d202f1e743b5c7ab0ed5405631186150a77176433c45298a7614a423d867ca02712ac25980cea023194433f879b201f1ebc3d6500d8c4e18742d985af050a0822805c6390ca5402626684cf0061401e24e84a11775) (ReplayFast.packedGroup 6 0x1e0c38f51f1816e032414a51ef9a2a0aec64551eda36a2bb237bc7650ded44063328cc119f6024488051e9a3d232ea8e3c1cb238d47ae06684bca3d30bf468647338f321cca8f3c1cb04c1479607b918ca3c71c843a051e1811a19941228230a3bf09ec2fa51dda2aa02c2124c0510492476e0e581f0a3b30bf487bc0b121ee057a8ebccfb05fa3452889c6652225474e04884c8a38f19940488243046544660e49118a357054c17c512780ba034c04b8075216f1a943574c8385fa08723cfc0e70f3d318e0348c648f5b09e41a4479fa1aa189430c90f321a60b923afc08904391c5e856870584261bac3d1432f95fa066419790d5011e19ac31286190cd205bc882871705bd131e3d58704865f2bf486a832f0ebe320c0cc86250c3205b4631813d198a1e7c0d781ad0f5a0b942638cc08f5b43cc660479f95fa46b465e8919120246ac893475f95fa06643af81f121aa189430c802b039243a4172475f811e199400b818f02d51c5e17284c904c2039c340c36d21a5131e13b828c86630c9c1a8432f8d0242b43cf87a10e4e077457e90d5011e06640c790b7216a05bc01591bd235a0cbc0f28357146246ac1b68cfa865f2bf404781dd031e05bc85a802b237a19940cc90d5216e1a04856879b0f5e1eb43ce87ab0ebe1c5c31a803900ba26644f787f91366077c14e852906060c1c4e08331065e087c17384c700de2402340c1dd15fa435404781990cca063c85a816f005642dc34081e5237a26cc501852905d227028dec66b0cd219941328263143f09d411a468195fa43540cc866514f2287c8e982e914620d5c19387250e561eac39687170f6e0c0c3028680a16f189430c82df21e63442294c327239d132633290b6898f1bcc37887990f521a3c35c80b10a52131c2648010a3771eac38b509d8f061bd262fc0b705292bf66528afd18be4274032804b01c6054403c509d981e46f48dd91bd0332189430c91c706da0b7a159d09d0565471e8de81990c4a18648e391d586da0b728e3c199059e32a28e1c0e7052946fe39086b4a37b46f430c86650c4609e41a4819d238546f665c8afd18be066430886250c32188c65580e721a60b7465091bd042209bc07b8149193e015409084e30b0207cc0fb823704a2090c0df8c41194644840698035043e025c359c6f70eca1aca862c0dd04a20a3257ec19915fa32a4173814d218a46f465280e721a709dc14a50c5a1e6329257ecca902162bf48608c0e996b47343934afd996a2bf40cc8665143e28c448c8327027a32ac1668c80996b32d48628c0e996b434c57e9127028632d2893c665127a25341939126a1a72bf40cc8665195243146078211194a328488a82cf1956320409e893d064e2532862c10b21830194335817f22a2462a85bc1d104fa08d26a7c05102fd31be2a1849109f5317613b820890b71c24375c78d0dd506666a781988e1f186431184f4833306648da91bf035e1c3a41dc0b121a601d2387c85b033246d48df870f18de0db4635470f83321c3c62e883b236a46fc09e8143238e0db465a90d5191520ee41d8199236a46fc60f836d183520ee42d870f033246d48df80e1035e20ec308862318ba01e4026804f2182139c56c8a11158207a40868c6290b7216c86a91d490b706648da91bf10b6042c65482ed216d20ee196883aa16f1c3c6a78a1115be424614e82af207f1c2c39687a52159353e387832d0331216e387819910b6320462e8d4f181e019402590b69a9f050465a4c5d865a24aa42dc06701ee40fa387c66510b61c3c62e8c811a9e03dc0a2903f832204e26a7c70f18ba32040cc91b5237e184430c86670cca188c0db8b2309ca32d458985050a0624f4595814d0cbd31e613d91a298bb4354387819918ba03e485a80c90196066c64b867b0bea327262ec6110c46139486a870f18ba19940cc91b5237e2c4c50f810d035e24f2387c665163a1c3c845852d1625319613b90c48e1f19945448199057646d48df870f15fb32a41b68ca48e1f048c311903f0e1e3194332885b10be2c740c7816b005606dc1048b23019a14e42a18c788e1f199450f893d0c22188c085810d212106663878199239632ac69b8afd05de0db468a4afd8cca048c8ea8c710c22188c6ab84e51626136c6a78afd03622c8a57ec6110c32199c33286230a0614045958afd0cb6100427d51d58c4640fe07c90b5033640fa0ccc665068a47540cc834d04f2344433290d6a3ab0d7c654509189ca2c4a38ac66506ba0d12387d1d521221c3c38a835f1531470e0d084f88e2b1c3c508870f053a0c0c38a87af0f3642b48e18adea3ab34dc3878a11239642443878a99053a0c0c38a87af0e061e6c15790ad15be0bb4495813f1aad1c3e8eb91d50e1d475e14f863d0582048c8e9908f0f6247563d58717234d474620284b8a123474414f9090a3a71864311853709f1474650891cf853a424684883029817050409f8c0aa39b1e843cf46bf8d7e02c28e5ccab21aa323a8e4d167055d471e64691c5a1aa32a28e1c6110c32199c32f51c1853a0aba8dcc29d060546d61a78665237246d28dfc66523722bb28decca11956189430c866519020b9415d91b9151146ee1ae8ca8a3730cb41938a98a1230d448488714a36f16c42d984930be946d61948a88a3670a7415651b19aa611ec6af51ad811e19948d651af8332)) (q (ReplayFast.packedGroup 6 0x1cec367928723a6340c94e8d079a0213c464380f5024e0504683529da3a60dfc94dc05d07a20fcc683529987e20f42943d28b04e6021c0c2805d01621aec3cc86cf0d2245046229287252e148c6b784f124fe324a94bc05d19d213c464280f5024e050467751ef80ba47bc6948c8b028204aa948d02f1ae14a1e139818524fb3484043805d01621aec3cc873b06fe49f41e883f319dd49f61bf805d01621aec3cc873b24f93116048866504ea471c8f08231046e31128fec49123f7039c0674c45810e017405886b70f4e1aac6228039042247ea622c6b70f4e1aac04391fd188945061398087030a017405886bb0f321cec6818cdb228234042789286a28301748a0528b8d224a2c6c4929108de4a568178d92a523343404884c919ee0c8c9088185010e017405886bb0f321cec9488d7f09e249fc64e529186fe4a44949c3f31b314a4602e83d0a51f343404884c919ee084466c528d850a17d2945c495250a495c67d528984de337a943d27f190d4a1624a91dea4ff03d4927c2bb22491a46348851f24fe4a146b492631ab135a69278087030a0bf46b4524f81a6035c9274d699a5641bc6b48d9b1af211fc136805d01621aec3cc873b250e01a435c87a90de2432c13b92651b1e4a24929858f041606fc2f48222a51309b400785e104454a1e6cd8d7908fe0174678859107a94a1628f927f1a124a146954d69a0de35e41f683f11ad240a46c75285812609d466a52838b6a4a062c88b26a3c309d48f0527f8a3e148c6c2527d8b220f5a93dc5df24d134f66a8834906ba34f293cd0cb0cca49be672926f069149de15b834ca4cb024c9325275870649ce06e846aa4cb120c0759265087549c61a682d709fd49be1ae8ce29abf443c6af526d806a026a935c36d1a7d4986242870ea34702ec14a50fd9a7e0d7469046918d2243f49309258a1fb1a4493091a30d2243f4930c27b1a5543f687e85f4a32f11bc02e837f232d494e02e919787e20f4a87ec6911b0a363c87e8d590d22498a87ec691092635e41f8837f018211bc06b808700ba061466a8d0904d602c435d87990e760f4c87bc58f0be1335633284c919a91a4687e90f704f6099c06680bf0a4e061c043919720de10dc86e844f08760ddc92f85ef0b1e347402e847d0d22494a92fc0d31899494e02e873b07a60fb468c519784f6348287ed0f704f6099c06680bf0a4e3484837843b06ee349487e8d1ca1ef17d487b85270c32188c249848f232e13fa919d0f31a4143de8d190f6a43f199404882350042497a87bd259246609ac9308527030e487c043805d2482360407a80d708e643da919c5272466494c049848f004610ea930d1a324c1497e33586690cca02441188235019e072c92f526180ce487c929826b24b2149c0c3808700ba360406b847301621aec3cc873b24c217e42c7926b1ade16746c3526b88e649a602e83f107a9498604385271b02035c0c3805d08e602c435d87990e761ae43d486d7092635bc1f8815f24ab00341e852538a4e48cc92e9255231148ce3328d0301221324929521fa43e48cc14392611ab148ce9308d5921e2351a90fd21f246609ec933c2871a29499601180cea467496490f85271aa60a1c8788d3ea43f149c33282fd2466008400e8023018a031c11a921ea4c743cc69552618cca0bf4684809109920a0466ac23519e2072c1088cd4a4b3123c2fa51979aa60a1c8cb524b81b6033a8cbd1971a7d48ce293866505fa492c919809109920a0411a81cb24ba496292fc0df04c949763328091050208d4017848f087549669288ceaa4970bf4293815d010e432c02e847d24aa1264074848924b2340c9258093086e034c01a80cf087a026413391dca4ab149c865866924b6024c2478437087600bc1bb838308d6495406d90fd019e0a04682525b8cca340c04884c90502494a92cc48924af0a042fa50fd810e035c1f890fca4ab199413380cf046a037467d5253846a33ac0e592518422333a927cc5921ba363a926cc5b21ba364a925cd091892341429390dd1a05492617e8164a48f323c6499245884a10b2921d11519f947de33d91f68d831b040585241992e149c649523f9b36149c867523d993a11ec6495237a3a634042d59236a47748ec135826d1aa216ac6af523ba3a633fc68085ab21a148e63cc868ea46f462423d8d0ca463434491852359aa2356483785271aa548ce8c485271a1148c667f826d1abd48be09e8126a45b02dc0648290a457083c14682b7069e0cd2914c32f244f468465d442d8b9610b2868c26b21a1489629b9223879e488630c862309fd487e21d8d02884b09ac17e800d001e05942128222a43b1a5c1ea521ba0de361290cc523163944c63cc9130a29f453c6bf84771b11485e35b80b0a42b34bc2ce8d1ca42741bc6a85211a42209c41398ce4a42333dc1378d5ea26744cc6c2520f8cf633fa905c5cb241548362e58b1ca19706440ca90caa41710b4904c00d02c1481e2e58cfe8f271eac3c9860c8da71b943b286d3025948160e282fd046e0872901c195196d47d619491f4a4031994549832d15c9178e2f18acaa3ff032c06485f4a1d7057c87586d8a3fb00d404b4cd99a1a471c66c51fb812e311a86dc6190c46022404590db1a0547e61358d148b5716ac2fc51f78b963612868c2731a19120624090d0a3eb19941938a80a3e7) (q (ReplayFast.packedGroup 6 0x357c23a923b21dd34f62188691024e34f46af847522a643cc8b58d1d09e2021c0ad911f191603d489c9124a2a74844877c4310d22049c043805d1aaf35442788c8f1aae03d40c1814121dd34f611091df232a049c68a44318d22049c69e843122a6445c6225153886234f411081270d22021c02e924d1abe11fc677916b0e761e6435d80b102ba40bc30c83cf0c4216d4676859122a549362188221024e1a442fa8287188b40bc6aa44319a7a049c92183f108e234f434890cb0442150c2a28127010e01749338d5f22d649340ae80b1188a10c2926c619079e18842da924ca4cf499c2fa4d3d8d22049c69e90f8a4f30b5c1a6526fa3a61864332862319fe0d3416b84fa9a7b34f4865822119ce049c94d812700ba088434890cb0a86151469e827707e217d46af8471010e19941bf83d10e6e1cec3d387990e9e1aec25284210bce02c40ae885f01ce4ac288ac0dd256134f609386911a7a43e681790f31aa933be23f83cf00ba33bc1bb837f219a458495283d4a19b024c21d4d43a19a033a677c47f00ba0f441eb83f30b2233ba69ec1270442477c6af8d3d0b2243cc6724d3d80ba088434890cb0a86151409383cf23be357c1f88d43086211fc30c86210b6a021c69e9152886311fc1e786b70d761e9c3cc874f0e7612941e883d5087a0ddc21891609a870fc409383cf0442477c6af847f0c3218842da808700ba0dfc1e8873b0f321aec87c8d3d82ba02c4133827124f1088634884910442347486580cd0cca049c34884911a7a088634884870442349486580cd0cca049c3488487044235541a4835d1a8508860938221222a490e88b8d14a22b1a4424a8221248543e62f29152988b1aec3cc873b0de70fc402e92768443049c348848d24de08846a991151a7d0886943926f024e1a4424a8d5f188a09b41f8846d01760334063808700ba0dfc2e58221041606fc11190f90de508862c791970e720a443d482370de20882943c691091a049c943929ba1e6354a943c46d010e049c34884951abe3114136805d02ba49f605886bb0f321cec1f8927786fe0f42937c1270d22311424680cd2196199493b926f1aa60d241ae8d3ea4df1a4424a8619092218842da81271abe033486586650b962c9c2c8926ea4ef049c34884951abe3114136848d08da033404390cb00ba19940ae80b10d761e6439d86e124f207142c89197040249dc6a94c45824e311493e91d3222e33fa93ec691092a3114921c1271abe1234248846d0c4218642da924302ba49368a9859119bd490e93e916b84e2337a622c127188a474c9218cfe988b049c34884951abe123424884870c4218642da8c452536456c8b591e121e633fa8b5c12721e631428adc669012a110c2338665161217a45834c45824e11b40668087219619940ae915b0db231148f08cff06920d7467e4c45824e1a4424a8d5f08da31246228c46a2b7049c34884951abe12342368d0319d631161388c448db300d41bf844301321abc3cc873b250d049e34890cb024e034406980d721d64a7c17e92a3011a1b646c692b122d640bc6c683230a6e189430c86651b02456c9558ced05ca0aec8ef8a890b96364a6c6c487092235c236cc691024e034c06b92a3011a43ac94f82fd01a2432c03686210c3219941e78d8d2562477c36c924d0b6a437421b8ced08ae1644211841515f54ac60348277019d3636348848d1b194a8e8178c568db3477c8178d811b26172c36c529fa05e4a0e62b91e11a0946d668691e118b5363609380d70d22121c2918d808db30f3c31086190cca4a0c6764127824e1b646c691b4a4e711d494690cea36b1a44246906f236a477c68e51b5a0de107c86784752521363636c8691024e11fc2388d8d230b12348ef90eba05e34926c6d2950d21359e1fb84a499cf024c21d8383004610dc334827724ca49cc06746d9824e024c348848d08760e0c83790cb0a8610dc21e837719ce09ac043818500ba02c435b87a70e9e1aec3cc873b0db21aac2a291851aea0fec25246d980ba0f44211c3f307da359a093cce705fa0614348808700ba049c94f84231ade13c46498d8301ea0504875415f8d9e1e6436c815e8b570a142d544238d22339c093929f08da0bf423d846f0846363494692949b1b432c2368543064614dc31286190cca4a4427882e5236a2bb40dc902f127a4aac0a08d8ca53f11dc238929e824f339c13581850d22021c02e80b10d761e6436792a30a4635bc2788c9301ea049c0a08d82a553017495480f5024e05046cc52af84ee17d2956d2150bdd4aae8ad8c94a55335fc2788c9ca4ff0614043927ea54f124424a8d7ea547339c1358087030a017405886bb0f321cec35c87a905fa148c95292a307a14a961f98d82a5471b5c043800d02bd4a8605d80cd05214a6e8b09152a533017494583d107ae0fcc2c785f91b314a2e24384951b254a1e02e929899cf061434880870cca4a1c049906f091a10ec0178ce72516497411a82751a3a11fc699528b883e4624238902f1a09339e246809308760e0c1bb802f20de0c8c02e86652516132492e8235242209d405886bb0f321cec6998d1d00ba0f441eb83ed0b22339a945c48d012610ec1bb841f00ba462494d873b0f321aec058826724b24342943c69125164a1c23a847b253f40bc6c05287a51609cc0c28691010e017405886bb0f32) (ReplayFast.packedGroup 6 0x1ae43d486f10dae43bc05d827700d2049c8a082fd02ca00340059253043a163c11b922aa283474c684848d22671aec3cc873b23a64a7468150ef87e21094211808700ba02c435d87990e7643bc91286918d2234da877c08700ba02c435c87a90dae049c9028c458cf64a3a348c27700d20b3c107858f07a9109621191d3024e021c02e84950926178c2128d511a021a0617e826b01621ae43d486d702c5178e0c281871ab11096043805d0bc602c4212868104d634da340c42323a6109467e45e3884a123c1f882211a6d109605d8681084743cc0938423084a11b48ef91b10d22484a212c4250846178c6228d588bc710942118d5501d6049c04390cb00ba061c2f191df2422357c05886b90f521b5c3a386911aa201ac8378d531a7a033c13a920b19fd34f6048920711811a466af915319c9178e21284231aaa339409386210c3212142448d510b6a355c6af4423884a049c31286190d2211b469e91df08464a4483784f105ca48f494a91730576178a211c46d2196150c093815b0cca0f3c23f914f1b26024c21b9265205212b413a842323d22bd269ecd3d0902366c23f847b243644e269ec46d23bd1a460c28425010e017434890ef23be484405886bb0f321cec3678d3d19de4a5c348842521de0614043805d23be484405886bb0f321cec3678d3d19de14dc93f902f255534f602e92a9252634f2877c1270c4218642438491092a4a2c6c6914119d91a4634891df24860614043805d084a1a448ef92110162049c33290ef20de44cc8df82fd23ee2c728dfc06b2196450e33d8d8f1a1203ac6ba5133830a021c02e80b10d721ea436b8127241143be09386210c3216d489c921d1aaf16448994691884a1a449088d57227212146c7867b1b25355e3108619079e16d49218185010e017405886bb0f321b8406680c1024e1994666859116360bf4196867b1a12450c1004ccda4c2364a348c0cd030a1094043805d091e12242498d8119da35c41bf826f01621aec3cc873b21ee0f5a212cccd0d2233942128127010e017487791df2422357c6ab91538c4218641e791418b2216d4899c5e117e143be0938087092212542468d511abe354c2c8837f232e335439c8d958f521d1a348c691199b11b4238847508de477c8674691830a109409380872196017434891df242202c435c86bb0f521e6436b86f10e8e1cec36786f3199a4aa494b806b20de13c493f92472282039c6bac09104ea033a666d0cb23be021c0c2805d01621aec3cc873b0de61ae43d487470de21b5c35b87a70e9e150c2a28ce91afe35d41fd84a5087a33346b78d61812610da666c127010e3334221842d18a6478468046f380ba0fc469e4691830a1094043805d09221254246921101621aec3cc873b0d2233a43798cea8d23021c0c2805d01621ae43d487470de21adc3d386ab091a124406680c1024e199434883f1254e35bc6b0842b084e172c00290ee8d23021c0c2805d01621ae43d487470de21b5c24a8491091a049c3488d6f1ac233342134691810e061402e80b10d761e6439d86b90f521b5c093869105fa316692a81648d23021c0c2805d01621aec3cc873b251e45042c891c7232e4942212c127010e017434884251b2a31646ac8d51030e41bc6a991df2422357c05886b90f521b5c3a3915319a93656239846f22653166212869123be484489c8087030a017405886b90f521b5c0c28127010e46fc902906f0d721ea43a38127010e4a3c33d8c58884b1a44093808700ba0304066846d084a35646a8818720de124c6a992111abe02c435b86b90f4e1ea4355874719aa00146ca8cff249b172c220842a9b2b19948f0823118a208dc221809a99ab10b42138cff088647846284c599b0a342421391e108863162212c69100ba049c212846d010e061490880b1243a44e466a83fb0cf63652921ccf10cf633da66ad1bf19a9487635c87a90dae0614093808724134a3c902c2fd02c5335683786b90f521d1c093866519aa4a3c17e83db15e9335623680cd0182049c043867b19aa36142168d08a37f1ae43d486d7030a454e0938087241144e66bc867b1afd10960c2846d019a03040438665091e124c6b78ce904de02c435b86b90f4e1ea435586d70de21d1c6b08427000a1094877cd0123c208c462982370135358613780bb0182021c21e843f0886358462991e100a6340490280aa999b061404384251a0208448e38ccc8d23021c02e847107e21a448ef9211227235640c390eea2731a448ef921107e211c4043805d030a43be05886bb0f321cec69e4c4799b647846234d3d879e0f441ea837706fe43348b08d888d230fc4238808700ba1a446ac8ce5030e34f46af92110b22487269ec0cd08e2049c043805d091e354c1bf8d3d21ee465a69ec7390e761ea43cc87470d76109c058844304d21d0662891e119fd1a46238808700ba0614348921101621aec3cc873b0d721ea436b818507e211c4093808700ba48241e84691891e061406680c107e211c4043805d0cca0884058826b04de496c66d837f23c208c41e88c47046e1d0422191bf24d9088602e86b90d761ea43cc86d70e760f440c28127010e00341bf816505fa496a093c691024e088406b8c4521e643aa110c2210d2243ac1108691024e43e2218d1951abd08860938d3d248634f413b90f3024e08842188d3d251a)))) (q (q (ReplayFast.packedGroup 6 0x34cc33586210c3219a433283cf0b2216d45f88b1b0422108c10c85cb043634844f690dd04c1108e67d827f220108860b1832302ca002c69285dd091210c20b1c00b024e021c02e8d15030a058c699827301621ae435d87a90f321b5c37887470d9e088468e91350846474c9228cfa8847345469981850bd6337a110c00b1a2a0614043805d02c634cc13980b10d761e6439d81650846474c11044239a663494370848719dd058e00581651a4a12249468165001634942448d15030a049c043805d251202c435c87a90dae495c8eb8162844333ec21183f31a510596005816508e211bc89a421d85fa0aec540416582ca002c110821d222e443c68e8d85010e056c02e8cdf085a02c40c3911f09e234aa216c6b90f521d1c2168cfb04fe1a42216d06f1a42049c04385cb085a10ac1bd849d1a3234bc2008b88843b002c1108165024e021c02e8d151a3a34cc10e818504e6024426480b119be1aec3cc86cf0bd717ac27891ee844305940058d1d09264ab20b2c00b024e188430c83cf02ca088488b910f0b6a355c66f422180160594093822123a60872110c00b02ca0884043805d24221bcc05881851a291bce35d87990e761bca370cd151a6617ae33d8d2a82cb08848ca800b04424a340b2818524cd05961f881650847021c02e800b23f202c435d87990e761ae43d486d70432049c8eb8c5882cb002c68a8cfb24ba0592110c00b024e17ac8e98221222e087633291d7043a34ca110c5eb019a432c33284950442178c93c9122844312542f580cd079e432c30c86650c4649c4247800b010e017421191f901621aec3cc873b07e2017411092771aa5108e2f591d3084517ae1e7800b024e188430c85eb0b6a1b840c281871abe337c6958d070b2212345f885cb1a411b8600585eb1b0a033404390cb00ba19940588ce70d761e643708d8d069a443c15b918319bd363600585eb19ce086409383cf0c3218842da866519be475c699859116353616908916b221d17ae00584950bd6061c69545eb8016339c2f5826919bd17ae86580cd0cca17ac1a4848f21fa021c02e927c99cf03340058ce69ad31a843d3873707a1341e0668ce799be1a4610891008bd7123c0058d1502cb0fc4005808700ba4a240b24423801633ea0b2c2210161002e09390cb084601a48e98277001611b40b28691246e17d46738d5f08f61a0407580cf0bd62302673c481024e432c3328d7905fa4a4442891fc8d2305942368277079e11dc340926523be453a340cce71b010596236847108ea11bc86785ab19ce35ba005c00b02ca061487990f90bc5059687981650016108c13b91d300d2049c04390cb00ba1a042fa923b01621aec3cc86cf1a7a341c3488cd49a7b35546af80eb24ca34f406746918cca1a4266ad20f1a191a066c68681188a333433d8d78999b35542428d50988b1a046c984851afd1b6668284851a011a0624484931ae105962118277010e432c33283cf0d020c8c1a682b702ca477c8878c4501ea49bc136912482cb1a0421190cb04ee19941a682d70016474c093808700ba0594887922524c6121c2468d051b0209b436c4c458d02108c86582770cca0d3416b800b23a6049c043805d192a321c932826d19261b6605884251b2a1ae20b2c3cf0c32188c0b246818016108c13b91d3024e021c865805d0d0217d491880b10d721aec3d487990e8e1cec36c8c4522e635a46739133254a0dfc2129298988b108c13b800b0d0217d4034812721961994622869185fa214433d80cf01d6364a340c00b0846474c043805d0d021a4491880b1199a35542438d58999b1ae43d4874700161a4421191d3024e021c8a08d69090e123494584251b011a4624a84891b1d1a06005842304ee474c093808721960174340923101621ae43d487470d221b6667f8d551abe49942128d528d2314dc005867b19991a0604384891aaa1a04682400b884609dc03480872196002c3488185030643cc07385e3191e033c278808d0126354462886d91aa51a46879800b084609dc0348127010e432c02e8cd5247602c435d87990d9e1a449468d071abe35646a8906f23fa34f669e8d529a0f09dc8e98069024e432c3328d792552339c68382fd163a21442e591fd1add341e02e8d069af319946bc8d091b3641bc17e920d1b091a46043805d0016108c13b8cd5247602c435c87a90e8e474c09390ef22a61a4266ac00b0846474c0938087219601741f88cd5246202c435c87a90e8e45cc67f8d5f084a339c6a951738d761e6439d86b90f521b5c2118127010e432c02e8ce707a244cc00692489ad3049c0438d9b1a1235a42128d84a2a7002c211827723a601a4093815b2196199407380cf10a219ec8f450ef8016335695784228e3f110c449400ba1e6002a212c37f0859059624a84fe8017002c0b281850bc612446a841658016108c8e984252462049c043805d01621ae43d4874702ca1a4667f8d511abe41bc9268d5282cb108c8e984252462021c02e80b10016049c332921d0cf6059417e821d8bc22c720b2cd0909223402005c4250846049c043805d07e2002c0c281830bc6357c647848d1aa60dfc66a87490f321cec348400b8846474c2129231024e021c02e80b121de1ae43d48747001635646af848d1aa60dfc66a400b8846474c2129231010e017405886bd0f061c7c35d87990e76) (ReplayFast.packedGroup 6 0x30419790cb0cca108c86a816b005603b407c823505fe034c24b88b90b9605bc62a44978e763422211c00b065e32ec65086f32341088623680cd018e0304068800b2196017433280d70442108c0938c4123a6434437890d502d600ac07680f90416125c20f906f231232446398089027a02c462e86bb056e44c224bd1d30016126419784970b4a342c6cf85cb1b0d310600582210846049c06892111881108e06680c70182002c19790cb254e47f424684230b9635ba620c0d708da033406090cb00ba199437890d502d600ac07680f9046a0bfc20f906f231233a46488c7301120aec09e912885ff11b4005832f00ba0bfc04480b10d761e643678b1b0b9633ac6498bf118e92c6e02e8c9d18fe2fc467b42ff88da0334060805d00da0bfc66d8c8701160aec058912b22fd1bc606b846d019a0304005832f00ba19946578cbb20de468465891c723c208c40458c9f188208dc05880390886455404d4221819a031c06080d100160cbc86586650de243540b5802b01f208d486882210416163c58d848d18ae0fc406b846d019a030402e806f05fe324c63a8089006e04f441d4b1b81a22c6c37842218cca033406090cb02d600ac11a80f901da4354005832f163612341108c578312327464985ed8b96321a110d0d101ae11b4005832f00ba17b4426808901621aec3cc86cf044201742c88c9d18fe2fc615d917c8bdb035c23680cd018201740378d8919d60bfc6498c75038a02242f64b1ba1aa488a45cc16f18b517b615d813d0bd92136686859119b51cee33d8d0c8de3035c236800b065e017465d82730de2474c89091a1091a049c05886bb0f321cec93d46f1801632ec1978ca1109a468424686f0909b002c379d1c70422327a378c00b197619ec65b442d81621aec3cc873b24d1034600590cb0cca09ec63c868101a232ac6aa808f02d6007c8fd800b239632ac332808f219605ac07c8c71027a46a402e846d091e124c6a98d5106fe10b2068c27b01a217d22f5c669011e02340498c4108ce1c7c65840d198f2002c30c8623092a124c2f580d1086310c465945eb80161254093849308da031c0608c790d0209ec865805d0cca108c657808904d643540b580b1192203b407c86bb18e61e6409e86cf024a17ac15d8ce881a3002c24a8493091e186431180d1196210c686a84fe81a310c48e9800b092a049c23680c7018231e4340827b2196017433280d121aa05ac01580ed01f2082c2c7919700de1cf41358783190e319c368922e81a310c48e9800b092a049c2368c790d0209ec651826b01a110c60058495024e123c23680c118f21a0413d90cb0cca1bc467582ff196209bc04484308de3002c24a812708da030413d90cb0cca1bc40b5802b046a1bcc135874784de336a379c37f01160fc463c868100ba43ea378c00b092a049c2368c790d0209ec650826f01a11a5e047816b003e47ea340c00b01a6035c62b816f196517ae00590cb00ba199465790d502d6324401580ed01f231cc09e8125056e3172218d0d502d6324c076924e885b0fc46b48074884b43fc35041658016432c3328cab19fe023c0b244238016432c3328caf02ca340217fc00b219619946588d0302cb44f40b541278312063464b90d5196d034687b806f80ba022c34b91968017432c093800b01a2035c037816524be349404690dd24660bfc88784231a3a12142168cfb0b9601c42f58b8885ff0a1c24490f11a850596879806f8016035c0b28681010e049c00580af086205943788d5f01ae432c037827700d234f466680d305fe49946a984250e921e6439d837f00ba01c41e846f188620bf486581270016034c06b816505fe0344037866510a24ac424284870e1d01be21890cb024e002c06980d702ca0bfc0378c511abe43746a985cb0d7210c40b28d5f2196049c00580d301ae0bfc62890dd1aa6172c0388b89080a357235ccce51abe188430c85b51aa216445f8406f8862086486581270016034c06b816505fe01bc1e786b90cf640bc6bc46b980de10c417e86b88dc31e3c36bc72d0e560d5a35cd0cb024e002c06980d702ca0bfc332807115ea10146cf406f8cca049c21882fd02ca188430c85b5163605940938665163a17a467b800b0c4a186403781ff126a3534540814d05c910c600580d702ca10c4340d0eb0dc110c600580d301ae059494f87410862474c66a8d088863002c0698c4701ae4a7c0b291b52196049c2188681227201ac8a146818c4218641e785910b6a22e48a14431a196049c00580d301ae059417f86210c3212142da8d5722710bfe31086190cca34946aa8d9325060bf433d8b1d1b1e172c2f48d81163641bc24686810b69059600580d72196059424491df05fe345417e84311a3a002c093866500e22bd42f5c4051a5d10c60b2848923be0f3c00580d721d61c3a0b2c00b01ae034c0688127219619946928d5518ae4a0c13d82fd011a21340678163892a124c387400b8016058c218800b02ca34940b185eb226a11e48178d2a8d2347d490045eb82c60594005847708fa34848c28d2a899340bc6cd4431a26e34ca17fcd2519f60a0490f4221a2ea33da0b1c1650016049c86586651a4a058c1108d33222e337c2118d1d226a12142168cfb0b962c7417f82111a5e34442028b8900e625f48c98a6317ea40fc156442d84fe487a211d11719be)) (q (ReplayFast.packedGroup 6 0x2aca2f1c087193a364c8da8cd91afe03d42f146cb810e061430c8623084613fa364d14f228a002c614821d0d721a02211c61902c6453c8a2866502be024413a823500560084118823723c2471c33586250e1e1ae421186bb81c60ddc16e8139028e05fa35cc0eb0d2f121c0674681801630e433d8c3282c7057c0b182750be917e606a91248bc70dfc01f844301aa026c00892390d5d10ee33484670cca490464a8c3f08862c041968aac8847002c10e8c2886ef008400c917a843b002c60a8c2d18263024137803f088603548ee809a82bf188430c866502be087426481850306178c6a98ce519fe357c64784f10b9616d46a886b90b220574593421d843a32ac9428126843b4a142f1415fa242002c1bb821d0992108c21d806b02be308469b85ed81c617ae0ab915100f1057e312861905ca0bfc33282fd02be33ac6498d8900c2071407a82bb151217a4369820082bf0bf4312861905ca19940af8523163a10dc2e582bb19ed13162628d790d2219ec1b68d4c898b149c92082bb19e1057e17e8665104e2a2421b80f502be04b221dc377068d108e10e84c90c4a18641bb82e505fe33fc6818cdb190e343415d847b084610ec93f902f0922150c0058c171a0a035462481b102ee430221dc67b1a11108e31086191a0216d4426852315910876312861906ee0b94005866904f631e410e8afd195632c46078ca1190232cc03280e30576108c24980cf011a10ec2f5421d98f209ec312861906ee0b9433484c5084601ac1e784930bf2167410e91fd011a119c6ae866505fa20ac428885f108e0ca4210926b1085087663c827b0c4a18641728669043a038c067808d08ce17b46a992351aaa1c7c62845ed8cca0bf4415885110be211c9208421057633aa10ec6250c320b940058665182a303461090370439131663c827b0c4a1864172800b0cd2305c67f8d0319b6321c03280e30576108c24980cf011a20f4419843b88ce108441744238c32188c94284fe86ef108c21d84c906ee1312264d22715f9131600586210c32199460a8c21185230e417e85cb163a40dc27885b52502309a240c139002e467a21dc16323bd108e0058c1706ef019c1a6d151233d0cbe0a3807885ff0bfc135826919c90bfe3a38cfe844334fc2938d4682cb09ec14a40d18f061b22005c0d10442002c04990cb0cca05940b5802d0876033417f400b81a2002c110d11721e60342005c00b065e0884068816505fe09fc143843085ff43548b180d082cb0594110c0d10016432c31286190cca09e41a4834d06ba471417040d181a2088468a42b9891e4a32110c0d1044241bc04990cb0c321994311816521aa05ac016843b091a13fa110c00b065e088421191d305fe435462b82210846474c17f8665011e432c0b580f901da03441bb90d521a20ae402e84c5192631d4681813d01121324058846d24e612048c344c980ba43b2262c2210846474c17f8665011e432c0b580f901da03441bb90d521a2017404584c5099202c2262c00b065e474c21b805d0d761e6436785ed0b9613122f6c6bb0f321b3c02e85ec884703440b290d50846034415c91350442484406881650d02132623c847b08de13246c946818116199404790cb02d603e4076837721aa017405886bb0f321b3c02e8c8b18d62fc466f45eda45e31fa262d22f18cd10de2f68c9c8863348467d85cb1a65108e0c48c8a844308842f782b901a2485215cc3cf057243541a3437782de497a15cc0d102c90886068849502ca435430c8623092613fa0b2c00b19490346005832f2196017433280d1044232ac8e58d5f011e05ac8d4802d01f231c409e8165011209b42e58d5320de10ec6a8846d090612343408d551ab20fc40c5883a82cb08840b2827519fd088606890cb0cd2088415c91d304ee1a5c21882ff0932024c21b843b24ea4ac215cc2210016432c33282b906ee024c837843b195e00b40b5437785720344908822100160cbc865805d0cca108c04790d502d61a5c00f802d01da03e413a84c506ee172c6758d6f192631d40e282bb006e04f46c181290d961b443d387830d861b8c088820109b6163c6b183e50802361a1bbd0d51a06321c0c48376898b017464e8c7f1a1a33dc6bf8189057600dc09e81c51636366436586d10f4e1e0c36186e30222080426d858f1ada0f942008d9e86ef199404790cb02d603e407690d500160cbc02e808b08f6172c66d8c67190e04f415d81250da21e0c35e80b101a60af60b78c488573034490882210016432c02e86650db2107c0498437087610f4017802d06ee0e0c85a8cad197632848af803b07da11fc1eb87370e721cfc3d387a90eca1cbc34686e507420e7c50f800b065e156402e9121194607148c1801104220af415c84c521bd1b661e780d10c32188c21190d509f51a5e332869685ff002c914422184420bfc06680c701a2474c21890d50cca0304865816b0056189430c8c5d05be0334821443180160cbc8658cb3197649948d042ff801608843788127019a0304068832f219619949088431188a1bcc86a816b005603b407c82350db2172c17f906f24ca35c217fc2ff0d0212146b746f39966121465746f1819a0304005832f21961994243928b091a32cc6c0816b0b9600ac11a8d04886318641e78221019a002c86586230de2499421846f18016049c0689211019a) (q (ReplayFast.packedGroup 6 0x1e6332815f011e063c0b58017003e039c86a86250c320b9400582ff00f2087461040798cca023c0c7816b01da005c00f802b01ce05bc0ad819921aa184431086190cd20d34264807d00f204ec0d78377024e049481790310822101c2c284690b62125c0fb8423237a333c6c48c5522c208e44d34125835219a423384231a0636246498d8118aa02240c4812508ea035489641278cca023c0b580ed003e056c0cc90d50cd209ec63c80cf08ce11b424a812707ba340c6498d8118aa02242fc43dd87ba1a421bbc377191913260058c1e869b039c1b690510d22002c3348c151852303460b82bb0842172c1a68c3918f2119a21bccfd0b963532211c691086e10841a682bb19b6172c67b43dd88420d321bbc2bb19c50d362118a8e844307a480c41a980be0184642415f82be474c0d484c9050a17c42cf8cb8835306a469b81a902be002c61080e100d217aa10ec07902ae34da0d4c3dd02be01a431286190b5606a41bb834d05be088410e8d4c84430a14312861905be1a448ce8220835316ac070815f035201a433586670bd60dd22d5c1a902c50f760af91d300d233f40058c1706ef03842f541a982be474c034866b0c4a186433480e706ee1b3c36985ab0dc6098c024919f00f2055c16f8d4d0352087610e8d3e8353057c03491d30da6189430c866b0b5619a437182630092467c073807902ae0b7c13b820f00fa02340d492b107ba0d1a371c0e70db309dc14846d381ce09dc36c82948b571314371437782be0ddc03486d30b5601248cf83468b57039c13b91d30cd619a42d5836d098a098c14645ab81ce09dc8e9866b0cd21b8c2d546f18322033a372c02f07951b8e03486250c320134632919f05bd1b4e00586d3186d1b66005836d183d1b4e13b859f0be11b3e0af91d30016305c8a8800b23a6305c073806900f2055c67e46cb839207da364c1c903e91af61ef84fa8d6f002c61b40b181621af43c187630a7916ae131829086ef124c2d5415f86ee057c65245ed812240721bbc15f06ee34522f1c04f205510c6032804d00f90dde0af8d2102be0ddc2f18d1088470c9c211437782be0ddc218421d8cca0bf410e45e38122002c3328c1b01c2055c26285e3003201248de82328bc7002c8848c1a8877024433586690cca440c11844318cca10c48eb921886ef057c005866b0cd219941bb8091050208c411a80190042072c13285ed087630a42f18d3e8bdb0ddc1409190887719a4335815f06ee02441408665046208d40e5826501b6008400c80cf092a002c60d85ed1a550dde8ff815f1a42057c1bb86b705fa03a4817800b0cd619a43328623183634ac0328527087621440ab84c504ba33044d78239189a0124055817700f640ac3898c6b1a3234a426d8b0c8d6f40bc68485270d6e10ea35dc04920a51ade005918f182d1a0635e80b086ef057c66f815f02c60ddc340804920a63442340c4950a861514944866b0cd209842338cfb1a4a313423782fd01c201840328185010e199406a8443016249fc4d686b704721e9c6458cc10e9e052c02684a507ce01ea1bbcd2b06ee01242939053087517b6293843b0bc7055c8c543778cd2119c67d82fd189a0ddc69244c5809a414a21dc66b0c4a186433382dd06ea1a421bbc66508862c042938d2a82c7002c60d415f8c32188c0af8163240614dc0c0c19109f1058e0b1815f0c4a18640c882e50016308469b815706da0bba0b1c37702be032405e800b0c4a186433285e3030230a4675816305ca324c15d843b1a0608d43688d868877362433282fd0bc22a220c0c15f032a060210ec5cb23d90606312861902c60b942f18377079e057c0c080c9017a188433284c50432471c8f08231046a08dc017821d0d021b442d8902c843b0f3c04386210c32087436885b10875131624b82fd098a19945448a810b9648fa2f1d1ff02bd108e3328a891502108453e437782be065491081638322057e005866502be024413a82350846303c0b186d11971058e0af80910cca09d411a80210016108c60780e3019e058c65d8ca1196232ac8f086250c42186433485b5195e16441bb82e519020aec36784670cf6121c65b43778846002c607866502be024413a823506ee32a2211c66502be024413a82350016108c61085e30da235722f1c15f0432108c3a091c7198e00fc672806102c646c46af8d53010e19940488275046a06fc6a8837f0b22178c64780f500221a343d48739227d178e30c800b1842057c332809104ea08d4015802123c219ac31286ba8847021c0b1866502be024413a8235004208c411b91e1238e061421185ed0bc61b2221dc66908ce10ec36586d3057633d2369c6cf0bbe4592365ccf705761b2a368c0e300420064204807c8d97364c8da923f08862ab2364c00b043a30a22f6c0eb090a033a2f1c15f0122199413a82350042108c00c80e3019e0f6c03e421d801630e423d8c1500c208721bbc0e306ed108e0c2808702c64844332815f012209d411a802123c2189430c914f08460b9436586b90bc633ac6498d8118aa035493f45e38cd247842338091238e09d43328231046e08d40108087030a1b2430c86210b6a45140df82190bc61b4436985ed19c51b4e15d8c95187e0cb48ad46d1a3c2086436786d3188e1b4467646cf8d9e2b22369c5911ae2314c368c4430bd22ad2367cadb0842) (ReplayFast.packedGroup 6 0x18242b8444d913614bc45d43cd893a337c3a6844c87870f0c00d83cc9a8f34644568d438a5a22ea69fc437047934f6304856a9a5f42b43ce877d1a5d0c1619383049a670214044823c9a5f022c0448d0c9a57192c27f4d298c960b7a692c3b509d1348634485529a3b189c2c3858500b20e141e24d198996139268ac7730df134461dd858a8e331c6438391c09a1b23842e8c5e10ba11d363b9874c9a17192c09984f89a0f15840184d0584fe0d22680c6310bf133fe29588ba99ef33dc1574cfd823e139a67dc5610abe00c267bc6050ca5339e04380890632339a67ac3190cf133c618c87f699df06d40d380ce99db046c2724ceb876a138a674c1e5047d339e42c881b060f0a741834cdf8116022466f4ce5a39a1dfa66fc5590ba5336e13f830b235d3366045847b0e893356046924a999f005c0f84ccd9ac243341c1846a998f01540fb4cc18d5a1ce234bc19501d21a5a65cc63103ed109601d83ed07a6109403a4cb78bb211a2659c0bb017217d2656c0e31957013c8234ca9829204e2652c4e50795327e06a8041088e026a64ec19106c606f264bc193037932562b3862c99270e341c5862c9923022413591d8991f09e41ae8c809917322c646c37306d619e2645c17b207a0a5414b80cd015212ea642c48507c9305e26584e284ab095460b4c8384f2039c1b1828c990303ac14a4c7f88020f9263cc067033a033a1b4c3690cf131d601a83f7088e31ce03a8c71a16e0262635c19f0271319e0718c2d809630b262bc34906960c6c62b46f180ce1bc2632c0eb0971317e1b18c5d84f2470a62dc26d229931661b2867898af0a848364c5386ba09e414a4c518676033a622c1a1188931362658712988f0de41e842d985b20b4c3164c45850e4152620c29d060130fe223809898730ab425bd09b0e4a0d42008d17720c6004212cc485096d095e12c82570cf130de01783c69867136c0884c31a0ea07c2616c155221103460688010985300840f84c27a0ba07e2611cc23027a050c7724c239d06050475a4c218d261c0a60fc04d2211306e1bc83d2982f117c0554c15833a304e07b813884bf060c07a917684b7097c33b825a981f0e0420083c8981b0ec42ea907f0b0930262c081f297e30e041e44b27870e0e143164b1b80a2096423080aa95fb0a1c1a54ab581c205440259108956710242184a8f8c960b92171c64b05b90b6e16d861f05c52a268a383d28deb03d409643358dea47cc19a469f8c721a7a53ec06b20c101be23b806e89ef13dc27c4a1f8112320a4d6c0d71acd1ebe29b90da8f57018c8c147a9810a449a3d3c06b21611e8603590ae8f3318bc83547978cca41ca3cac08524d91e3602a81f08f070fec833407580ba01d204dc08501350276042809c843f022410f4161810e05821e9c06307a5025e04280968853022c21443d180c60f421ebc06307ad0f5603183d484030184100412d80be04b2094c05f025104ae02f812a884f022c213442b811610aa04cc0850131088e04482228f0318bc82b416b80ce05aa3bbc7a10eed1c463d087108dd31e84374476d8f421db237dc7ab0df51a3e3cc868e8d8f1e6436347458f4e485a396c7a70e891cae396872a8e3b1cb438e470b8e5a1c2a380c72d0e011bb639686ec8ef71e343c047798f1a1de23a1c78d0e851dbe3c6876e8d271ebc34947738f5e1dea3b3c7af0ee51c8639087668eab1c843aa47358e421cd23aec7830eb91a363d4868c8e631ea4398460d8f2e18323c8c7950c191a4e3c8860c80231a4c008468f8d1e0042346c68d0021269e07a805f221922e606c8049221121360348c5c908701948cf483d8c82429241dc643215120be048907a9057024483e46638c5e198a413c0e5204d1e7e074904a8157023405545878c62161a104c069041110d604984348873024c21c420d80d20832105c0690415083e034820e846b024411a422d812208b2117c091045d08c604882308ecb024480d4233812208ca187c665061d196e317865a89cb18cc27243e580d60f9209cc067027101ee032807a8103019404045858c6216122c6c6310b19162631885888b1718c42c544e98c6613a2271c63309c5139e31984e680fb019403e465d8c5e1972330c62f0cc1197e317865e862b199418a43118cca0c42186c6650619049604881248ec7002c8bc4747829247923a0c0e5209d1cee0058c388e6f002c618471f801630b2387c00b184d1bfe0058c228de7002c60b46e38016305236dc00b18251b4e0058c0c8d9f002c6074691801630822fcc5d50cf117ae0338049233d16ae0338191029a04e224bc19100ce051487344818e1210de3c686fe8847117c81e43dd80ce06440a5848086ef1a2418e853a869b02e42fb432f80920364032911a85ff427436d421d81d212e20d4d0f300f10666026907082d7012c197415f899201e4332827906ba317c1a44079835234fc03c81a91a6d01e60af90d50352063c0ad86250c320b7c0cc807923a61994047816b003e00ac1048285086d01e60af815b0c4a186486a81a905be066433380790cd60dd40b786690c460ddc1ee8467205e13e20d4c07902be023c332818f02d6007c00b917102c501e603c806902be435404786250c3219940c7816b0056317416f836d0f3d049e13180dd81ba0a5203cc15f011e19940c7816b005601e4092c665143d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d425e5127a212006410440058d4e1cf41f883d1000a01d2891c6270c56076a890c2a1223f0c64187511b86f20fac1e8511789c60482886c04901b201ea881c46f087e109c1cf91018e661d2287ed05f07c943ee24983e4869b02ec1a650f9870610d287bd0a7041143ce18d86788deb060c37a439189a20e4431650f184d20802877c05708360f1a876c0d900f943ae1e080550b15404e2a98cd9202533a618b8ce8a1cf01a41058027019d437e3ce876b0ad5437633283170cf141a6265864b0c59354634490688eb3012c03f460b8c8a170c32d460787361d6426f86070c1615c482a82ae8eb31d5c3ac876f0e16354286dc609056143462ac856aa19f192c27c42b3a19e1dbc2b686030c120acc32850cf8e121e8c15886050ca1432e3c38600a103157484050c18c9613d269ec7070eda34f41574d538bc215646a985cca16f177c2ad85cca1630c842ec80a904c10ee61d383b9006142be1948352a1533cc47a385cb1ea1428e3b68788a13f07fc7a7509d8d0e1e0246cc55d07be16ca452c6870cb9214e38382ac906720cc45281b710a522962958850906706dc41988a511b214ac46350818b721612452c80f21022294454852d116922964079081114942360f38572a1031a1c41d4835893a17ea419c833106941f6807867e906b06dc41a8639036e0c7c046808f02fe042c40a9167238120ce41981af011a023c18f817f021614ac3e5881320fa4092452c5310a56229283ec79d2136470283dc2af20e71c2c3d28652a0d718c42eb8678a0c30234048826104b6175c43a50578ada41563b787089e130234047817e8d7b191c35e4f0783ca0a6c8b44eff865a4042407c80f20ad398611c8e609d871e7484d91b299e307940f38818916f4734328480f868602fc0498015004e18bc3438209063e0db41af81b700f241ac45b880519e207c43ee8ec303ce2064411821b0cf2205406080b30122175440784bb093e3d9a761c0911d8533c61af836d063e024477f8cf0916f024c18f835f00f206dc1b686870c5e0234047867902fe042c45b8eff0fda14ac3f84eff802a009c82a85d703ed22de14d8015004e08dc0f882af0e121dbc78488b69d87418476182fd1e1d3b0e7838ec305763bfa784c093012214ac42981e520c2234c291821b1e1122de45a81e50a66224c2ea88b7118241c62ac856ca0cf02340128015011e419a835c8331069419e090817e906714ac4195061811e3bb282bc1af05e94156046809106da096a828c015209f009c0f8504b852a096a823c69b0bf540de3bd871a9edf09847b6c0bf01660a5277cc55d0c5921d600a802703ed212e84087b28d3b0b0434e87a4907f12f42334831806a01d485b87948687212c01280bd0272048c0a6883f1062009405e8139017e06bc1a14831835e20c2435c08d011e19dc81b48319df2422c418887510ce140c0d8886a9063422c4188503036220d277cc091011e3be47b782fd1f5121d631c829f064a423241fc025017a04e40a6884b017e411c3388321063e0d0c0489031107e21d43ff83251eda086c4765047811a023c81bc49702fd212e01280bd0272422c42581b10a62214a818c6430cbd40b605f80b3052140ae32186870cbd409e13e81d10415407613b8ee4a037014c0554f798266132c27184f909f6124463f4f7583ae07643164ee98c5a07648364ee58392082a63fc38118fd3b06073836d05193ad606b8f16825705040954e858c7619fa741c0e70326033a22ac4550cf139ee1b6828e9b3f039c6cdc195019d366613a82909b27121425c4d8f9eea09d47c64d8d9ef209d47ce4d8981c2307a6c3c04d00f5361684f879a9b0715cc6c0d0170ca10e3626884ef071a18b26bcc3d9006133660338cd89ae315642b84d679ace0bda6b7c5fd1adb1a6c3d14d678c86064c6b34c23984635b409e81431dd2172c7684d6d9ada050473d85cb1d0935b674a85cb1d8135a672181411c55359e0de86851ab9358e3428d5f8c863576177865e99b301ac27e442b806a110c04c415d8a4e109a007c0550241002623d85cb04da035422180990d561bbc3968429085600240078cd902ba088a6acc6ad013130ce0228c329aaf0a0c10446c587f2136c36280749aab09e41a546c58d8a04426a3c0590061350e2b186490c5934be06680bb0416006403e438989160e22686c5cf052f0c8c10c830c851f0a5c05c828e99ff1c1c3934cf184ba0984262816f04ae1b3c37982fd0d2133a619b82a10619339e19690a291cb125482048e18bca17f246dc5e5119b128425f48bb8aae15b2456c59511371d9c3b448878d0e19e242cc5e10cfd0f361e688db1176022c04488e10ba215643bf876d0ad614b41ca8d5690371a143c043cd99fe233469788e50d0a0f342de87808fef138c3138584889b09fc1a543cd9a5e23941e6868508990e261c483e4889b33fc46643cd879a21643fb43cd9036113469788e50c5e0f3446d85d70cf2350c31184e311590f36443881b1a5e2394317808b010a339c33c85d9113623841cc83cc99cf113444386231aaa138c1cd88ac90b3022c0428089047a1be43b98d0c9037351c08580850112206c42c87090e0610dc8b78ce719d21fda42cd1c1056a21640f28cf09aaf305c456444d889a350c45683bb11b60e546aac8e10ab2337c6a9c56b0eda1dfa6a8c2b10e9b) (ReplayFast.packedGroup 6 0x440a730ce611e1d01be06b806e993b039c64e512784ee449a834c63320d130fe06a8c3ea0b703ac6c94e8384f23a0a63ac0d518e9287e1358a1e8f5f048c3d747ab84da1eaa3d4c0350f51074e0e99188997709ec82146d981c61b62658c329211d32be0d08afc84ab037c12a479581a61e52651c00b20b53286043808b196241bc65780891946474c650925d1976188430c91caa3d31a1481850ed809243b28f2c2ed20551d9613e8764a3c3033421a51df810e022418351d9892a0a0406751d79e2a08446f951cb8b2216d41e651c783d608fa8e2c7f90bae23728dfc5b70cb546f60e48208a36b0a8416e51b183d215b2410c5e10bf5205e41085e1102e1f6c0458085011246be11e86f90ee6174240bc5d7102e208466f91a98efa1e1c2fe51a183ce22ea8cfc277041d462e015801703ed4626163820ca30707241064c85992632128bfc6011ada19528a8c62b05c1359e1af8d66a25706842a150f1838a43c287dcfbd1f96172c7b84b998bca17845cc50df8c9215742d74db581c60a52617d06d04861e5a3c1cc2f1c421e0c7124c2f985e36d2862c5732133428c2fe4ffd8c5a2c9c7f9c5650061369631a8da49e6b167487d482f83a220ba58dcb1b1e693fbe07f918c9fcf006c1c19116995303dc1648ca88be3191c2d745ef8bde03342f84fdd8bca19fc3d987110eee0afc3048594915b155c45d85e511593c9e13b820a8ea70fd4223804101aa11c41bc911b0e7245243988753073e14142524ec1809e103c03d4eaf8c6e155c86f86509ba746843284da5a13219f2614c10b1a3101160228dd307e20fcc8d78da518523e726e9c0451ba60fbc8d78da500ca03148218df49ba7369403280c5208637da6e6c61d0c560b926d2cda51e4d36c607791769857062c8bb4045808a01ac61583e71b6246a48954c2b808a01ac6148c2b1f2a01ac0348f35042245fc7894dc79a320f12615c04500d630ac6d2d1a9230530ae61583fb07f23f62615cfdb07ee3fb2614c36d227130960bd867896370844789436f802630a2022c06b00ca30ac7008e19008a1354035806509b638341f38eaf00d60194612870f06de37c2022c06500d6019c6e3813f1d823694022816f1b990116032806b00ce371c09f80ef030645dc36690e31d8236940888045008638346e980b5163601940358c250e1e03140bd867906e243146f84ec1807a019403580671b8e03bc06281110d861b1c88e86af22ee02b404b82371d8237c27d9c62709cd3e4e6b685fa9f1f15742c24f798f461952390c53d0e421b521b7d13906d30dbc1b445938bca164a7acc06b00ce189c30d84fe9eaf17941948e84985730ac29b8cd89e4f01ac8d88db19b620fcc6dbc3f11f8136c67da8d7387f63eca617c3f307e23ffa615cdb1228e30ac6b98179185d362e0f58d77856a359682a8572985f0f9c1f683f31aca30bc6c58d769acb462c6b24d8b87e60fb400583e70cf23d5c2a68fe69aef0fcc1f683f100160f9c7ff8d8b1fc619e42be919f1d5d35ce6d89147185630bc03580211aee36d46db8d7307f20fec7ec918904223c9a6b9c06b1b6a002c1f38fb51fda35cc1fb91b51fb535de8a38db1185615346bb4f57818e02d47ab4e1b8c963de26bbcc2f00160f9c06380b500d63fcc6bb83f907f63f747f781791eb130be062806b0d1230bc70d854b19023e4a70dc06b22723e3c1fd8f90985f1a2406283f107e630bc2a591391f3930be8a88ffc9857451c6d883e700d6019466c8347235e46c46158e191c2e386c1fa8e0d0a9e01940358c25236930ae8d8806519b20d1c1f38c2b185e387c71283e91c26153c8da4c2ba362019466c834707ce0fbc1f58e211c22153c6154d859b0a42b2615c065185646d60a9914502f219e42be919ea36301ac0328e011c0a0fbc70151afa28e46a62a68cd8868f01ac0338346a2cf459c842519fa2aa36ec2df518b8046004c319863107913d6633c8f5788b612e275ed07323813abe0118013079217541e24eada3163d6a6efc3e70b9136de03580691eb2377c7ab4db59fe20fec7fa4db19b6a01ac0328db11b6e3aac1fd8eac9b6f01ac6da8eaf0a9a460a6dacdb507e63afc6da83e71b6e44ac1f683f11d523af48bf8e8a9d7b01a41088e909b6f36d41f983f11d7a153475b4db580ca36dc8cf83e7225636d28cfc065233d4686349879aa33f15346dacdb507de36ca8cec55d0b0d464e313861b09f546462e485c70aba162a8c7c5570ad5462e1088f28a313160466351558c8e45528c3d09b056946161088e8aa3070f9c895517f8b0244b28bec6350cf945ee2ec80a908d5109e1bf8426a2f3131c3ce517583d615ca8b9c6a121fe0f42660ccc10131229632282e9114930e614d8c38a2e31c941ab442586f210926efc06b00d201941f783fb1bbd45ae035806709f5308661082aca2d308446fb51659176458e82a82aca2c30c8c172515f82863a228adcdbf027e36aa6ddc64322a9369e034806700ca369c6dd81431cf1369e0348065028204fc6d3515580d6019c8a9c4cb09f545466408fa0a29f1cc41cf513da27a1f028a3ccd9018e030c2a15145803e004c0904cf58cca33d28a1c5e50cf94506194908f227f0d4439587b6a27b07fc3e95139818a02d414a513784223c3289ac5d70b1944ce0358069226315742d9512d802600840fb512b818e)) (q (ReplayFast.packedGroup 6 0x8ba9aec5330a56291a9adc30f062202449a85359811e02441885357816602f40de535586364d44018935382d24baa9a8c2a7055200c29a7c56103b54d362508600a68b05fc06d81bca67b14cc2958aaca4eb49d4234527784ea08ba81cd32b13d13e4e2f0917c912349dc4489039182e4d1499e92ff25ee0ed47c9533da67a49dc4489039182e4d1499792f6a68b0f041d684cb0c86451c2728119245200c482f80bd0a8548a63188665054e15843165039a0f2313481c4895989a12f2448cc17112a4d14295853307762ecc448889324514d1660b83b50776225497f8f938a5614cc9a28b6f0bc212847c990949d0b156c2f48d0d1d094d2e845894ea6931444286908b12b14d1e2db8660a68b1444845895ea66b192c8da50d98842436244ad33d112a22d445985e1182e0eec1da8bab1706127499a922917d14d0e89f867ea08f1e8c24e9046912b305c99e932f077614bc97b8895112e48a29a0c1e5055948a61e083b5075a18c433284cb2452346408c93410c8600c4153862ca68315842ae90fca2f316148bc858ca67f17843ce879b0efa403c2e8851d22f94cf65f38c170776260a99dc5e50bf54ce6856879b201e147495653378aba4b8a91dc5d524754cd67c990aca66718c42ea90f2a6632f1c2978ba0a4ef49249829276a65f1784996cd6f21592abe562852f155d4cae29789d6a6531c9c1ab5327a4461bf2992c5e10b9a180c33f435586361bf4393823b04320c341918354a4ef10e4017801b24ed4c8e0f5930309ba0aca990c1e5251d4c265e6930917b94c7e98d931d8a6214ac5e6531ba5662f5298cc66500620a9c7fe53178d0e437298ac9f717f24c4e0f593118c6a131a987c3bb09c54c362958bf4a6170e0c21c53098a72450a914c4cb24514c1e0f58c38a60b0eec60b44c7a15a40643ce8609098d4c0e0f58d8322ea4c063029162a443488497fc5330a562ec2910cbe7130714bc5dc474d93ee2fe40f5874d09ca1c4c08d8b910a26260a3a6d2210ca6042c3ce84e70ed6426c1ca874ca5fb046c27452219802488453552e38cca4b8a97dc5330a562eb297cc1eb25a94bde97b852f0a562eea97bcbe90a662eca97acacd06522d6a979c6490aca18b2978cbef0a562fea977ca4925db14bc52e52e58c4e187497252eba0da0c3c13f822ea5d3297c2958a66967f4ba459f852f16a54ba6295853316794b9e5da852f17c54b9610285b4a5c70a8483442b18e0e1db415892d10ae14b8627192df872a360296ed0170c9d4b6e02b83c6916f22dc85b52d98216421296bc39502164b5694e8d70a5a7191c7fe52d1872a042c2735057a0ae0ad2967c2a106820c32966c6491ff94b2e02c805509cd4b265e5852f17494b1e31786650542191431652c58e0e4a3a905d20b045d4b0e55c852b15754b064ee852b13bd4afe0f2823a8d331a6432852bd83d2330a95dc1eb25730ca461c4d819b02434286cd0b721b24ab295bc52d0a6a2eb295ac52d0a6a291a905c56124151d363a682aca56714b42988be6a55f01641e452ad8bd218ec33e52ab83ce4062954c52d0a622972953c52d0a6a14c45d5512781c6449a952c5090c0d4a8e1508ce9066e1914174882f05b94a7e32282e905b91d9e3b3879a9a0f16342c383bf1a0d4a7682a82b4a53744fc92651798c521e5a77cc64b1df1402e0f5917920154a6667f82b4a52f0a5c33f52958bd229da949c64707be13d2948c1eb251f0a6c156528d862e0a8419b830ea427484c2da528b808a20b2944c4990aa54a1e0f488baa50b120c21a52838cca0a846a1528186522ae28bcc29b22f149fe2ae927d8c8e18b293dc44f0906138c26690cca4f3120c25e5221a442194a93bc0932012138c2728383023200c293ad0cd090611aa938d27124e72e342898980a4e314342888954a4df032c1a5526d805a4332935c3bd19f9499e18e8886911701144454863808a218a900c329240149960228888a32346442c6526384ea08d2930c02b005a08d406690cca48703240659242860f056c183525f805a006c090525d8a562d2292dc323057d49561d8917a895f12bc0675253821a0aba924c0232491494631786850cf1493e09984fca49b18f4194867ea497042c0ad817ea493031c86652478c8e16d26e9c55b0c6e374a843d087188149160ec81cb0b0d490e11a802f219949068a191f9a3f21eca91fc5030a0e2e4291ec6270c3613d291dc3b1210128461948a10a47303a425e5237824613f245bc635116e1dfa91ac52b14c90e461c890cc9f1f16dc7c752338efa48c63c385faa45f12842fd51438c76450a915c559236148a632184f4a44f19042d752258bca2f72911c707056948868c3879ca43f00c4154921d89a618b290dc5e9217d486667f8356a42f1564110509f94ea427c5085215803607da909c60f0cf148461458264910f18bc443520f819206f2906c307210e46ca905c1cb0b1548262568552a40f178485f5205876611aa901c70b055d1dee3bd87b50cfd480634c900aa3fb0efc8fdc1ef0b1547e68e690aca39718f419491caa3ef179474251f5877e11aa405c045101547ce13a8294a3df191c2e34ce599ca174243dc04510f547b60e8827d0469474e20285b50b81472e0ff8fdca31314042818a42a1e719948794ce78c7a339a648c1851921164e31d8592800b035c002510386f6) (q (ReplayFast.packedGroup 6 0x41c29d5c6e10c014ea6300931ba6360d429d3d0a30c014e9624c8464a7472fb44f785730eda0d529d0c55b0c7e177c9cfc1ff0b2912be00c802b0241129e25384aea73b0e5460b5399a11624629cbc0e101014e560f4829b22c94e1e0f389ba98df31bc27c50f7850a43da9bcc58500b207c299cc5e11f8d4c962878b80a6371a6c39453098a1228ea8fac0e9037a032c25d51db8bca4cb21c9c4d107b20e4a448c5fd0f0e22443c25179891a3582899c4d10c5942ae2418d60a0eb127c8bf4fa5a67222da61cc41f072a118a459d0e30e7122463be900f1d090d861b088910f2f4c2426fc5310a56294a1b0c3610f2e137a454d2a70eaf014c0bf44df9166224426f8757115246da5e9c3b90b092bf62f0924c89bf137c45985ef0bc20a3c7d344df89be224498e48a986c21904899855d063617549b8923b1152161c2c2883f02ce0eac9aa91db03922bf42d8475786c21904899855d11220c6c15092c726d62f4c3ab8169187130c641782cb06192f4e18d82a126d644cc2ae85d526e2161c2c283ab26aa476c0e4834117a522ce45991f4889b41b4226830e91670d849998659116616dc2f78c309a3b18042fe84a1173134362f085fc98630a3c2f08f829167137c44888b30a6614c45d348b389be22441b085b72666196429885ef051e2f74453c5e51f05137e1b084df0f2f1a1c99991f489bf137c8fa4757854234343cb44df86c2137c68e8757114d22a62ea831b22f20ec41df883f20e91d5e2969333116a4dc445990750bc21d5a453cd1d09be224445388a90bc20d8418d889126e241d42db9387051e30c42f78f1e9a3b224498d44df86c2224426f8687266646da26fc89109be46da61ccc391a1b19bc3c04c398b6e15747c785871a3a0ee41ef81c90b65137e1b0831b0baa4dc4999808f1a1a14b495988b316a6178485587570b0a161c1d581dd26f2137c9a8830d158a0c8c61c44df811e4dc445990ab0baa4ccc3ab858507622e0c32284df0cc20bac28489768eaf16dc32c828f0bde3e0a26fc08f26e222cc8558fa509be1e2c3ab44df8c8a0a8445993710baa023c96384c10b0a161c1ca83ab09be4d5408681c912ee0bac8504fa58b6e0a3c2f78fa49a1b0c6c4488bd5169217842fe8785201e493496182a1264a1a0e3c387850efa403c33e86830c063432992c2a111222f5418d85e1178e14742fe82978f0e1e143be900f0ba20a5c99253938a6214cc522539194aa14d4524538d8bc218f433e53898bc247e68fc917ca70b123421a53318aba4cc29c0c5f126ef0a14104533b87be106a93bc1cb24ed4cd62ae8588a6630f7c2f85309a7262952953c17f01b602aa547c133151d0cde19b9334a52b006401783c486c30d848fac891236f4a9c99885330a562e7a3cbd38d0f2e161a77cc6311df146265b6853316f542ae2b0855f26a941d618d938d0baa16142c383ab20ea4d5284fd0ab13093d6628185070a16254a4e3c52d0a622b12466d06f09e9194e2ea80a523e90d9631e867e86c3175418d8361271a4dc4618858b26664e441d5836727090d869c885d526e2271c0478f590b0a0eac9bc8ce90762161c99988910636476c863832306720d841b28bd30bde194c84f88cd252a3e9a466d18926764e62329c5d527224dc47ac89c7011e16141d5937919d2161c18d91db218e0ce45e983b11122194c9c588cc8ca717549c893711eb2271c047858507564de467485870636476c863833906460ec49cb858703ba22443298bd38c8e46da329c63517a64c243d887b321364734156865305364e02984c85926114dc62ea801b014a0efc93a533ba12a1e8c34d852d14ba28e453084a1267523365ef8bd7179e2f845c0863b0bd214e446649c7a72a3d649ce83b11122171c4e391892552294c52c8a5b14aa48fe2f085391b49271e44889c7236b4e2c9c150ab8a0a14245c949c79eb20c6c04783ab26ee4e44323816926e218ac186935f04320ec49998891236a271c997923e938f42ac4e390ad0f3a1bec84d93890a1a4a3c54f50ab8c56191c17290ab09da16d42ee90ad0f3a1e6c37d900f271245f4288853912d546d68da932f256546d68da86550f3a426c961829b270e0ab29c4c9df271208ea4e3d3890a1a271a8dac37123694e762ea831b0b16476e8ed81f1054e0c327eec63d1fb94e6e56a850115514e6652c920714b54e5e9cc9397247d4e6690392b2a72f178480849c783ca271a7acc16902ce023c2b0855f20be3d649aa5395a6660d9c9c853938a5a29729c8c68b26654e3e24b9034a71b18a42b092ea97a740445e985e917a94e2e298852d17d14e260f289dea70f0794960538586360c3c188801d054e4d7a9c1d36f17ad46268c48a4314da140452d5189a70646242868a36a70728ec2838a54a703143454f537f9576141c551537d86a61c9484d928f159a14ac56a537b8a6214b45a94985930a256c2808974907f023404980b3018220fa3e2c0450f890076047801d26b54de6922935ea6ef01a44179375a6a20c329b9c02103b608ac06753718c6248a498c905f00d201ac06285f50b694dbe2958bcea6bf4d7c9aa536d811e02f405f834b26b54dae047802725d54da624f84a114694d9e9ae92eea6cb156c2ef85cea6c714ac51c5361893e17ea823ca4914d628ec2f09047212947be8f7862c9eb3150c7ac535f818a) (ReplayFast.packedGroup 6 0x29ac26f8c0106c24c52110d32f09be14841108a6d0ae227e415082b08e9b0ea427145718ae24a947bc45719ef2148411082a1132e1d34506452184420aa4153862b09be14842b8885309ca138c08d811f11d24d2428883a50faa1f5c9a848e991da23a44c480310a1e0e945ce48538a4208841508853132614ac4facacb201627ba4c9c52109be4c32429c5210fdf14ac5314571a63a148629092a50ae1148611082a10ae21484845852b26ba282c4888c4d204a28e43d185e10d3648ba290c5710a42140c97c89928a4315c4290923f13291d3631c8d708ae31d3411082a109be15c40f5852b27622b323a6c4df246915c629589f085632b5431e81eb17d2156414d85710562146c9c645718ab23082110c22125de214c26f83610ae22f9c60084cb0a5e2ee431a874c8ae315c411092ef10a618cc18d936b0cca132c8458635203227a43f788fb26020a6c4d1852f13ae49ac7d288c313e94c0626592ff1396313499552ff8a263604968907aa03315c42ac92ef11ab07ac80c93010ad915c6977885309be27e40f588d5044218cc45e831b26d61994265857125ee1dfc3d9926b1d0a2ffc7f9c6470c5a27de2b18ff290d71784435867c84434bbc429822113ee07ac9888f78844315647bc92ef0c6a0882977c85314d6214c4cb92ef25f318d46b852ef90a6137c53648538a56214a966d08b12014aae10c877d264d35c62ac92aa90a7214c6b8908b09964b3497785111a32138c47c897d02160e5497c52efa59a214c977931313dd4bbe96688530ab207a496bc9770ad94b366b8908b10a6265453189110a2214826b8d31d10a635c4952c635242d14860f385209ae3298c2ac89950c6a4aaa461cd4325e64d52263c1eb098d214e29588528ae31db438382b5055a042c304857109cd214e7bc863309be199446184cb14ca27c45fa81eb27622b34674864b1eea34644f881eb0c660c6c9b586650216047c15a935f0e12350c3b7885291873de431984df117a0c6c9b5866525ae132c53289f117ea230c0f592a50216139c1ca8d710ed2403c3b98e8525ee2fcc93592cca54b132c95242b18f621ecc1588792a5af137c53289f116b64bd40f5937ca54b138c1ca92d4984f01646134f7989be4e2c7bc52a38bc2173a862c6fb0e4941f6268856324f9405e2688d429ef3137c9c14bfd8c5217c25e3ca7916d64c1c56f49838e5a1aaa4bbc76f1ef11486290865490a746845f948118c9e148680b907089bf148426f836110a625dc4088bd092ef148426f836111a5214e29084df06c2214c97348d38a5a2f8a429c4df06c214845fc88cb119218bc18d866517c6214c56782a1117a17842968bd109964b8c60b926b070e4b349aa8bf703b218ec18685fd0646233e83e878490a7148426f836116ba2fe43f8c3290bc24a6a381c073042d148626f852117ce260c26f852113ee29ac0f588cf11a618bc9598bd50c86132c60b8d1924d60e541d4811926322ff42f290c48a43148426f91b720724b5c97745218ab2137c3f892a3102214844cb89e91346277c31e829b09861a4c3b491b08a434794343855912ee2f1c0f5852d2586178431e829b10a60ab43bf87030b9a14843494bc78a5a29524bbca5d158a25dc0f5829b0f0245942dd8be492ef29744bb8b83178e07ac69ec10d25491fc632184df0c5e4bfc4cb87ef13d21fc42f0852d13be132c60b926b09ca0e541d4810b02324c644fa8d3d1aa618ec3d9851d0cf94bfe321855909be18bc1b092ff2116132c60b8dbb189a4d5c93584e5072a0ea408c93b302e64c640b385e118de04e4305866f21a21da43b587730f0e17342fd841f0932119a97fd2ff0a5a178452a81eb1a394bfe52e81eb258b178468e52c193d214b44ef4d1da13241c2610c29b184122f618d802b26a521ae2ac87b10f6a1dac37d877d0d3635c412085cd274a17fa26fc4df06c234749dd8811a5461a1c31783611b76437443585da89bf3474951868706c2137c408852b263a4bfc45e886a902320440f49298902314ac298868725864b04408829b03d61e242f09165245e2f2c41e93b6a4a70a6c929481193ba4b1455c44df86c2347495186870a564d7426f881110d50ac626082b0a58b07ac962486b8c5e43cc3218c4d0996305c935865b1a320ea42e18119263202f44358c6ea2bb178433e915d20e134761b08d1d25f614ac68e853325fe4d748db89d525af07ac94c4d1d9a3a0d849d7852b17da17841ab87290d364eec2ff8c4d09422e1294ccc1725ae346268ec52b1a3a26544f785e1253214c44ee5299989a305c68c89c9072a042c9178d3d0f11347668e908b0a62294c5e685e10bfa4ee43c34d1da78a4d5c2988d1d14c62f340f58d1906ae042c94c4d1d8c8618bc9e38c4d0996305c68c81191b76047c1ca83a926324f0c68e53c794a60d5c9dc8724a78b14ac5ac85e1278a14c45a353c5989a305c5988395245e4f0e85190d0a767190c317831b0996305c6dd811f27663ba22b8c3950ae14e9604a8395083e4e929e0c531258132c66589089a1124a3a3bdc77b264f15642e7423f83d64c9c11f47018e0241c2774c6651dd24baa9dfc2eb0cbd4ef60f59175047e1c063808770a77714c42958bc8a7731dac0f5907126394ede298852b16f14ed693593b387524d429d8d28f20aa41c29d7c52b16a94eb60f59163a2c6)))) (q (q (ReplayFast.packedGroup 6 0x402e285850312a53e960ca934495372bbc1968a9a930b427c4c2932517ad3de61dc8f218c96134c152862c9deb4024018811909c93ba632590a09dc702a42334ec3a18237ae325862b05b935c69cd8ac29abb3b8c09e8e0a98a33ccc89b8dea98430aac5934bdd80ae04825e3cae3065a2a425dfc329064e2a2a566c1371a5525de07d80fd0c5925ce05d80cb037923a62db86410b65230e8d98327210d15c676190ac89af422492644c785fa3bd2211c06701860d2416d43398672314214bc0130046019403583cb0829076611081b7052e0764319831b1dd1076621188c303b2108c26b84c711d23e92263c635098e296226bc297084625cc4bb82a103b2135c296857092ef14b45ac49738c9608845f08a59169e1a1432f81eb05d625cc0f9828f12ee20f45bf8acb80e6085c374932892ef17bc5ee85e51e3d23a626b930291ab4c4c51344238846076426b88c9a1a21dac3c38d0c88470a5c15084228c1b07ac82b442f88ce33342179058852f076411082970c1a1c4c46a88c9139e144c96648d583b20a5c30682210e26232431a84c71482144c9cc48c98c6a21ae26592e08c1b0a5c0ec860d10d6230e80b89e490d7230c2f089b910d6267a306c29703b208840d8860c90d70ca480847df8f621dac868460d8c1a230c3ef886b121e144c51b486b8ab22352306c60d0c6a142c26389188fbf088425687df118621aa3efc31b0c56187c1548c6b177e01ac83783d926a202943ef48c38c6a22f626b8d8090d722f4110831b034e113409c816f118614dc2a788c9141207ac31a886a9193232461048c38aa613f4337906f08cd0d062968946852f2b2c5e3831b06823574805829715991fee22886788fcf191c2d847df876611923decd650559076628d81d8854f116c60b41d983b2230c6b8862b09c6139408d90a50c9a0a8417982a7023e07e479081eb12ee0a8414c862b075e1ef43f288e88f7b1f7c3de87e70ff618e497f4c6b89f631ac27a49d996ea14bc5c44977821625dc15981eb13b214bc4f74d71918607648528d7109d20e5432a879d0ed607a42b94d7183b23de418d86331ae142e69ce90d0a14b230c0ec89771462425684a907ba39a4ca24bbc5590996138c1ca89770ad51c4e1d784ad0e2613a4266907b0cde05dc235507b8aa605dc82c84648fcb01143f245d38432174a461c1d90c660c6c4618ee9854234646b8c4cb0c9605b477448c39186076483d8d190996042c2718395178e429456692d50a5e35c2852ca650a5e294283dcbc70c660c6c3328d5d26d622f468c84cb2116313408f84e305e6222c96985ef2671357618d862b09c61c4c93583a911164db49a848c383b2088434288c30c56187c1508ced1ab9230e0ec8f7904420c6c33292510bb61a143198d19099636ec626811f1186182a7bcc1d91ef240960b68d18a03325fc2978968978f2b7c5b58329178d174e20f85d291870c6c9b586651185402e14b8a64978f2f1c5014f7984420c6c0d3844c9d1b0be41704d7183ce276a4fac5590b9907660ec8d7105423de44fa900b0a5a3a32805c52d14b13de665881d894c714b429a8bb093eb27d45314e8d93ca402c5604d7183b23de46b88e8ca02f14b44f74fa58a5a298a6b8c31b1ae13de66588a5926262792746c52d14c64c8c4f74dd78d3634326b8c5e1217e4254191879d25560c32658c5e11ade4252610c297168d0d560f3823a83b307641aa851b05420d061a08be90a5a2b365ad89f1159a4bd49834be98a5a29921a0c9e717c2296c5618b51179e15641a04bbf802a04847844bb3836e28c21aac221054206dc30f83548c1b2d3c4f28a5925762b021aac6851326197a0ecc1d90962088418d86650bb649420ecc1d906a9181e086860686ab0d5428dc1b704410e463b5923086ab0e4485c83910a3614b41c88a6503d6299411081b112fe0d5408692228a3714b45ad439193ce214c5f0434183d618f49488cb105361c2c28d860c83b308840db8bb315962fa41a0822123d207cc34286430cca0c6c3178553036a069c29f81d9072205bc23283950a5a2efa5f4c22123d207cc17586850c8618bc5f48341844215341a04be984420c6c3328553036a069c29f839103b205b40b78465072a43443b6852d26522fa25fbc1e925892fa69c38a29128e043474641d9a6d60c3c975906d059607649b94bbf8ae22d625d9c42313ca0a3c0f981e71e3123261949141275214dc94444238636232414bc2971a190d0611081a7036a47a40f982eb0d0a0c6c33292510c5e4dac904855319b2182c04083610846116c1a0830f061a05b4115805b202e4d7a565c22123d2264e0d882ee919706c46b348c993ba214e2f0868383ce347214bc5e10d06147414b457193de4e8c0f58a628a430ca494d44df8c821a1485244b1896214b42978ba889632f3c29a8bb286c312c425480ce84430d8426f82210a422fec429857125ce422c626927290a708841b085211192232c26f8bfb0ae2214c31582990542299c567863920f6042c27392e711d318ac9da48538ae218cc11083610a422fe426f8bfb1192232c33288bd17c614bc5da84cb24d63e947f98bf68ae308841b0852111a62f42290c22109be0d84290852b25f627ac97484cb21163134935897903e6172403f8b8503ca01cc6eb452184420d849dd42b18a662efa110c5210442) (ReplayFast.packedGroup 6 0x304462180e1010222e431781b728620be46a48c4f082210246a087531a75310e318863317a207a452a4c1181c202046218cc896f750bc5eb850b0a2614440a1860f0c5e18cc30a8c1d186a0be460881b716f6334420a92bda05e13d2668c6310c5e332e1ef85c0982318bca178143183a0be41b68bd70a1614443188633036e2f4452a81e918212f5e0a192bd283a332c5eb4c11982207cc02c81f7005e072c85883ca999344246c4804f1991332e319862f26dd310e45c8d891886335c208840919a21d4c66552bd8c6218bc31981b728620be426d8c1d14b62f6c6c492bca86318bc0db82f91a9234e460e81b51d812f5e3178633283a2f5aa17d42f0c5e18cc26c8974a85f18cca1784d9121d50bea0586310c6613644b740df88a6037c24184b8a85b19b480980cea83f35ac02c941ea85743fc397542988ae0f2a660c0d5278a110c6605427831236c2a12cd49080234e2a11c0d7270d1a6631c8698a84306048b5860f0c2a1a5c067541f8c6218cc5f8541d8c5e14140868a6c8303183c30a81950301404e29f9012a837246c0f589868687185c33a8342a2d7183c30a916a86874b9c1a154198c920b923f3c7e7248e0f7c2e4541783d215c29cfc63f273d505642d92228e031c0495a54138c664082a08c1e720e1503e1c790cc85a318b42da90a705a150361148312986f006461b42d185060b44104540b83d24c42a04c5d70b0d4e9e24e8600a11342240185379892a4de279ed3a70ae537ee6fd8f3d04223c72775c183030e3baa7cbc47108ea3e5aa03c02f004e008400c831b26e950160e48cc6a807132ca00c64b026613ea8bec53922f944061bd842922020e8206cc04901b14ffe4d881e913194ff6962838300f1342e2658d0aa7f7346402b84e2a7f30cb414f8300a7ef18e432853f5892a4652575c5d50b192a5e575832d152d4fce0e482d71aad4fc614082349adb03a42a94a7383ca079c53949a59ada18024c5c98b141e07944d2498b83d2079c4c548df91be1ffc0f58824a7df417466353ed8d4e1d7428b43d386fe11dc1e953eb806a01d2181c29f060539c623a847f1ce13086017802d18414fa639a86b4a7cf01340fb81f127cb175c2c253e38aba16dc2c353e183a209f410453dfa37a01349eec0b922114f6e025812088931124120513fa27e47da9ecc27b23464102372c3832709017e02f8061058507e602c86e503f14f5e02c81f891f718ac30f84f88ec31d8447d850311ed441e4f389f90a0a240a3b0c5110a16277a29ec53d02c2441c3b053d58bc20e4483850a3893a0e643afc5fb214615aa19ad00909c50bee26984fa838f0bec0e383350ebd48ce91985cc919b416446653d380b23da29e8c6850cb5423e2c88fb6909718f4425908e8d2f1a5c24284f4a25f063c04780e9225d4f3e2ec828ea79b1bdc3a553cb8b4a31fa9e4c18b1b6111f623e911aa78f11c488d53c588ee0dfc1e84c7387f2111463946c5806e1b121adc36706b619e29e1c18b02594efe7a582bb1f514ee618d830ea76f3abc3e74d6d9ada19429dac06900ce4ece314861b05c14ec614e869291d31574035806911d14ebe06380c50bed1e2e3c587b4a74b175c7d9858aa7470b9431584fa915b18ec456400588e200129cdc0a9196d47f62ec91fc9a231754688505b880a416a991c5d7264543a633290e8a733191434293be9aff35fc887938ba0de01e27f3c38f1fcd44a602f91289917037c645515f8422457a8dfc641237d4e1e1fb803b00e94e0e90c91c0a6ff0a2c14480cea6fb015c1e2537984f6367a9b9cea11c0a04f476f536d84ca098c1448234a423090c1ae8310813f027c908536b809e01fa9afc327268511a6046809308d14d7609a84fb24e613e29aac13505c1422682b9088a6a704cc68593498c5634a299cc61f18dd007618d808f012202f405f8c570039036606c80aaa603157c1d6858491034c0459e8535168d1f363e6850d0a221f1a3e6c7cd0a262202995c6290c360b7a8c4d1890a6214d45b84d718c9216ca551caa31ae14ca621c8078a64b3c2408d9356a64715840f68586a63303f40bf5245a48a08d298ad10500f1483e05c920ea61b063c8595307854a42ca981c03102d24d6a899c64b226521fe0f881c91dd121ee43d80450a0621fa5d0c51117414ad610d823a948b4ad4529852f14894c06296852f16753a9e0f28ea696032c0458b852f16052c062958533160149ae265926aa43b191c90e52ff832642840de52e7811e02448364f63864e3a9a730ce611ec53da604992e69ccb3da473282391e314bee05980bf05192a3e16e8a8f05f14be613a8230a5eb01642c24c3f808230fa977c1cb04654ba631481cd26f1065e0cb80ff0271333e0158ccea5cf0e0c01852e18872157c1c1858aa5ab140c49952d384fe08d2966c5cb043d43a6017802b216643a406592c5a19a01e295dc38f08692a8e9bf850d15454aae141820aa4e712441f2523f85ca0bc2753c35119fe46ca551ca9f1546140c5544d5d9aba3a9a461c21b11852efe32490570c592a6e5df8a9aa46b0c9c53d5231806e01d2906c1e52419488e0f28212a26f07948d950bf96a20c9c58a50a5834213f2850c0b9016e0d2284fc2c909f54226325921ca0af0a8c82b442380d203142115087a1160be282bc2a50061405e142820aa017402c4a8851116f5)) (q (ReplayFast.packedGroup 6 0x439c88f8e3d029e368421688e51c89447e13b81d1223d4b96853820aa4fb013c8844d2f80fa34bc93e52cd9c6a38bc13a9432a4d30a4411b923e983711c41f48c1a83a349a42498e4703a250d2934c0e7214a439a67fc38119fd1a060758680a23f12147204e2d820a041c2d64a89991e38da2d6c5a90b5a18b2096c12d20ca4f1218ad11f105e0c523d5c18d0f560b3471c46c180d60f9c2a494370316061c0c68e2b1c5a38e40478a89270e1aa43aa86c109163a0c71a4a8982762a223a7c05d0a9211cca1b87450e9e26b43608dbd887a10ca0e8cc3d187636f47228e430a9239240e88e33005e006493483e527960f9c71d906f0ea311d424c8e3f283e1b042e5837b0ea149a672480bb07b649a403e8da0a4d30fec5cc52118b82391a8cdc2a325ca4bca88dc0611c66022435087451c6e3fbe71c81891c56061471680ff214a1eac1648c5d82e20c3485946c1a86e126471f941f08de1292340c27b233510b6216818d1c723fbc62e442d87e250dc23f806304da022434086c120c6478c934842d0b2238c48cf82b7223638ac90893c2885b0224136847f00c650dc216526980c650dc36091e324d148fe13692cc91cb163c4728e3104ee467c14a8291063a48fc2eb85c105d238da472c58f0b222394724543781ae50da623c3e9188d50ee7ba8234a873113c25c5437829e3682a1ac5a50415429605b80c91c6a0a5471b836d1c6906760ce90a487ab1b548f183d4a867090c14852698b1e49a288dc277203a083c88d8e2ea01711bc1bd8428829f391c8058e3d029e4394724500b8812402a872ce37197638d2805c0e12015080610090e50de9371e0278dc6a86310242d28d2f07c950be03280e3019d503e044826b2299446e1088e37059e38c26a3cb271a8d3fbe1ae8e36829f17740a78e2b1c6a3fbc6568e3b08fe390c88d873f0d2a0664717942f04ee503aa17ce3104e216440e082011c6e0aec1b68c5d1c7150a62088080829f392407081911c6a210c00a814f284b0334a07d1c3220f0db471b414f80ca4ac46ba8e31029e38ca805c0811fdf055c71b4f5988fe0f5279ac48d281d39c6201916a95133fbc71b48cba2920f523d5c14d1c6a065c71681851c72039c4658c9c829f391c0a783e7195a38ec20484111c7a39c42c8837915121eaa0a7c0e3029e02023d5c7ab056e0f720a7c14f1c6d33fe2008f3495d30d4467f9340930b261470983f11fc526161f483ed1c3d25b64c2900b1eb2144c286896c952f142c2888bd0950b2a1454a832d15d12a16194832715092a1e54b8329064e2a1a6dec4eb09de429a6d4cda9027e36f2725cec50472392a3b0c761220d508609b90cea83f507c75984451c81507e223843f1c7d4fb6600850517c14f5e0b58c6d98da351296ec6310d9549f600d83e4a043022481043cb80b20f2a418c0d3106149ee02986310c6649ea3a8c7511b2a10a293dc383285131b60898c6ca47f409c80e82629a530be46944c1d8c5e0be460e523587060f22908c00d07a1480e7918f4f0422381a8fdca0d134607ac56751eb89b60fac4a851d3865248d28b5c04f00f9356e1e4802f27ad22d6265927c913f0c7404782e72422203a44bc3271ab511a62ea846890bf211c10d889e88d30eec234485190a2211c210885e912722d444b852b112522d62978533116944a61da8c16a22b0234048866f0ce2098a810c26b22510c5e18b92e6918f14bc4634fb38bb24082784c1f704b5398631885d71aa120fe2ea883f076211a2460c851043623026f2c2a125cd0c4e048808f05420c4a6efcde51af7368c11c8dd09ab702340488e608623024404783170621341e2ea8d069aa717542c24d4187763ecc6884d3ba1a236043b88605240534e696e90d0999711ac2338395083e354a653c5d7078247ea64cc56103da34425bdc3bb22f649ec9cd46c587e20fdca0f8d7a8a33185c33a92e71065044e8b58b7b0216183c30a81130a321b140ac8d4917af102427d46c58a32044c085860f0c2a2f5c0c084fb07b61b12627c3db09f52f5e6968519022618c4307862f0c2a332c27d473181ae348a28ccb7b035a055c5eb851918691b1633a80e71e121b1228cc03716f6044c31793ed035a146409d8c9901de1cc46c880d700ea1a8488e94270252356c15b835f05e11cc6307861509f213ec24892388d8b183c30b862f1d060db4958923e8a33044c9f68b7b0c1e18541f384fb09f212440d681571bbe30d41fd92391b210e8e95885b0868703bc09441ad8c6218bc2e48d4882272dec099834316f605340a58c1d006e35249f6813b035a47ac6ef83a31a82035c0898d3a87472dec0a6814b1a9230746ef91eb035a06449f686310c26183c3179421019a34e408980d3189e343c13d911523a612f2089cb7b029a052c60e803702761b1403a800d01e21a8c3538ca70e62438c3ae816f0746044c28c8c4f26261ea269cc6310c5e34e420585c89bbf18c43178ddea3d72dec0d6814d0296307401b8d4927da04ec318862f09b6377c69dcd4923d6350406b80750d4243fc6a486310c5e34ec2e4541d88e20f528f5cd392842102c8f54d3ba84a34ec23883d50b1e17029f6c1b116f54dbe53381e7132d27ce0f481e513e5334630482ac999318c431785c0988710142e44c11a7da01d25ebc6310c5e17225bdd42f17ae142c288814316f6) (q (ReplayFast.packedGroup 6 0x20ea508c6592009266686d822092330eec97e47ef8ad21702195c32b0fde29aa411c20b203a15842c3481f8bca233a21bc437048120762ee91f88e470edc27344a3840a076a24dc5e5097d0cae8838a79036e28c419586450c82284489f8a7486572ecc8838a790a6e0cac26f8a7506ab17943c591428657208c40f8bb30a7e33bc13381b7146206c448c81b50a9a2074520808100e60d5452c85091bee387c147827904ea09dc24d84a3046e382c6f48de3065607147b2435594822ecc0db8a310a9a346426584e306aa2a241118e2f149d0d560bb81b7036224648838a790d0a2ecc518899906ae1c8c80787250df6196c29b914314ea137c2db8ab5051e290453881f300e635ec1aa510f8bb2504a6b7cd6f0ca1441e85687a50e5606dc1ab8a3097672ecc3428a790c6a1a245189101a0f6194287ac3df0c8e439626584f497672ecc94493aaa1b7176467a4fed8aae4e7a7afcd1909963d7c27146df8dbe3fb2452c5b7114935b66b684b90aa5434e2f085e5180d429624484bca0b7191c27d503785c604e2819c15701013fbe2ad85e90b290e462f0839121a1233e46785fa9ecb022487a4f5fa71e154a797c0e703793b8e27d80f718d53b3e31793169cff4a7445d4e678dc217f2141c2df05c20a0c9724d698afa170a0cfc5571ad105262658d1909c6015c1e3802d070e0e0c1c084f509f6067c0a4918d027232a403c90689c97429c80b49d38a66274a724c5452781314e373872504260d440fe916090ff04cc85e8c5320ae21fa723c041073e4fa404c4e4583d636b2668c1eb0adb1dac84d8cd10ad9390e17590308f7b0a743de4e418d121a141794aeb87622baa6bcd0cf218204d46bc4a89891a2a2271fc05724be0f2271ece4b1d9d38ee34490dc9c7317849934e378e721a8c1e880af00e9057623c815c9a9f01546a74e3584364d92719c48509f938c62e79037060136962da85dd1b4938be24e93aa86ef183c30c83769c5700bc119456f83d215bc15a4e29809a01fa70cc5e5213246826e0ccfb0b1136b63b5909b21b615b26d0cf5f1e5e084471447058e0a19426cdc6450cc135a61ce856a8adf41542b74d4789a20f8427d4ceb8ac60f842d74c5380aa01340ac4c3d9f563dc417e8efa98774c6c2fe4a8987064332472c31b0619232e29a8bae8f57024c2468d9a8ebf1d7c11c8f11088e3c5a3afcf65088e3d9a0b2c1651ccd1d46337867706e91d3e15093068e974dcc3a58e7f028637023a5c141027e36b237bc95d12c2140c4b446df930a0fdc70c46bfa7ea443a236c5570ebd053e034814e88a3175c2c542ff8c3a33aa0b0d3f9234e087c17f8160885b0e5420f939a87af1764110426d8c6619e2111c5d91dc5074622b930a82cb3dac11c8f1c807700ec71a414f8392351a01dc0e7007504ae24183d6807738d4723812b04da390401d8e3104ee16940e8403b84da390471a812b00d64294236803b08ea11bc7248e3f04f6024c067403b8dbe11b42168e3304d202240a78da11c6e09b472094371c6a04ac035803b00ba42948a6918121e20adc1118e4904f60594067880f06ba0c42111ce35007610b4719826904da3904a1b814f1b42017436f8089229a4604878846d025601ac85282231c7e024c06782791c720aec71584f10e95088e71a803b085a38cc134826d1c8250dc0a78da100ba1b7c044914d230243c435f86f7038a11442e5827904460cb471c46df885a38dc71a8c531fdd11b62168e33038a09a40a78da11c6e09b472094371c6a04ac02e80cd08da124424584931c8a38fc72484510f56062c715445181121afc37b9268885b053c6d08211259909b671a90a51c8e04ac242842d1c6209b40358d751c66071420284bd21ca392482d803b051e4f3c11b84510dbe455c91f906f1c7d1d2e33d8e4488a30a3c0a78da1187a08448788e2f056e093c71b925105e110b613b85a521cd09b6723812b090a101461d8c3d0e9e439472490a500d635d4719826d20b610f401d81c5052209e42168e3908a2116c71f8e3b08f6172c1bd84290e921d2c8c086f721e20cb4111412ba20e04aa3a7c4b906ee12f2095c12b0ea10f5e2059438825738f43a790e51c9211fc72394250076053c6d090a5187a30ec1088a89051e38bc71b8e3904a6093c81e84bd037a102c0a68e431c7638ac1bc82bb03120f5c832812a8ea3434c718474f9c7a3904238814f1b420fc4a1b942500760174883874f1c660a5471b82791c723fbc465940e8e9f429489c8d748d834f846318262885b30f461d83691c6d00ee2168e310b1e391c88381651c92164471e86c1071200ec720905b206632dc147403ba20e47cc723910702ca39242168e310b2238f42c786c1071238fc0a78da11c6600ec71d8c7f019a0a5201dc5cb093211ec01d83f7283e44042b485c28d830f9c2168e311c8e441c0b28e4904e2429403584050802390471d874f1aea1d447198e4501121b023a8d0a500d635d4719814f1b4200ec7209437085a38c423a87510126033c27882791ad2446c03a47519c8211d4a1b814f1b42429471f941f0ea20dec2e5854508521d240de86a502764e1a3a7c4910916391471f808b0d83100471d8e4307ce053c6d086c10e9d10b62c78277203a409c8cf842d1c823204148831d04c6175c84b9210885b163c72390271c6642942f78e4904ee) (ReplayFast.packedGroup 6 0x4efc76f474b818a030c21182b7069601944318069101605046ff82bb1bb5108e061806700ca1d2c0b681790216218c035842310024e0c414844d0c563f6a211d3b525c6108a416c13b00ce0194439480b80ce0ca476d4727905a019c03587270c96454a393c7270f8a019c032874b228a1c9e4318521105a019c03482db0646222c032883702b2042c40581b110f61c9a453c1b1228d20de416806b280520b6022882d10c6019c03288370f8a1d2c085880b1113421484d8725215d21ce8a2874a906f0114416806700ca05640858521111618e48b3880a8a4301a40338521130a4ed496384228a4321cc41b8863008a14842f0888890e74a2c41bc7990b76031406385f7016a0a5443988a7106d21ce43180c501860d2c05a829510df0ca47bd4863a28e218c035806719b2464c29b8c5d10e61a1441e835510dd317640e924110dd20760358069103a491a3abc0570ead2ff68698fd6956718a430f86250c5616cc87b8bfc93e7019403381588fef16f41da865b0cde1fda4d3d1cf0bf5210e31886652452487a3a7c63312ee138453547218ac207242c346d5809601f2365c9f326dd1b2633685528207013408185f181c201f22d7c085011639522d4c48d2575169e3a78c5c87ab0f548bb446f81de11ba097c319061904a621e8434820707240979183009a082c05c80bf255604a4091810325ba019423f8ab30b4d158e2e58e2e88ff192c27d91930c4618ac10342b9811202140458e5c850b0de423f4207a2664222097c1c9009a442c15c41298206072409482070ac60a140e4804d00ca460c105812f03ee02fc67d93e68ac7081c2b1918303924aac08185a7898a4cac9f34563840e0ae223fc06308fe452a24ac11709cd081e1039183025204cc10381c91e4e13147694207809a081a15cc10303920a1602681f70aba4f9a084c6270211081e0e4910a8253013488480b91dca040c0e481290b3e169c9f34129840e34bc0944207a7be013488480b91dca072490881f68253013488480b91dca040c0e485a927cd040e207804d039207dc24a82070252040c76c804d0166442414281332379040e1d38495050a46f40e490170b4e0ae4094804d25ba01941dc856327e6040c03c8bbe8ac70ee480b85a719363c8224ac04d25ba072403284950ac6082c95580bf019a4ff40fb857b1ef112560e49183080601340fb857b0be10ae60e4804d057216bc10480cd03ee0e0c24a45af870607240268563041603340fb8495876210d2103c04d18c6407413b84031b6a0db41b188432692416a094cab5080642ec1f381c90252318c10493df218e460c142813b040e13147db42078b1e081c24a8e9d284e13147d542079d723f54801942708fe0f52094cab5080642ec1f3804d03920adc0948eb91ffe3fc409f834303ee1b541d383b123c64f147fd90f921be47841054129856e100c1f381c9009a01941038f27041602fc05c80cd221204ec0fb83a707620ee421a80ed02523e52237c189204104a609486d523c64f147cd420787ce163c103846f092b1b548f1941c88df158c2d382b7156a013496e81c900ca1bd46c4813b03ee0d0c63e87211d0d081e2b185a7040e163c15b8ab508060f9c02692dd039201946be8ff51d620384262813f03ee0e9c2c183b10d961c8477e92090306269c36a91e31fd611bc0778ff5027e01947f586c91fee12549fa819519aa16bc06a8e728d9304fc3644721874e023c1dc8107177d1b2e1d883a7027e35f432481230122482480583b9177e3fac16f810708de311477e8eeb1fee1b2629385490e4116bea0e8f771fa23fac23790208ac7192455a8403009a437c36585af0d921764313856319491b2e94e804d0d954a7686f84032101473664080cd23994a260ca85528d7f1afc03c526980a207da10fc1c504d2087a87cc48f21f148462dc90dea413123c21a4d2f881250c42d2802f1a5e02e410551d9812247628e7c43f0b99473607584bc90b7216c10b419b8336123493690b4a34302a42ec9274a33b07748d9518183d21ef28b0d30f0c4e34420adc15b239d455e8b09157261229528b0c90b1226140448751578a1e141451b4d0b8996342a8a8c6392391342e27194031a160e04939514d89963464a018117224b0e04271511f81c210c2740c5b9233936be29b91408a831504a104cb59b5e0504740434986924d4a1a9c353196a42b25e9d32317a5303e02c8581181d02c6043852708f202c288dc47b2249441e072942899ef132c81a84e28e4f0d4c39287272136473467b4109821227da849c29d03d2458a805c629054a2f4a5d0c50b17414016193913e9fdf04c48c9426f84de09ac7984fdb8c3e13ea5d5c61f0c2e1894315943a823b128424e8baa822f045c08e80309fb318ec7f748b58c6622d204fc31f013d07662b481d8884f11dc2134e2f887e402a6cdc2eb1b35311e2388c4699d7191c6754e1781a64faa706c48f24ad382e09f93c8803b00a400e4d7b8d0a482262cc4cb27f52ece18d930294f30c749b6401d802a007253ac2a325e50e2e1c0838b09cd1c863908db094e30ffc12c4a6b80aa424a52cc48328710d661ac8c58930b18748a846df8dbe26141f983ef07d6384236fc6df14b20fe41fa8e1694b33f641fd8e0c8dbf1b7c7ed4a4f8d0a154a520c11f023227da231c5d5095a0ec42314a318292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73462e89d0825b05ec0968a9f1afa0cb414f8639215a3bfc6c2879d0f36179c8dd900f0e1a4fe48d382c1057e061c0b04a9f836e1a665c2851f8a562e32096c12d15f10c0e57b853315e105ee6b3817b215a1e743cd91bb201e1c3434c8d750c720a7c181830105820afc134818302c303d40e28d85060618e442c851f14724c4c0b046999ace29ec34c8ae08d3f077467740b5816a2e2c2968b80816b2bcc05a8b7d153e28dc19690ad0d3e4c4498990911dfe36143ce81870a3e078c07885e70bc246ec0b040b595e635e414f8635016a14b426c91c9147135e66bc8af31afb505c5034d7995e628f4848817b021a06bc4aa4af395e629ec50b863d05364724298810d15ee06c44974ce7953e142c48f40b59af202d419686390c9e1e748dd83031afa2de428f8ce69afb18e4327879b201e14b442c8b889af32a7c2968aa09aeb2aa41a98a8c9acf474c54691d3065a2b82697cf750465341e18a82e499f718cc80f47698ed21dcc9934cef872a360a66cc32509c9335666a8cd9088610fc7344cd99f5a111c7354cd59cda3eec2228fae996f4c340bf4b8796e614bc5c34b6f8a562dba652c21b0bbe46a49b24c9b8c661394271811f18420f1a631c52f170531767ba80c698a728ec2998a34818f0c84063417b95f22e5c59a817b1549049e093825c988b28d42978a388e9f1474881401380261d3a611c01323b111fe009847e8213004c08442078026081a24ac0130929210e0098842983b004c8a64a6b802629aa08bc013022d2f4e0098bd290ff004c43f4a41802629025dfc0131b811eae00987aa93ef004c4fb4bb380263fca50fc0131af127ce00993d28d03004c34048e9802650b2453c013177d222e0098cfa9107004c90f433580260cd243dc01326e921ce009937e8d2f004c34b486380264de241bc013176520b60098f688673004c19c482980263bd21b0c01306c120760099056894f004c25347e580264d423eac01326b51f4e0098d068f9f004c7fe43b980260ee23e4c0131ae91f160098d9e8eeb004c74146b980263352359c01319dd0dbe0098c44868f004c35c40cf8026033a018c01300610c960099008858b004c80642978efa1dd2062d0d120e20e540ee80c4852b0e744a7428da1b60762117d1030bf507d600980a922f64e6c897817e82f70c9434c412da816285a063c5d90152098a062d17b273614840759278818714b45c240b595e614b457a406b845202a40358385071e32da035c01306362ecc018830b263101a616593e0807f00fc11c81c3012e1acc50f4067805608a4986406581ce47ca022c379073d008e14d810b239100860868ebc803f07fc7ee4013a28e06dc009801f00ca008489c8df6804344e40fa401f818a004c8e181f5018a470c03380651b7e03148e1806900ca376406288a7002600848e180b502da007c0328dcb00460adc15d8d671bd9008e07a818300ca01ac6f88045025a49248eb4021852e03140338da70046470c0104023828605041088e768043019c032915a80270084011801303ee0a54453801f0b7a0be2011c8a7018602d40de9139018e0a5c453834700d6019c0328023002605ec60e822f064236fc6f8813f1b5633640bb854d0a9e368c6fa86791f661d4c2eb83c71bdd08be0328df702f7031c14b88a7003e0d1c010817b045e04f40fa8e9b198e108c17c422f80ce3b5a0bdc0c7052e05040a188a7003e019c01081f51cfa0b1466340c782f61f9405a80c5051a019401080c70f1a05dc0fa822f1bbd07d614b806903ea050478c82111e7107d603480671d8a0844764417b8fca02d4062828d052e01140338065002600840fa888303ce374476281411e31031e05a87e5018a0a3414b806700ca00841b780c7063605ec11685f39bbe39940a08e3c818f0dbc00f87e5016a03141468297114e0d1c063806700ca008c009802105f223a492885d5015610d411785f324ca308c6ef42958042004c14a806900ca02d4062828d03e237ea3dcd3d10c3a139214ac8a7003e0a54162c2f9114e0d1c06180b5084606f214ac06900ca031405a8295225a37ea14bc8a7018e031405a806900ca008c0098021103a1f3c14b8295058a37ec0ee81f5049617643ea84351a3a3e6c2e58f6a858b229c3e287c90b76031405a8295103a1f3c0348065275e1f542f08d1d1e7e08446fe4297914e1f1440e87c9058a0c8c14b87c9114e20743e7801f0f8a031405a806b00d2019c032801300421ee414681f503ce37ec78086570b764e8c89e42c58f92229c40e87cf003e1f1443180c5016a01a403380650026008441487b9051a07d40f38dfb1e023c3c32b85bb0fa644f445d82c50ed6314a414c7c9114e20743e282978c5e0d1c0358067064233646dd864309f6451c342903b202a0a5a40ed147114e1f143e4880b8b7a206a400c5df0bf91f662eb94128f93229c17c801e8f8341ec856474b8c6e177c6b7472785364542290c3210152176413244238642175c9284121815a01d200fc7270a42108c00f88a70fb21f2460b915522520e549db87d2803f108c2908863003e042c034806713e61f6466c85371b0a0c8c19482db0f81007e2908423003e229c3ec401f99b214dc0358067232613548a381b100d601a400f801302423a7c747881d0fa616448fc4423905a0314061806900ce108c15b834b0e96) (ReplayFast.packedGroup 6 0x19443ce909b2642289a079c17b01e618e41fe82f30ca21e743d1909b0d36078c9828d190216421448693a71215078e692871302164214488852f121905ee07986390ca21e743b5909b09963464271810b072a42143bc40f38c72130c07983fd0a2618e468c9129021619443ce909b02f503ce31c80f30ca21e6c807879d21361dac1fe8513182e34641ca810b21a2421451e8e6d249a17a453740f38c7219443ce909b0ed6305c68c8395021643448428a2c81a3010c328879d0efa156466f8d8103c61e4c079837d01a230ca281c90f0a06244a192c3250c563b6411481fd24b604ba179c6390ca21e743b582f312261434265890b09c60ed41ca8779a1a22452179c63905e6194234ec63909850ede31c83b7098719443cd900f15f90ede1db8909053618e41fe869d128a3b4c4a384c3215a374c3ce894b0f26156473b89488d3b0edc31c86510f461a6c34e8b7b1286178441a912912811a7660b92df12910ede31c83fd0a160edc3bc886b144e2b8c8e48651065a04fc34e486b876e0ff4289863910d6194431c879b201e44a46b3885890d70edc3bc86390ca225343cd900f11191de614d8a14876f0ff42858639076e289c76986510f461de490b8b4b1cee4e8456843b787fa144c31c83b70ca21e8c3bc801d22524e8472a8b36876f0c8431c80c5076e0a6c4358a2c876f19444a683b7182d2536328879d0ab236043c983951db50ff665883fd212a2a621feccb107fa1d0e15f894c87fb480431c864f0f3a426c65883fd13824c8419543fd996218e432787a30e861e7484d8b630656494c842928f169e042c0ee93a51a820e541da8b4307fa2ce25b1c6390c9e1e7484d8b6306563e560f4928e9ef3157445a4f778b0245ea032c52100ca031a73bc5b91ced3dae0398e0498a7127462942f385e61e721fec073093a0ff2582cb050a5e2c627b4c26324c6099279fcd411a223c9e08f811911153c3e0ff8a2e96c345ec4168222876f21b43cd900f0f3a1df473983a5076e2d843f28e849e0307a40f3898e9dff14c48fd4efd974e14cc5ea4ef58bde3f1a50ac29f14293bae5a589b92522289a772cba70a5e2f3269cca09157a4c4c4cf48119022156469c8edf83ba174e1ca85d29db713042714ed9864a08a48914697819a1a5a411c0d310452bde30f8af68d8b0f9c36247d38b5e1f4a76bc5b9266123662dc88d89b5713846d54ded81c640ca2d7c55f1bd9049604385ae809719ac3348265024a098a024c0170cd61994024804b196d220e332888298e700b47f34a318c8628c234bc0c10d2d208e0208c728a7b061c29e426b84ee208a0e3c26b038d21ee9ac887a8ba7031c2e9939a9da73b4c285850712813b4e4a28513165d029e00d80a700ae49d24aec39b07322572764c62d164e13849be4ebd814a016a758c3e10b692a2603c906f151213fa74fcabd0a622b3a734c02d07c239a2542cdfd150a4acc10d8a42950b2a1410d8e9d961a14ac58749c7938e4b0a5e8d3bb17a12a1698e8bd4911b2a144464e87865a2162741c8d926ee4cc2493c9270a0614444914e7d941a140c5044e7787be4c8c2ae938111b1361676d81411bfd2e8e1d7846a95af05a401846378c7218dc56b4ab38c2e2aca5c4d2b7174614bc5e44abb8c4e36144454927924e142c55d49d193a22e245da4ad1969a142c4a54a9795a2140c55f4981952e2602739d08b1cdb191c1ef84cb1dc63462735d39327212b4e5698531158139a62688c6a91b3191c46c4e658a5e14cc5f240c58c9a031272ec10b09c927264e2852f139109b62ec826c9cab157432384cb18b2305c1d688429c9315746ec4aab957214bc5554e3d875a20a2717c32120d537f672492c09bdb0eac6a94da7a04e369a20cc4192261377e2698d749a0f0eb46834dd98776354a6e0c689203d36fe1508e849b77134c09a84fa9b5703f45ee4bd38bae2f4a6d3c20b04ee09726d1c0b9019a12ea683c55d07822bfa07cc0f701f2341a6cfc4cb0a81361608c84e69afb286c1938a2a9af3100c08191309aeb192c9ae4d37903a41a216fc62905bd326e3148c9a99df38a49b5858c85bf186c16f4c9ba5d2161a390d11f02b10b7e17082df0e424aaa20cc103083126064c0850312dd2e361d28828971314d45e84b7f82be058a58bc04b09cd2bfe3198325114d105e877841695ef18ac16a84fe95e722e41dec32104c5045e2668325022e0ef42744a9f8c4e29042724a438a5a14c458b4a3998b20f1c60b4a378c4e13b46b8447f826a11fa4e8c5330a622e8a446c85916c51d3e111917b00b248d2155c4d11765031606282ab0a3602d22f3d08b11e50b0651b852d1471031685687a30d361e743be876b05820aac0db80c509aa179c5c8852b1711179e31a85e12712360483885fb13ea011c3a744f7972214cc5ba40c5a31203145c8853116fd0e2617a8fc486a717849b042c1855642b4552879b201e1e8c34d8b950bc24e342fd8547036e2e32155c2c105560afc51192a516710b0616082aa85e7426c96c8d1885832cd415fc32906a50aae85687a30d3617f42f08aa682f74214511412d89fa13dc1f083888043142c01040b5825a02d40b0cb8b0a5606dc5c940b5816a422c096834515fe2aa419682f31f5634dc2df80b50996191c0968a43172e22343198d1918b2305c085811919361f3c1ca8d8b0556)) (q (ReplayFast.packedGroup 6 0xed419285e70a221434299934a8bcf18e4328879b201e179c5818e871771179e32887a30d3614bc91082f31705008e31c85e7004634922f3c6390ca21e7484d93212072144428685e68c9f374c02f89d3149a0a6c31c864d0c9e1e8c3cd869b0e1a2c1c2eb809f25c21c543ec91151ab60c945c885330ece0afc9104b91949a274c02f8dd3160e175c97086390c9e1e6c386809f0e2a193414d87d9222a356c19283b51721356e2288f2727490c963ec91150c620ed41d683c10fca0c946ad857523dd356e88a932310512c1e6b98b0720712e465c88b03057e2ee25c8d17f1ade1274584c5e117212c1e299852b13a9274e31889d30bae017c970809f0e2a37048db47158c4201e422894091956132438a816293af175c2b0888b014629e23b3cb0916061d9c2f0922f160e3a0457849d3949a18e47838dd313a614d429889d6949b381431c8dd3149a44a46ad8c53134929367028dd3065636dc524917f0ece4da45268d85876a36126dbce051ba60cac70783b51b0a41d46db4e0f8a66411a702ce6b1ba706dc02f4db78ece29a26c2c5b9266936060718264886f10dc3844d738c7241cc9904d5b9492143451a4d418a8e17ea441c6471105080e8138203024d34ee325862d09f60b3403c4d398cf206c43454ce7a65e2d3a656c5c70eb21adc76449df87820eb483488d30aea02f497d8cac8157277c65b8051015532b605980bf0182439c8848dfa9933129c2354c958b32464a61cc091011a02cc05f904a97fb009c014856697a31ae45c9421fa2b2087a5e3c04f20a52c6e58d8df0976f08ec86283508ed31da48384bafa0ba32524efcd4f254d274e4e989de973b144496a49378a1624da5afcbbb175214144b441098c52042214bd0b7052e4e823b3d3f70ece4e82454ccb716be22a25c9c36108cd2d8e0818b6300f52a76059807a92c3258454e4b63a1420b72465d2c90a5a232a408c49910212d7e02980aa95cf2b9c2988ae296bb2e745bb842117150a562f08bc4816f254414a8954815732dc05580b721652d26066926e95fb17849124adb8b7e2ff253fcbc7064e0ca453f4ad98ffe086c4304aa3a00e2a8a569cd851f51197e342865e95a3065c60a830e903f18ec40f4ac18b922b0251ec66900f24ff451e4ac192da3f12557c5ef157d0f9693983e5155e13e255fcb991f952ace1f08ab293ef191c4fb85b4957b121c25c4abba0de31ac01688cc85574874155803085a3191c16884fe955f032c6094aab805a0f22551cb77093e2e4a0edc1db184616d254ec94f093e254a4dec9bd15392586250849d12c12a6654c8dda95433d2c0a08eca953b3ed46db8e0495333d141f88f48952f3ce48b48f18952b015c1e44a838b02356a540cf031cb608e47984a3d88d6358250ac24324ed0a1e1439198941300dc01a803a93e737a471385cb1c3927066f38e150b96383a467c5e1119d26f64de8e0307de38024dec3f31ae5268e1dd84b4933f0394040494d9c0e3f0c1f88fb6928703348b642d1a7ea0b42495c0e9097524a68698ef492474aac1704921899634643218c1708023b8a469c88b1a6d22f623483bb157522367328baf0a562eda435c8f90a5e23d2408c76b0efa434461c89f48f27350c4fb88a68a3b148406382752875045e54f92e281e71484858917b0446072c0488059070627cc41b926080bf147402f811701e6422c56944c3895a495208bc0f303621e4c261805f01e6193408b908b154648ec3a58a968237267c29889a2822f017c2618793138e017c32a879d213603cc08b811b044235040ee88110a5628348d98a829023282c8d98a808f27017c07987931022422c74f8e7d1a723bfc98848118f26017c079908b1d3e34e42ac8eff25ad1e4e261805f01e61e4c8458e9f281639f23c9d08b0caa1e743be876b1d3e156496b8edf21a11de699e8aae8e87298c77241e39dfa14d40f1469d812217a60468f6e80bf18e4880805e83c714c45dc405f81e606c402f80f3211605ee5a7853116bd017e34e805e81a30244046826280bf03cc0d880f32116017c31c86510f3a426c0bd853114564c844de405f81e606c42f4805f260a4dec31c86510f3a426c513928f03ba019202fc0f3036203cc84585e90c7204ec328879d0efa017c3a188bd1021017e513829b0c7219443cd870d00be1e7484d8a2716962d248e4928f01a2078a3a1c53116b91c4e2dc8e828bd3130c28ec1b101e5130e079908b236d0ff65e893bb11a50ede8768cad04c90d062e39322822f11a464c8117261d0bce2f08834857f0cb490341e38c72193c3ce877d213620442988eea81e70ff407981e31256144c2858aa71582305c7369129072a2b6c7578ad883c703cc3a183fd0a1603cc0f182bf169d078e079863909961394011832a81e703cc0f182f3124614b449242f381e6078c1799305124214bc49242f381e6078c49484cb1a32138c179890483c70ff4285851301e6078c1a08ce7076e130c55f923b1555130e856879b201e1e743be85e9216e4ab4808851d25010ede0798abd281628221a0c3fd01e6144c1a09129260a0df654e852f15410d061fe80f30a26305c1ca8341154a3134558852f158d0d0631a8d8085e7042c1ca8d3a83c72a345488c170c6a0e541da8d81152903ce31c84c303c603cc1a0894483c70afc1fe850b01e60edc0bdc6391372) (q (ReplayFast.packedGroup 6 0x10b4919496f899629d460e496383d2079c4ca495d8c560a8c3e6495583ce07a44774937854a4d52480c137032a4d2469547cd8e461f323efc11f0eae139a391c11f0e4519fe2f087df0cfd230620c926b105122d625093d491271dac72292d122e9140e9bd8502911b17841954045a8560112435c6491a320f7c08f8a410b6608143e6485f81220234130483581ca11aa408c62b040d1f365c683348ecf013c1e447438042017a052c0a52409140e92e8b468767178442c88cf10221ec21a6d26d2165046e1a690a48143028403d4021804242b41ca879d0ed64344023c15f0ae5008660b8047063e0084054811b06ce0d8c88290b10a423ecc66d81cb1a9e32e208dc31f008e06bc83381b3034a00842ec80a9036e19342b482f51582140c1b982890d8221cc83f811b1932129c1d982232212122c26487cd1f6617046a44503a0ce15a4858852123161de40e580310766468215fc77914d50a7e92f8bdd24e9046e8ff868124b2088a010c1b7044206bc010829f0e2a1d0c15f811a853f19343b38761124e140c14f93ac804308841958635262624044f280211365028607280a08f9b484c30c8079091616d22f6c64d0ec24c4c281c5030a16144452a4047808e17b41174779805e485237bc64d17421bda3b3cb9d126e2c3a154c19702720aa49dc475183e608ba3a6c4ad075e154c27184e91e6a05dc2324743a15a1e743b5922b13191c56989870da65e0caa327c49927a917b60ee93108bcf07fc537439792c625bc1cb8954816f257405b44cd805a377a0fac32103e9128e2b284a2883313343a642ff85fe1fda0d4d06f0351061e2dc84188163061c05844ff881e35e207cc2a901f101ae048806a876f17846a08f92845f06dc1178023076e13fc856879b201e179c5da8bbd0bc245f45d645e7a65e14cc5fc43b7836e42b43ce876b045e17b40d785e7215a1e743b585350a660eda2f6c02313a1179e0f490711b5a259c0868ba6876f48ac5ea422f876e011e856879d0f461dac3be869b036e0cac8689071008e39ac26a85e714924e242f08539245e08bc4fa45e7a15a1e743b590d10efa15643d1869b0a1915e685c832a8a1b17844d343b78046292c0db83b689ff42b43ce81e9185236b224aca4b076f14cc53343858bca20d21aed05522e90b7e2f28fec8527335c67982111869057e0f4832a80471934011815f05260b7c1ae855d194e11441d685d71872207474094091ef20c841db908709910b7e149835d1b0a057c011829306ba0e1432682f9092a4cdc14784cb05be024427f8f61118214bc42f44ff9392144c435449582be19341c282f9051e3dfa1c2d08b06b90da62d28af686bb4cbc3a14293852644a41ae4283826a0a0a149c4950c9a008c149835d0c620da460b87cd1a32192c1e083ad02320e121b4c64d02be0a4c1ae83691602193c1938b3e892b422c1ae436986d208821aed1b705270d74894864d00460d74845815f052630e46ad83ad0782132c68c8d7509290da600e8d5b07820eb41a0882885271934011835d2116057c3258c171b3e346462c83ad261604641b490b3092a009c04880b3017e43f462b807b0526454c03c89df05920b546284495875a192c3188385903a222c65643698cca0074469435da3b6232a101c2031b4d0b76265849483c70814172415f82be44a40f142d18c4e3c9c27341e3836e4cbc0f1415f85a2008c32682dd063e06dc1b485d72322179c28683c1075a057c0468245105200ac1ae436985a20b7432681b7004618c411092f906d206bc3e68c170c9634641e083ad02322074414888b094632b21b4c64d0bcd0d6626583ad1aea0b9e1e083ad11a50b7616e82d1004606bc0db87cd182e34641e083ad0232234c9b5816285bf1c3427142dd85a219340db85e685a30c7c16880230c9a0b741ac85d7051614348c8916b07820eb4970815f011a091440e835d026a0b7c1738f7885bf18c42e386b706d20b7a1aec9d70062502425185c682bf175c8c8828b22d60a24131815f0b8e49121acc2dd05a2008c9508d6106da48b4950902d0c620dcc0d983630352407c9588deb0af2138a173c07906ba132216ec1b71962078a0afc5d7063a098c048855d08a219243188ca7075a13fc40e91ed25c2057c16e42d1804618c41ac855d063e0b442eb825d04ca114483080a321da0b9c1d6881d26160e142649068870b0dc41af80790fb10b9e3249295078a0e141c0928323da4fc42da42d180460d642f681b70aba18c432682e70e2a46443348751067a0cfc0d98893019e132c1f182d905a11c5601183590bda06dc11081af11261c32173c02306b217b40db82210c9a19242ae863105ce224c38691910cd2075c25184cb116a3c8427382c70592047c469823307c214dc6d2470da6d6157431881631a0e075c25145ed836e46da27fc66504522bfa251c2a3094508ce15580310c560f8427f41d78c9207ec41782330bda34bc0eb919b09da5062327d221243622322bcc669075a0f042bc8d368c7318c42c386210cf10d6632685c71f450b7e16f858685bb0d641b482dc8bcf06bc4b6402380be008c0db87788a1b175c18f86310cca504c88a8d5b075a0f04414822904ba0d6443d440b994e38f2192c40b0aa5008e31c864d149a0a6c4e9805f1ba6193c01185d7013e4b84328879b0e1a1c543ec91151ab6) (ReplayFast.packedGroup 6 0x68c1a6c1e70e010d2e34385bd18190a7e3db8858816737f48db829f0166193c1fe430782fe0864183429fa36e37f4281806706420ff414f834b06460ca44e382a1061a4c7c10c8e390efe1db4915879686974c7c171cdd70e520d4214fc5031bfa46dc0d1832700ce0ff419080a90bb24c7c2f0829f0432098c0ee8d1c853f15643bd86051c61068e5218e9c822b07cc1478f1c81e7289c2988a2a819f36849ec8dfa80d720741714067816602a419085d700ce068c035917b08ce32b41d580cf02fe01943f78169069a498406691c32161033e03385d700d645ec1d58cad022a033a035c0b300d603cc0358067036220fc99187d300ce01ac05483210bae04540bf80ff02d23da48d083b10e42019c0d8883f016602a419085d702a605fc03287ef106e05a48d083b1247247340669245216103ce41b806480d7019c0d880b301520c84318802d0b5e0eac2af939b08a2120c3a0806b0bf20d6c345406b8cca32dc0a984c880cf02a419085d70c620d9c033802f005a006c1d58b61273640f41c786651125019e1b380a90642175c3188067095240f488292c480cf02a42eb846706ce194c656854b0916123c06684c3036a01ec8bd81a70c6202cc033829f0b0215ec5d090b1087603cc9308423069601ac17c88a70f062afa14fc0b300c9019e05485d708ce194c656854b22f60eec19087ef20be0a7c063806702fd152e2eb8ccc86cf02cc4b9854b01520c8431883670d1626647d9902325fe43349b893fd005a224e88b8cb686cf02cc4b9854b06b616bc1b3454b844603a42a54367816625cc866435b816616f491c8f7700c9033e05987ef00c902ce054832101660d6c1b381ef0b024e6c8bd8483035e06cc0d28873019e42c4113834d02fe224c016838f222d224e1b3835b106f16048d046398cca490c85a4367816602a42908a1f0642175c31881af191a188c30c86210c4a012c87489fd00562f740bf435b816602a419085d7264616bc3e9835b002e29e431c8367106d02ce04980b3018206dc2a5435b835e18c42eb8d8906b642c435b8c8c86b702a42d781ef264618c419085d704860d6c066827f258a17e41b88f808a97088c9cd83b109790d6e318843b248a0d6c41b44b798822ca425b822118b612dc5ff8c41165219945db853117be1a2c88744b794ee3104594831b18b62da447384b706462fcc1948add05420c34297852d17862f7c9828c05118208a40ec44b7896e280469b8bc30a9634bc5ef454b98b62da41a88725260a132c4498c04896f34dc5e185d901523104594866517e614b45ef8b7b221e06c45d185bf180a301c2f790d319962b6c7e5854b19ee0b34720415b82b6042c25b91c082b702a4190815b02fd310653b8c5b16d20c9c1a88f630e4a426c8dd91c11882042c10c81dd1a56031c500821b180d34ae5e185351a5534de2978bf2894f0c9c05483310e4a426c8dd91c1249646e2052c5d9094e02945b04d2f8a5a2fca21bd32103ca10da62dc1b718b534ae68c8bde9a0f17047e54c5b97e614ac5ff4bb797e614bc5e14a73864e2eda4fec6310b1619a4316498381c240ca426c4f509fa134c2d5476394a207944ed46e386f611140ae898301311b3e0448c5a8a7b03c4293853c8d231a4453981e913351a4653989fc850f006c07284c90036039414386650d22435c03c4691803600b4017841f105a1d8c37f83eb0e6d0a1e00d80e5005e0a1c4268162850f1324332802d005e1b8c683828727e247fc34886f3216a1b3c17e85ab14f60aec3694d078c42186439d8eb11731039633290ed00fa02ec07290c914792ace0148ab3055533ce320934697730a64097465d8c8219725cdc4cb0c860f9660b84e5075a0f947714ac38b6e206a383c5e517351bf60ff9415264117fe0f48f62888317fc22085cc847707a411d86fd0e0e1db49a08609236118760f28481a56a120489b41e38c5618740f14a9d83ca01cc6e8414f829e4f8a00ac0151539249e0708caa8fdf07bc0f680308e670bbc32282f887432ee44938ac30a0a2b521bcc44707d21abc399914906f2306c1d0858f0fdd32d6337846a937f3c0451681e5137d295e207936a89ff13fc84049e18b6e5022454c9e103ca295a267c4e509d2133c4544cad811a024c2334a7d89d629f2225c22125dd09063b586fb211a112c1204ba3895a2e8a64cc4cb09c60e549828d1917f6042c53681e91aed2f5648d8a6d0a0a296a5dcc927125913be27784eb20b92ed60a1915f028239e25d6c253051d04f674a8de9027a3b425d0c0cd234504fe6ae8cb5028604fc6e14b9da3e23cba555c01715552e462f28e66971b25cc91c4b8380ba018c7004b17a836240a587c07b1d822c5a56ccad911d92c1e049809121f623b2581c0e122112bde80e82608cbb16dc32e4ac18452128a52ad02725560c32141c6310c4e18842af82828fa74c8c01881ef0fa50a0e325881d050600c2526d0ed08c912fe2f2863b0a6e12fa49bc64b126d046e08d8ffe943f0eec6ad49dfa2f2287a4ebd013019d1e8660b84cb21821e841ac465f8c8a197a4b7c96f1a15274e2ba82d093a316142c38059040d0efe1d583bf103926ce2e08f1c934f0a3c2e48f1c86934e6406080bf017a390c33885431bca0d224c8c1e903ce2642327d1b70f2e4c7c2ec80a903d2193c665498d8ab21784851442d8722)))) (q (q (ReplayFast.packedGroup 6 0xfd47a5400d9e923d0c00480051d1e3d2c61f86af0d8e035426d8c33001a0f5a1d8cdbd028d0ebe1c1835b009e01ec0a5905909f90e3e1f3838306b60e3c1d78a591e910ebe24c83e7000a371c0c8438f87ce0d6c227916b0321063e0c7848301263ccc34087751ea219ec7a0436b9e960d9e0028e8f01e200248148f43065f11f44598c3285fb11841e142a9887a110c1e280531cb501061fc8f4a800b0014154403587e63d2a002cab51bb600d40208f43000a00240b68eef05fa3d242258191028e10f4221832e83233d240c88dda85fb06c4069805d0a8a00242a690291e9a3d2c7a380970162149c7a282670f961214359419187f63d2a020c04101a62ad46ed404180823d2a04cc48523a101061ad80991d960644020800500120fe40a38c75104610f47a48f470906153424b864b257610cc27a419182d6376a04cc00500820bf439e86b1032202647a2843d088a10cc7a342fd80120eba0c8d3c708fa3d242a68f4c828f385c0698c70828b43fc88e83d1001a45da03ec4011e9d001600280b2808b42a44ac400583223d2403e8ddb1e960bf40028ecb008a00240b68eef04be418c3538e17055101f617e835b0da901161ad83f507f63d0c6ed805700f9001617e8f4b03223d241ad800507ea0fec7a18f4f1bb613840a38b0e800b3d2c0c88f49000a3d1417e800909e23d342a4814512a5001617e8f4b03223d2426a800907de132c00280f7071e15247a6800302ee051424b84f31bb6396c3e38045006a025c7a1836b1e8e10b41b3400583223d2417e8ecb000a000c6ed4005801200141d7d06304be05b4777438f9e9606447a483ef05fa135400489530a2e051c3ae80051bb50bf67a78f4b00120d6c2658c4d05fa3d146768c171d820e946ed81771cb6025c197c4391e8d01166238041088e011217ec401182d065ea11843f06f6453c3514191982e06441ad8197090612ea0cbc197081a376c0c8835b14e23d147a58f470012025c154c1771cb5065e25a819186b606447a28485112906467a58009182e11741d7844f1cb63d1c0018ddb012f0fcc01fc37f08ee45cc70b400986b604ec0048f49032e376c7a58aa10286064474784970c9600fc04b81bd212e25b426586972471025e67180091e92065c6ed8aa11e96050c74784970c9600fc09d80f702f2338481e826f02da15347a685511dde025c72d803501a6497c5ee8f430dc63d1c3fd928484df15442a68c170996116c34b8d6c807f3ccc0cb8ddb154206440048f4906b600fc25684ab0f92317c0048f490a9a3d342a281971bb62a847a581431d1e125c04b8e5b01a601747a08ec304de0e3c2198eef01623d1a01fc1971bb62a847a581431d1e125c32580f70322025c72d80d300123d2409d835b193a05b47a08deb1dde1a5c3e4892b1e62313401f800f1e05065e0048f49087603fe2088f4e812f0cbc04b4009801204ec45c8009012f0ec40bb8e8e8013025c0048aa11bb5025e07f8f4302760d6c93e4009832203fc7a1813b06b6002409c8c13002e3a3c04b8f4b0286376c201807a812f396c0c8813b00120bf409c802507fa03547a28063032204ec6098e8f007a065c777813901da00ac2328f41030a324479882750552025a232c191027200941b18b490ee900260048f4e885709ec24786f0801303fc7a180091d1e04ec1ad8ec107630ec46ed400985fa03fc7a18e5b02760d6c7a78ec1089610b4047809101263bbc7988f471bb600d406a8499085600243578f51229233fc7a28a992789112e6ed803509320e0c1c08f471e8a2a64660442d80ae317c03542fd81fe3d0c72d813b06b649f46ed80351e960fec0a18e8f06d60bf47a7436b98e60e047a38cc11e890bf61ad813b01fe3d0c93e8ddb1e96050c7478aa1092e192c07b83fb1cb600d417e84011e8a33047a38dab06cf024c6708ce306cd0bf66708ce305fa2a542708c51057f21d415f42fd8b02314207fce5b088e0e5424c842d1e6603fc05f8c5f05fa470a07fc3fd1bb60174223813b18be112c11b8c9f0d6a1d544d68545173a0dac1b98237193e1aac7a083fd19c2338c0d280ff04de091c33c40ff9e820354042813b0e8a06240c28ecb1dde03fc0cb903705424c32225c13b18be3d041fe8ddb00ba0354042835b187e1aac148922d04ce09d43a28189030a3b2c77780ff0b4e065a17ecf41011e024404983111dde3cc423282fd108d10b672d842d1e9d10ee09d822c885b04ec1ad808108123d2c3a98f4487fb11d42398f5110c63d321ebc4471c8d08b61ad8080812f021411693f1046e3d4404b827323b90ec60a18f4a871f3d2c0a1816d1d1d0d9e5358c5086b7039c799429fa2923d620fdcc7d18f619e20d1c5590152332c24c842c81e70c9c14e829e816702cc11b8221034603cc57381fb02f7178473340f381e602cc0bd83271d4e0caa0bdc0b304361784193829f0c0a4d0a079c0b302f61874079417b834605ea1a5c1e51ec503ce0d180f28603086c14fc5e1060238c438e8603053d07ee059823704422c4c2988b2283470d6c3cb80b3046e07940fd81a3236907ee059823703f607cc8db831f110e0d2c110844b150a1bcc0d78e2883f71e5c05981e5063e08dc1b391b5110e08845428cbd1c5607ec11880cd25890d9e3cb80b303ca08dc0d1c5710442068a1add1b7016617541eb931f07fa) (ReplayFast.packedGroup 6 0x1614894841307b219bc334804d006213bc2a980b2805b18c4004810311b200b401e80430806013402085ef05e200fa021c04d0806010402f84b6807b18c40168583076a00f46c44041804a00ac23f403f806a004201ec40302620bec30c8ccf1aa202ca01ad08f1f9500b66c4802d0056009416e8103098a23642f78fcb1f8a3ec457e84db02a23a8a006c69d1039002632187f7000f206c0594005817209ec1d14001800e0004002807d1e8500167a5800707ce001474780111bb600dc000800d1e8e002426d8197007a3d22003c0111bb6001c7a18041000e3d0c000800d1e8e0014747800906b63d2c27484db12a200d421e81b1087e09647a44035801200140038e8f1e863d2c26d8011001a3d1c01a8f4d06f6376c01b839f0e5e1cd439686a902ba385c0768eee806b001c7a180111bb600040028e8f001213c427581591e96139c26d83f912a1001e01f8007006a3d240068f4700020e040088ddb00123d2c1fd80431e9a15245b8895321160aa2021c0351e9200446ed8f4b07f600fc0008381001a3d1c002800909e213ac0ac894f09ca0aa201fc0111bb600d47a480d7001a3d1c0008f4f19fe3d4423d80051d1e00dc004835b087a3d2c1fd80750d521d542528f330a923d340ca84f1092205643e48044800f00d401f80071cb500fe002803f0a8a00347a380011e9e33fc7a8847b1d1e33846718461184a05bc2a78eef0a7a3d3201fc0351e9200047a78cff1ea20e040068f47000a34648f482a9181e0f0c0118294806b00041ad84850972338c670835b000212140068f471e9e33fc7a8847b000a3a3c21e845b006a3b2c2788f4d097a151481e853d02e23bba01ac35b000200d472d818f0022376c06980051d1e00dc004818b1b623564366403588ba364a008c0010222000400884091e9d00460028e8f1e8600347a380111e9210fc7a584db07ea00d45268b6c806b00142744011800200440d8882680230004203822c80033d140008011006a03fc0a340359e8a376c01a80051d1e00dc008800d1e8e3d141bf8063011600246708ce3007e38dc72d90e302de3bbc078868d021e3ccc0ef8c8b1e06014412a4011802200047a283e7028e2a62008c0071cb63d24000804301ae0042021c00d1e8e3d149e291e30d52001c72d8001000a3a3c0049231002317ac6ed40019e8a00347a38ecb0002025c02986cd1b2a109c9e283e700220d6c2188f030086148c777404380c600347a3808b000a3a3c077837f00861a340028e8f0086438c356800902de043c72d81e10139035618592d280a700347a38f451d96000404b93c507ce0dfc23b8011000a3a3c0778063011600241ad83431856097ca1382b71e9a3bbc7a084311e06010c02984290e921a3c0e18cdb1e61014e1ad808f06de00340294097800a3a3c077800d1e8e0dfc23b800906b61ce439e8d9520c610a41a18c2b04be509c15b8f4d1dde3d04047836f00a7336c85440119d963d140068f47000a3a3c0048ddb006e004402993c48023376c01a8f4480033b2c0068f471e8a00047a184450022396a029c73d23c6418c35481211b6100460028e8f01de00347a38477001205bc7778f4b03060fac61981450d85000676580011e9210f47a2835b0022396c0298ddb081a2af427e4053801a3d1c00480971e95004676580011e9233846718f3300a609546454001887a001474780ef001a3d1c7a2837f00c6022c004835b088610fc72d8f43203605bc77781831e6609141288f4b1e623c0c00081c30021003606f8e5b01aa00347a184570865003600681911dde07e47a680051d1e03c406f8e5b1e96002461986c3223a382c2f58eca81ab07e47a68f4b1e8a001474781911dde03c406f8e5b00120cbc0e88f42801b07e47a681911dde037c72d8f4b083e00347a480d506ce3d120fcc00501be396c8bc845709d211646708ce3184a153c059400d9bb6035c006419181be03b60b78e5a81bf107c07680df1e9a40bc00340eda0de03b2088c35b1ce103b60768f432052001a076cf451e9604440a38ecb000a3a3c0768007031f1e7c7a641479e960014747800906b6052c03d804f1e8613a48f5411181fe001a076ce0b20ca11f206fcddb01a6003206ac0df007b10147a7400d9e963d1c0028e8f1bb600dc004800d1e920fec03a86a70eba15240028e8f0012136428b400d9e96376c1ad8483001a12ec0028e8f006e002421e8453089e396c7a183f9028d00366ed835b001a29641ff8f45031e0dac777400d8a8a3d2c0028e8f006e00247a183f909b63042003cf33075e06441d781f9046e376c006838f00b20014747811101e23bbc04780ef1d96001c0768f4901aa00f4004835b028e385c21e84430d4a3d1c1c1882d270a072c7a68f3108e610ac6418f511e820634367438f9e9e0e3c006835b19550e3e1eb81f99bb600240c887a8822300340028e8f007a00241e88383071e0ebc6ed81471c2e1ea421e86a3046e438c08884d507620f5c02c81f9078a160420d43b1800a3a3c01e8009001a0f441c783af0762376a1ebc237012a0d6c6288d9915010ebe006835b1ce200341e883af081e3d3a1e8cf4b001a3d240028e8f007a00241ad8f4708860f446ed83d707ce45aa1ebc00d00120014747803d1e923d2c7a3844307a2376c1ad8cc11ce23d121e8c3fb028d00367a48f43001a)) (q (ReplayFast.packedGroup 6 0x299c19581f903210016195932f14da00240f08a6906564cbc53685b70c8215742f081f91492205462984b51f3e400c8f88ba1000a17d2115cc4d016507e651581f9141a086e3f8832a83f30cac2f081d10bb228ac0f08a69102a4cbc2fe8c3b14da1e1c1918d7d0c5e1df4332831905420c3410c8229264e4a8c53385550b6e27420f0c1e114da07e402f41e1816628ac0fc8a0d1eae1ecc3bb81e114760bfc16f8a6683c31ed434d81e1070a299c9828a4883f3179451581d1227e1e2c2fe8d7d0f0e0c64150832b0efa3a120f0c5570bca1ec43d987b50ed61ddc34d918f0b260fa42fd41df83e63c720e8c22103be1c3453681d11456265c1958185069a299c34391be83bf29a43868a6d03a228ac446832b212e28349d087770f1217f20e8c997065607445348ca5044206120e8c32b132e22343418a670e1a29b42db834f051e02cc72482ff149212d451d849d1f3d070e85687a30d3619242ae85d70c6220540338a4900460cac1798a3b0b7213fc5e986b71e41068e856879d0ed615e40594191949217840c8419789961f320c8c5590bfa1e1c3be85cd031f108452e40eb974247c40758c810f924b3a0c5cba118c90206886808126d620d20c3c1e510b64d020c2c0b3030a4c1458041859642286c0f48a1b01664a64591418380e605960f482170ada1b9a0afc39903d235947ca415d85f2248a0acc903133604344f3415196ea2bc44e2861d1469051e688802282631e6c80787a30d360eda091cc2125b5043e18f851b099d01de0a381510c860574489868523d2305c1ca8bc7026224540918499149e14dc1aa891709be052420c815900ee180c31e856b120a1dc484b872b021d056629b8d19182e18cc651817908a901de195815102ba244c09891e90c8624540918499149e14dc1aa891709be0524342807682630574489815105fe04c4982815912150576321815109961efc0ae890d093e048c48a815f122e18ec24d85391221057e31985b719e6157432d90770cce1a1c1e083ad114e0bba0aec151189a4c1448589150942048a03bc5e100ee457435f826d00c5056624e890c801316f40044151921e14b448841478e1a246a0a2cd0d065504c617f87bf0c86132c60b881b18b20eb42ba85b71086245c483881f0c76126c19685370f422412091cc17072a0e4419541219fda226c8c74111863236fa087c357121103fe27e88fb0b3a321207ad2f50b0d03c610d8a7281df157c2c540ed936a0c9c4e140e38c962a3a06fc22b259d0366318927e81631a44661406392aa018a057c6911e4502b633c86170619027611380a4812f17842ec81a280fb37641dd846905a101de33a866b0ce219dc7d990f311de241c10d89550ed1014e19080a9060e031a01ed32f02bd00de00881f3051e014c2e085c90b1e01f409d807705e20adc01e91ab029a055c7448ec51ba203bc01b83e70686418c3538075015a02bc75a83d5080a3c4a01ec03d002101de0f9828f00ed01f60f982f900ef00f4786406391fa079448a4053851e00440f98f1d007b1f044df4011851e07cc34889a71366004401e899b138601462b69170807b0a3c78682f1056e0be409d83e70b1e00f45198cd100a21b9c3c386dd042e180435080d7284648c46c5405199a208ec37390f1042500f601a908b17d2296a01accd122e100460f98691051e3c3417c908b17b614b45f74001806a01440088f8100021324325803d0c62014c00c802f2646417403592a109da09e463c80eb0835014e0008051126e236401e805303de0a0c5e940539f0200f40f8828f00aa349401f403580a23e04000893727660b6c5e98c828003014400082b70022023c0488083011a024c7378e071ee23ef477d80d304d200d40318ee11f96060c07a911a806b04cc008805111b2014c00080911ee209a4703808d1cde034c0478efb01263ef4030800900c600d458390fb09e21f5c7e28fc90a2202c2031c0c1017e014446c85f680a7024c060809111c63e0482090fa80a300f400883e7039201442c783df0e260adc5c18053011e024404680931cde381c7b88fbd1f6e3bec06983d308ee1cf48a490630dea3b8416b8fab030a503a029c63100a2157401e81c90e2600442648f210c8e0f7c1dc818680a300f480e8f80807b2bac0118009225212c2016cdfb1c963e9a008c009005a2bac01180110122023401e85d7077900f60468091205a05943ff40118022002401e82f902ae004201ed129007d0046016803d00ee00442c6858708063fbc4454011807a01dc0168aeb004600242eb80d9002216245df86270c36157c0988c4f05f610d42038cd50ec63c8a008c009005a2bac011805111b212dc00884030bde00d2028c5d70db23e02021c0e124f900f6016803d24fa44d48948f81051e00fe0db80b2807b038c7c0402d820623640268d89007a100c2c1802d012202fc060904f0bee0c8483085e9113e00fca008133130900fe41992e7062218ac14c861f064613ec27a81230a6e00fc4258838805b00f41d383b51b1200b400487ef02ae21fc0218045837202ca021c28f05e23e0201ecd890206236402185ef0079010e0268103004e024482783210bae41842f493e7113e18a47748317106500f66c4810311b20024894803d0166101c0818043205e493a021c1b900be0bc401f84b6807b18c4026802d1116) (q (ReplayFast.packedGroup 6 0xa9415086290c4a0c8431982c5037a05dc0ac80c9026e06540c98bab05b608cc57b41bd854600a460e825f0cde0a8419084cb0716083414a816f02b306f479780b902b10b161518029183a19bc150832109960b1212fc2a505460c841b8932504be00c2162cf6902ee05bc1c5820c84bf0a8c0148197054a18943258c1707520b9c0a4420d9f4a2b349a2407ba21a360403d420995463f0a0aed357006100ae09a82a50056192c0ae8d2883b70844792415997560982049c0930122023c61e88511f79013e32383df0032076c65989f68087013c021820d224e0d5418f9397117203841ee91090032355c1ba8cb5220e101c16286bc809f2ad40ac825f041202fc027415982b2097e00c8b0282b3005c081912706aa2ad49f088b904b608bc7bf831f0412355c05c837524fa1a240ac83a104be2f546d1875f086d083e3238e6882b305641ac420d841a083c00c93dc809f13a40278cd886b31d847504355802e0bd219cc379193d07260e49268861f0ce4187408190161754040434386ba4a4218ed055231d0bce196801e85db15fc2e14139a6d60bca00bd02b06b20d7c84b902b05da190c7348687107a0c7c1ad865b0b6e0d540d281b7027200ac00b84d311820f2418e413982720d0c059435b8d0e20f40db86430cb616dc51880b2820316ac080921c86170c2c54b435986b2425c1ad4365836e00121add02b05da1a1c321865b0b862e6c01f4359a12e40ac176909d124200fa1aad359101d0d3645c8c1f04c90d2629a8a528687190c2658c6e865f462c007431d89c602ca18bc73327a10c46a05832a86172ed48ad430789963b8a17dca5705e71d6427442e9a366061216fd07106550b7631d88da84ab12849d540f581ea0614295893481eb04c407a84df1276095484b891d03fe0b742de893905f622b216ec81b0261095609880f509be24ec12a89390aae01dc2f2909923610956098817d8d0a16f432d8733209903d612a8077126a24f409886850a5a24cc0be893910a603d20bec4190baa0eec98784e924ea188c0be8d0081eb03d4098426b8216362a12ac9310a5e24d2098c131126209ac12a802d0f461a6c179893c84ab04c44988255127244a429a893284d742b449f413184aa24e449f893d02620614135923b08c624ec20f88b684d724f449f826b126600b42838cb084d70954982893884ab24fca058076826304c485640f581ea1a142ec86430642494480a85d90ad202040f486db0ef223345bf40f58d0a00b44aa825504d60e541cd80f484d718bc3de828d11e10956016895511ea0e6424e8f3c81eb305c47b402d92b203d448f85e1005a23cc2fe878721364c8403b40f58bc200b447982df0bfa1e1c3b59411018603d44ab88a50dc2250207ac02d11e617f43c7872b0f0e1df416f8e3526ca24bc10c9097054225041a880cf86462392016c2df005a1a1c18e80cf0bc203d417488a50bde353483540f58bc2095448f802d019e01dc16f87c70f621ecc84d87772742255c07a8283233a24ba12ac91f005a033c2eb82df05ba3b3c49740f58b6e0952067c07705be030c91587710e16425c7ca891e805b00b418380c2805b0c8401682df0b6e255c4a085df0bfa1e1c3be90b7083e30ec19180790bae1f1c92882ab016500b64a082df0c5e03d44ab855b0bbe17f43c387890ed6426c3be8777216e173c9d0841f0432247c3228077245630ec06183230bae33bc03c802d03ba46cc1568bb9125d00b62eb9409019e189c135802c81eb250407a85dd0616250403b82df050607743e38f6304aa24ba07ac2df0c8218bc3e385e1062216c491383cf1afe0c1c06185d726460a0c7c780f503ba01dc1c0803109ae3d8c716891f125e0a848908319185e44647c143078bc20c1a188c5e10aba0c2e06183079a3a0bee0f4807685bf256c85687a30f361e9434d900f0e560edc4a981b706ae250216ec32d06c90b5e2a280b285570bfc60b826917350aa68b080228083005c020429789fe3a0214ac19312010a1e1758348850715744f042338c8e08ca13dc04d16c5076e2b281da84d30ed41ac425f8dee2d7a12cc05915050956332855d0c62175c99180f511060aac1508ab2848b16dc99a423b863619941468d01018508b629f8e33149d08ae1a281f9850e4ca20f0c66712dd014e8e081dd0216014a0e1c31b25ce2b5c9754191a3664ec40ee8555028d063e1be80c3260a019c4ce81e50baa063c5468f6314f6199418d805f15524944059418f80ce26740f285d50c62063c5548571016638ec53d418f8d0e175431890dd14f6019c4ce861d154d030e5c280c3166a06dc28f40c381862a943f88b94818706440c786650d321a14322862f054222140618b7d0c162a7c265862c8323063c0c88b96831f063c57c41918c6a19443cd900f0542064419188591729064618d830d170a086499f8b94831f0c9c1718b94800b0cac002818f0322425c53641918322068c5334191831e00140c888a514da070c0e8419183a2175c0c7800514d2177c3868a6d05d217bc6a69266831f07440c78a6725da019c524418f800a00845368569141a47940c78a3b0322292462984b5073207841e191571fc5078600286871461064600286870c5e07442ec80b321ba305c0c28395065a18f433f418f800a00845368687141a20f45348297031e08ac5244005800a) (ReplayFast.packedGroup 6 0xbc845800d05ee305c62684d50a8a0f9c02f892921a617bc28a875b21fe4c2c7df93c51f7210047e5404f801a017c0178c4d25ed012e0178c17076a313400684cb0126125402585330c6e2b3c14d8e5d2391012e5588e5d0e4d00be60b908b001a132c00b86431a323b8c20082ef0cc10096013802502b9005601887e528190036265800d00d6012c8458015189a305c1d2802f087201e404f864b2186013c27c82e109f612440d08543036e0be2027c0590c96013a04fc0590c961af4027c1351606064a00ad08b0c66132c325800d01b2012c00a806b013e013a060c66504f6132204fc5c500f738a435b404f8ef22eba00ac015005f18cc325804b0996417406c92cb03ed0056025908b002a003403580d9009e00bc6638d18809f132c96586210c66305c02790cd1a760562027c6210c9602ec6c384c9009e0b2c1678a88809f17242d9401589960f841f184e3258a132c02592cb0cd2422c06c8321078e013c00a8cad10be323c264404f8996012c96580d9078e4b14837804f2256132c845864b09ca13e409a8ab50325013e26586690a822f4413c827f2161012e84580d9001a192c2658633009e01ec013808d17fa012c316407b809e01ec60b83a509961c8c68c8119013e01ac32586330062030481390a705f219a457984c88183132c03d8c17013e01ac06090c10802100c17c92028183027c035800d0c963a3403d8c4d182e1b942658723074a346408c8031009e027c06c806b001a192c319813709e203047ba864b06420be454780c920da037c0b9825b0b8236d41a390ee819342843d6927d18a10306332819300f242840b5404f80f6305c1d284cb0e46346408c800d0d7a43d409b80c10062081402740c19872027e68c84cb0c96027c06080d9001a41a45fe807b032e075406482e509f6433c19f83db2275032604f807b001a030406c906917fa065c0ea806b036605ac2e08c4d045e06a204fc07b189a192c19084cb0cd2199c06884e509c64c2c03c8119013e0cfc19e89d718de05ac0c940c180f6313426586bd21ea04d406084e522f20514070816a818301ec26586bd026a003431980c127f61e4a060c07b09961af409b90f5018244ea03dcd1901b2003432584cb0c6601ec33490690192429c0ca8567164e305a064c0c9032b01ec2ec80d90996003433486331a8628e2064c0d900d616fc06487591bf5032606c807b00d617640ca85bf0eb206a411782f90316253406441a98bde434c6d041958c66132c325800d01b201ec33485d919264b6c271407b98b20654190807b182e0c8406880d9001a192c26584fb219e0e0429b849124e60f1c0de81a9258a328c12e827f225606845e841bd948241a20cac32101a20364006864b099618cc09a8c1700ae01ec0c98b27078e31740184193828a0e0c46641458992463403c40d981b244a43108ca700ce175c0068321099618cc27183ad261601e40a281591a760b3416583e3219e06a4895885f0d66102c11281ed269d05662f884c8828b132c3198d0b028a01fc264414580f218840ac406b801a132c3198c1700d60eec1d683b5028a199c310883b237e4c2c03c81599a760b343d3414580d603662eb8c17001a0c84265906901b215ec068826880d7005c006864b099618cc03581331c860a1c17582e10cce429c60e406b8996305c006864b00d6199c310883b0cb605141d480a9119a4c520a2c64b099618cc0a4930b080234ea035cd19182e132c9fd800d0232042c1ca80170c9618cc8348b270aaa01ac9f78c390f2620a47ba80c725b60564337865b080248f427d85370e8e04bc0a28193160a4e0c5a0852f16a9064e1958a6f14be436452541458ad61dac3c3856f0289056619086330996192c68c93ef182e4fec0068b27002e30e44148f7524a22e7412e406b801a192c3198c17164e41a468c84cb27f60c8408c801723d220ec0ae93570cde073c7ba81d500d609741de93b304f205cc09b8c56817b170c3cc409385622fea006cc59054a0a8c15086250c960c842658633001a09b40498031017a346460b8c1d18e62574085817700060b9c1c08679146209bc0a484fb09ea26f416a80c3019227dc9f8886304b63df40ee8b5d05663112064c5bf155d02f61518093017a032460e81970bae1894190800d04da483c0ac8a3105f10566006883b017a03241518093183a065c312832104da47d44b985d702b217d40c985bf1f863f2c55189611732144c7e2419385460a9401883e119d60da44fb41598192175c15182a1175602f40498c1d12e6065435c87c51e110326312800d282502f6312800d2826032405e909701261894190800d04da0a8c0cb84b502b2094c11785c9041105663128321001a069406486290c96132c319837505b231ba064d097017a0a8c152809300620b1c1b690530ef2065c2e48dfa817b189400687d88127003431287d90c4a0c84006826d01924c9484b82a1017a1724830836306da024a05ec0c1017a0a842658c170a86433c86082d30592100404940c98c4a0c840068d1920d606dc15286250c96132c31982bf1871003619084cb0cde032460b86890a9e43041c0800c819319bc19080c9103a217c1b993248193132c27286330cde18940648c8d034a0a843258321099605dc130943b019a05642a190e482b3132c89240c9854600a460e825f0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca0dec05f16a200245a581bd0e862d420dec1bd169a073e26f80b2837b2d2c5489395144d06d684d9137144d06ce3a58b4e83533c3c50241a38bc22f320d0c1ed158106760f791fd0045066e8508a3c832f18cc82e8c272106139a060c62501823312041c0830509065683e888283274604572417797d6137c5f1416ba7a202ca0afc31b24a105668e68fa2828b4dc445e8146826332fc11c8cf881173d8411c8f0c8113294c00480879792021c586829d03d2458c5e640879792021ca058bce810f2f240f4808701122ae414d80b309be45945e5408983d2425c5a380b309be2f2c45d86d70ee1021e5e48b7901122ae40b28073010e25aa044c0b316f218bc5e4868502be0a345cf4085931201dc0428987203202244818b17090207640984089810a261c04b8988810b02144b4897f0a5a4c144ba40858a5e25fa041c083010a0d3c02f808b215a1e7437d8d330ff2022400688ae825b0b1c6184085810602143288635010503ce00680b2811314b445f40858f3a1bec0428089047a1e743be80f3025a337c3fc88bf0a5a0054457412d811604b4045832a825b1e740968631028a19940ac91c502d63704468416b8a5622fa0acc79d0df634ca0a2d1bb23be2172096c8dd0117020c045808919ca42b2079c08b011204b43ce877d01e504b68568082810f4e640594083810e1be43b9808302b1021e04180871a661ff2092c227259d021e04188c5010614b400a88b0810704b4041808681ab0434444408781aa088406a8087024a06843f085290fb5049606a87e31082021c044920d100d03ce2e8887081ab024c0594083810e022c04480830642035492880f3049a04940b78ef081e718bc34280d51f66051415c868501e50516092808b010a0c8406a9251048e398a092c0d50c5e1a147d980f3a2f242ac2a940d581160214044866519420354624819318a9035665090e90cca02a407980d5046a01e40668d6081e7328486a808b0112321c68187af03363422041c0850112020c65091ad0579020e096868501e60514041816b0362154c0ca816d02ee04942d486e5270a138c92f4195836a1a142a9819709d206540d141978116021480d86e5007639d426c819705fe176a0b5c14501e61a14255854d02d6067427483250f7106760418145034614d433b819c82d705b40bb8d610249020e0a280f309be05ac255808324a21a143178087010a02242a68c2502e21acc72b8e4f024a09fc7068e510cf639620b5d25106360f34342862f010e02140448553251206d461281711c9e049461187651cb239342c884331ca505160a280f3036210f4342862f036619dc2ea874d02d606a41468208835306a40de416b8cee05ac3f541b38d0a03cc0da84ad251235ec26f83cd0c5e021c042808924a230940b88e4f1846179472c41458d0a18bc40388170fb643cc0a240f381e6201c40b87db24a20c6c0a2c1cf100503ce342814524a2206c0798d01237e15f41e68c1703aa065629a819481e71a14042808901e610f429a8a3111561fac43e8399277903ce34280f3146207da079c6850c5e0224104828d03661f8c3f080f30ff10826045808501121fcc8d788dc83ef02140448899111e1fa443b839b2779075604280890fd2227411e8d1526c906ce0ea884103430684699414583620c6c0de81b3021a0514296884e83670c6c042808903ee1fac0d9884883ef05e468c41d5810e022490641cf810e0214044823d0df245bc18241bd810a02243dd87c30367477c69f871a835304340a287e1108a34040428089021a08fc0a288548347021404488650fd208f40d0d0c506ad067692888170d0a1fac0b58197911e065629788a28327498431c416b9a0222bc45580850112337c68a91c6825b06dc09641598112022c2e888ea825b04b400b852b1189051638c91de825b005c46b4123802a02ca05ad313034500b63268036805311e429e40158996139400a802f2116000c049800d00520bdc02f8345153637fc7d480b5005a262449683fb02b102d61a28a9b092e2b4a014c0150996138c0178003028a024c00686330052106461083ad0702191c05a85bf0f0603160db84b48053003400a88330996138c0a28119012600bc319802914d614740918e6100464bda014c145005e00a47308377147100a600684970c8e132c19090250fbe04640068015106600c4271802f0126031481a812d005103162658321204a1f7c08c800d002a20cc01881b309c600bc0499059209200a61118341186d005626584e30232024c19090250fbe422c017800d02d606cc01487d5002a305419d81b726724b9a014c4cb09c60e548458003023200a420c83ad070231ac30f864715a20c3c2df84fd0a7e121c062416b8642007400a838118d6187c9dc819d0899056631e88ce828b422c00684cb0c32199455d8079182a0d144a184f9036e44aa049d08b001a132c3218d19002e3b8c0498665068a4e2a049cc172116346400684cb0c863b8c1c08119002e0c8481287df005e18cc049868526ae057400a8a6b1eea031c091828305550326845800d05e903163c180c3018a1c1c551846d18b5024e190826d005e41ac518404f9dba380c0a08fc080970bd47e1402f801a422c736802f001a013c0258021182e0ed484590d30bde0bd4683404b8126012a04fd1e704c9024e0db804f809e) (ReplayFast.packedGroup 6 0x185413c942f1902037436087e701ca32bc94940ad81e22e8401e862f05e234d431886130cea1844336867300be2a6c05693e124ae1f9a079d1f10c5e0bc431881f3198626fc4c58d55065234d2078c60f0c2e18bc8e1827904ee2a3a072c62f0c6200442e48d91186a1b14149403d8c6218bc2e0803c818718c431985ed130100f601e862f0bde434c6ce403d8bde367406185e50bde3674318803d018f1784601403d942a00f466b40c38c6617bc6ce8afd0c6217942f0832b18064c4c31a89a513fe126429a8bc1018e1a7c8bd401f8d223182008c011002e039407880110186007c0248ae0803f007c0a7801101ca1a148df80f28187007c0a8801101ca206c0a780110b6e17fc06141518022039440d801f029e00442db80c321262ce200fc01f166e0394008814f003e03c40248afb064e05444e6801f002203c4072804915f6056c5c34151864e3a9c0a7c011029e281c00b8a230582004407286851b5e3d7a0a7c2c10022007c51f80e50d0a4e64406862f212e4e5c8df800d1462132c62c828f0832058c54f88a681cb05840088017029e039400f815f02a22bec059801100d608820a8c1510166004407985b71c9214cc5b740f381e6014406140f381e200440ee93e301e5057e7b181dd0166039400f80f1002207a40f280c327c601ac4e641518022007c5c780b301e205440618f8f0776318c5b84151800a07a42b68787161217f2072c20701ca053e599852b166103ce0f480c281cb03cc0728329002202cc002829b01262ba44e540f381ca0ca48a083510e521a6c2a3860081cb048c4ce818f006a281a067cd4d03ee1cea024c66502bd007e008801702a201241798049019e03c4008801f13563b3c8e589b6803f01240788011003e199418c92510245007e15b80f100224e5400f80c30646359c03381f924cd012606780110092039400b89b681cb033c0798049200a26aa024c5e50b1e03c4008862f029e0c8433c85ef0e76353402480e503ef0bac9cb414f80221a1409140f3819e03c4008862f1d9e2e444db8a8d19ea1a1407940cf8bca399c078801103fe3b3c0fb85e5029e2a3415085fd0f0e1e1437d900f257e47dc10c80ce83ff07dc0a78b910bca004470c85fd03ca063c3c387890f0a426c374900f226e0ab491191f715c20a640fe8323253d07de0fb85e50c76004450b935f002e288a0fbc0f100223b3c0a8cb911445053e31d81ff0bca17f43c487850e221ddc807939f0b2e450c30483cf0a6e0892078c0f1029e19bc008862f047503c60788c44829f03c41038a23142e0cac19382e281e307dc06185d5040e03c4596852f166103c633b866903ee030c2ea866f20d6272433b80110cd207dc061814f0a661754337906b040e079414780f12572063c7218209237e15fc2f78b991e3d053e33b866f0cd207dc061906b002217545ba88790bc21fc40c78151054222445b9814f0cb907de10682070cee087c4db81eb167217849d690710532181414e876d03ee2b8210fc20d006a273c2f089911a39082618b866281e3272c27b8b3301e20822106c5d917ee2762104c2210605081e00b8010816b4da40024011802202d40db90ad265e41ec59c40b5824602d40618011215a1e7484d81610166088410484690776081c168852b1a2246740c2420980464674181420788d20eec1688d1103ba46cc57a4161a6c6001205ac01102c242b43cd900f0f461a6c05a89cf076e272a0b0c0f30e8500460088b770a5e2e2a008c011171614b400a8b808023081c0b08010840f2e2c2969305170107de3bf87b3252e38e20ddc82b0eca3732045c08b1cbd02be0f980ae835706ec0d5836117261eac69041e785d200120e7c489043906d63268388831f063c50341b3843e43c20d0c5bd27a106760d0855d05420c4c3328631033a081a0cac867036606d45a68115037a2d44856879d2136079c0e786310aba008c0ce8a2703ba07b48d98ae30cca0a840ca41cf839e2d2a0f3c115039e019c5a541cf944e06f4a058b50837b06d45a681cf037a02ca0eac6591c4906f60de8b4b0d0a0754597862f022a436c5a7898d167507565138ae3053a02cc0de8b4b03d2458c5a741bd836a2d342db8232822b07540de8b4b137206d45a681b3051e079c51381f3022a334478685bb0dce0bac1048b2e83ab06f45a589b911aa2d420dec1bd19ce2d420dec1b503aa2d320a7c55d258e0a842db8649029e35c42d88493232a28dca0c414f8aba4b1c15086650c62192416583151862041c33b814f1f1d06d62f281bd16964cb45a881b50b1e17bc0fb820d016608ce0d982238c8a4f42106c1b305d616f405993970e76108a0fbc58f0bde06f45a5932d16a206d46a68423016506d64dc81f715c617f40da878683ef0c6c5a781b3054222420dec5e50bfa1e1c3b59287144d06ce0de8b2f03ee2d340d98b510c5e088c5a5855701661a1410685e521462cec86d8e191371088e0fb8b4d152207fc1118b3b03ee2d340de8b2f070a1e243bb8711152218fc24e849b0a6e17942ca85970c120f3c112d2370585088e0fb8b4d00ce26e454886fd144d08360fb8b4d15220bcc57141b383ee06cc5a641f783ee017c5a841f783ee02ca104c703128907de31781d516961a145a78a910c7a06f459785590bc2428c59d81f70d0626e20fbc5d921b629fc1d941d59586)) (q (ReplayFast.packedGroup 6 0x4204ac97d046e02544af8067012e25e204ac8f9087a00544af853512d502064d089dd01aa23e2034c34f00b2191404a80a5273201a40d08011016223e41478073019e277428485351bee02044ea40cf80b24e6432281a10fda1a148df813902c609a460b40b1802a0294034806700b2108c32281a10d0a46fc2f780cf034617845314069814a02544f58069002a2e22034c32100b21a1425380691631029604a80a50246016405880d180120042058c25513d1029604a812313d5025604a80a5046e07947b18221163102960528011015b002402c40a5816202b419193a9014a047472480b2815b02c411b834f051e02b47c340b1846e01642de85b700220294056c221064e09540c240a5a75230ec25085e517c9025602c93990c8a02540d08011014a16dc05681e5159502b65c8897a814b206c02c409580b2151411b8645069e0a3c0528011012a4f42052c059273225e411b83e7272e07cc54e406f84422c0202cc06f00b242b43d2872b01a20d5c5ac406f80b202b40108635014a0044037932f065602c40f482b319d2360c0858227072a0e640fa8bb0816302c419540a580b202b4052806fa15a1e743b5856912c641c403782de814b029405680e50656025c07040e580b202b4856879d0ed648ac058d4171639029602c80ad004242b43ce877d0ad20c4c674928d043208a4113816902ce38e4052832b176214d400a8086815b02c405681b700b203942b881dd055202ca072c32b01a317849968058815b02c402c90ad0f36403c3d1869b01a206dc11080ac81c3016485687a30d360cac523835306c903460db805900ce03449978bb081a30164299932f17cd030e2998a46816301649978bec815b06141db8b1c80b3016497b81b70161016600f805917de019c2ea80ad0cca08846e080b196b605ec5fa40ad93e22fd458f861d14c9016602c80b1015a2c7c4f88a65053a4eb45fa40ad8f0e02b405481d8815b030c056866f19962fd2061c49910422fd2058c09717e9016602c8a64815b007c146933317dd026e1cd8010805b15a401640958b7a2e440bb40838b7a088a037c9ef26262fb2034c01f21b501660f4856c808707a4303403d803e14ea01cc2d10abe15841e081c28067025c0ec401f80b200cc33a866d0ce62ad40728033003e01bc307861517ad007e019814b0066184c00f806f00721024307862f0c6200f433984110b8216d408180690cea22e42358265006e010c3a882cf016101a60378033007a103c6964059807a349a00fc03300b2131400f811300d20164019803d0c6219d4317867319a61a4435d8264803f01bc03480590066183c30a808308124444019803d0c6219d4317867311722ad4132801e810700cc55a8673007a19d4041826500d218c4317801e8107020c45c80328107016401986750cda19cc0aa81fa80d30164019815701c200f431886750c5e19cc034806f069a22e493e82f90ea211ac2088d9680df01644c1803280d301a402c803302ae020c364806f133d020e0348059006613140ab803d0c1e19d433986150186060427a826504ba124c14086b880df00cc307861521c21b22034c5dd0a6e47e202cc1ad00663524204803301c2183c30a93d709f501561fa801080670154339803d0cea18c4019806903e609843bc80d1015a18bc3198d23183233e466e8d0f0e6234b42e480591a2e02a41e540598b1e00f431783df1a3611c460d84250e7e04ec34a82f5056e43c202ac0ad007a18c403781f30396092411b8cb900b201546918c191896345c634844707ee20c40a18d2680df00cc034c03d1832039c65f4039807a34b2019c03d0c6218bc01985c11a5900ce2c780ad007a19d43398d2d1a4630642d2859f01ae346c69883f1006600e4625809504ba4f846878069059e344c64482730312020c03780f31a2d025601e80ad0b1e306469685a51a36167c6988d230072312c0198cbf1f2e18c431780370d2208bc21e80ad007a348c60c8d1b07e200442c7841524f6347c8cb837f0e7236549978428807300f46968d2301ae00cc65f803907e218c433a862f0c6619cc04a8265006e1a44117843d195a026c098827d035602ca04dc09b053e1aba019c03d0c6218bc07892dd039207cc68b8033189608dc19c40f3a4f6347a078c05925b9039e1088cdc815b02b43078615257902b606880ad0c6218bc62140cb8bc22f82056cc351b2e0f7c33a866d0ce6004405680cb00ae039608981fa81a300f46648d2c819718c431983ff17e102b61fc8d6a808b1784595403d815a011430b803d0c1e47541b180ac807b00f430a80cb0b4a416c072813b008a18cc167813501a2330c0078c6c81a3032c318862f03ba17240228675015a0b3c073803d0196167c6a58135026e039410282770c5e18cc339829101a223a4052822f1a8a17849f640e5819600f4022820504ee07f405686310c5e03c40998137026a021403b80e503d2077403187d1045e02942e440f1807a032c2d2861520b5039638b80848197039405640b18c6218bc0f980b0808b032c05686330089032e31880cb03e602b4317863305ea330c3488063004222a42858d44819703c4056828b0512146431980f3019623a405940f3815a14640d2887281e302b4318862f0b9203961b68d48815b02b407880f3174219cc33a869d23e218bc01e86310c26) (q (ReplayFast.packedGroup 6 0x1c5418885590c6a17849c48e3910b227d40c681c70d261494007413793f61874537413182622d940db92f08263003c098834f006d04c600a8130826b14bc00741338bc20d449a187250e52180c3be869b088104c62968bda824f0c6496781268247175c18c82a103da08a49a78ce90405048623d82bb08dd04762cd85a30101046e0c580170b91045e0aa875882271b7c20a801080a7014c8d941018efa1dac2ac850d21a1007e00f81008223007c12b410f803e0782081c01f14f903fe00f81d681e7007c69c40f1803e34ea073c01f0b41039600f828c81c3007c4cc40d5803e16b2068c01f114d033e00f93ee8187007c7d940bd803e3092058c01f12ed02b600f8a748157007c3e740a5803e0e3204ac01f1919024e00f8b268113007c33c4081803e18b2035c01f0c4e204200dc0190036159a034c01f0c96427c3164059803e3702028c01f20a207c42e381cd176500d600a908b006a004402f8051065601dc28986550f461a6c41081b70169014601a805100be077402c810b021d016681f82b4806b4c1401a4051806a008c0a28dd3016500d601a805e808314ac0074035835e06dc010864d24e217240da400f80a201ac00782ef006a40c402c403580820044028803500b201a45ab806b128e02045a9850f0942179404493971ed5022632c811b142101a60208011006a0144035894701022d4c287805900d246fc679866f27c638a403981d4810301640358051001e358a035c051006a01ac0d88b5280d7014401a8059211614c40de4069803e01040088051006a2d5402c8069037a0e6c035800f152618f424e84a1167a2d4c342828d15ca0cb433f8b5880d3014401a806916a901ae028803516aa0164020801100d206f41cd809480d3014401a80590126305c68c8a2913760e541354051802e0162007c059002e01a40598041002200d4028894700d22d4c287800f145221a460b80151a320e549b589bb02161cdc6c5826916a901a600f805900d619149e88069006a003c0208a2910d2305c26580151a320e544dd810b1b162d543d0930513a602241d69273270a34ea035c059006a01040088051128e01cc0078b57037a14242f293970bde389a034c03500b201a48f48b5280d3003c0208059017a00d4007886900b20b5c41d8c170cce09a2028c01f006a01649cc8b5305d6003c5ab86450082004425080512062422c0998667037a140416e85e51f8214dc07f8fc680a31e6402c400f806a01640288b550b6e366c00f8059006a01a40de805116aa0104008855d0b6e28a4322894700e604349cb86b71b7225dc0078bdd048901a601a805900a22d542db86451c924f4459f4051808200d45148869002201640288b532732251c0f48d3d037a305c08b8395032501460208035145200440f488b516b1010600f803500b2005c43480ad16aa01440348b570b76137c1ef886b1b362d4c5148041037a251c08681e90a0a3afc0078f2c80d3016401a8017015a2d540288e19137601ac034405180a2020402c8017006a02b45aa809716b1020602c8017006a02b45aa808116a62cf424f8051012606f41ce809587222d62040c059002e00d40288093037a2a4c0568b5509be03545ab8b3d0bca0e74090406991020354059405180b2005c01a80ad16aa26ec0288e1916ad014626f8e73016500d60408011006a01640288a5f00d2282c1a78329012a422c529913f14c22b0c2db8005094214040ac8ffe812b01a41a780591ac600d40288a5f000a02545298c170776030a04ac0352551020601a8051015a297a034c051006a016452f80d1006a01a412a800480d300d4040805114be01a402c80951586298204ac5df0bfa1e3c39580350662286418d889080d300d4409805114be01a41df8a4501130eb41e0881c80d300d41508a19054a0a8c314862b00a2297c0348d530b1216149f286770f1a02aa034c0351026014452f80590b6e2984652899500ce114452380690691020601a832a80d34b2c19a4051806a02042fe87870f1e1dac3958331143201a41958221012e434400a8051148d01a600f803500d2282c02c80810bfa1e3c395833114321e1480787870efa1a141468a4701120cac2ac8111214602945304089806a02042fe8787132a258c1204081806a2232034c035043501461ce8a52808707a40284035806a422c01a81b1016500d604a8545016602c40408069006a025402c80890b6e39242998aac806b010c01a80950a8a033c05880b2819f01a4067409580b20204034809501122b1434291bf019f2e445644095816202cc04080590d0a01a41a78d5e810300d4021c04302460202044c069158d021e28780108103010c4f4853113ba34640859383044226ba021c081008627ac04a834f010e27b44b181f3051e39fc45681651e32042c8af40878102010c4f58059012a137c0c180108087020404a80cf00d202240088015010e14240214089812a033c034805909be035400a8089021a07a473f88ca81ab02a42ec8d7b095a10ba067c059069e358a040c01f069e01642b4806901021a140678e2f00ce175c0be8cf50455033e04080950ad201a44d080cf01aa2772067c0590d0a0bfc8df8b9a810315a4034812313420204058cc291111025604a88f912fa02c40f588c301ea07644af8535253225aa058c97d00d21fc449240a589be) (ReplayFast.packedGroup 6 0x1a140f98d192732046460b864b27a2295c6cf8057072a005c08584cb189a0394305828f0156023c04880bf18ae038e2b787dd1012225c40240ab875220740b180aa80b3016408040a78246362c0024059836e003c0af852b032500e609880a703121ef40c0403389d6044a000c033013e0002019c09d0066072c01c92e300661994110805901c6055c446815b02d24a6a071c0e303ca00d201cc6290071038e01986650392027401981cb001e038c297816102ce4ae40bb82a100724b8a071d305013902be17a80ae813b00cc11080e300be02720b4c1570652056a071c66500b206d204ec00f0a5e059c01a81310a5e00640f5852d253205ea02fc66f0066017a01ac1c300660c6c09a8169051e045407780370baa07342ae803501c61f9415081bd013a0bc4184886e81c700cc0e1811501c60c8c029c3510e521a6c02985fc81c700cc0e1828f022a038c04e82f110dd038e18d830d0066070c41780e2806b42f401a41cd80660c6c0e18115033a44fc8e58323039a02720e1c1b703850736150830d204e038a000c665016601640ca86e1000217f20e5c665003a072602c8220838700cc11041bd8eae353c2c541b5806e00ce00a800f0a5e14b400c81b5026200cc0bd41af8a5e06ba0dac00f00ce14bc296801502f506be296817a80df01bc15740b7816e0e5a0d6c88b0bb506ae1d283a90969069667d82f683470ed44d141a18cc602140d085e31c0e3f140a1854d1d463f24814816d1f7a003c2938efa83433f0c9b58e0701e63f120afc52b0a5e057a0b2c64b00450106446804080eb0f9c03a401187de00420acc3ed002105461f98010829f0fdc008407180e200420a5c3f9002101ce0398010828f1424008412789420042081c3eb002103ce1fd8010814b029408140c18c320302035c62300d503ae3238d4681bf479414340b78ad202da06cc53502a1032e2ae86490045010600c81590196056c0db804103a1032e9af83270c0a0c0200dc01b0101031e0f289b081430d0c075406f853a0a6c06340198196005400c813502c90066065806f029e049c460801906460c9c19480d9028e0c6c0ec805f280e037c098866f0776482a00cc1270196230400c8c4d00de053c9d4849901e604c448c83bb0baa41e4050906f022503ce037814f01e60d443928cd10655032e007852d0295000600080ca82630004098404580020112057c001015d0216000808481db0004076419d800212da0cdc00115b1064e0008c9883230004551418f80022a6a0c5c001118d062600088de830b000485f4183800222820c0c001104905f60008aee82f700045d4417780022ada0b4c00113b5059e0008a5082cb00045e2416180022d120afc0011775056e0008a3282b3000451041578002284a0a8c00114b5053e0008b6a829700045f0414780022b7a093c00111d9048e00089f8822b00044e140f38002280a077c0010ffd03ae0008ad481b3000459540c980022c2a063c001151502a60008b14814f0004430409d800226a2037c1b700020104600405f80020764999813080a700042f08a02806b17541d580ee805b179406340238cca0a8404040218a560012000c00100a60084011855d028e0774016805f215a1e7484d804103cd008e007802100a60aa40ee8001004642b43ce909b0069008e029802d0002193411080c9004500b6010802d00a5017e0ce822080a70004059402380460c7c000802104420a840918a55066d008e000805f0042008c06c80b2806b14ac0f340238c6a000485687a30d361e7484d879b004202cc0298035013a0ed40088023269a0012011c0210002014c01181dd0ae201ba04ec0b309ce1304037819126cd00d6010800100a6008c0ee90ad0f3a426c08582b526cd00ae05d8665033500060108053013a000400881b7265e017c01181dd215a1e8c34d832b0ae21f045a1838516ce06745764001813a00840db805f00a6008c326802b0966175c19081b70d3a192c00090ab0b0202642bb83931b761fba015c09d004206dc02f80530046193405385d7064206dc34e81ef03da00042c0857700561fbc1c984d113bd00ae0d8802a800300d400040a78bae16e432482972675027601080530046077404e80a7265a177476b90ad0f461a6c30091db265e1e7437d84491781029e04e80530042008c0ee932f0c6a1c148ed81fd11b227fa04ec0530042008c0ee8011215a1e8c34d86eb265e4e9c10b80730362259a029d0ad0f3a426c010930500ce003c029932f065644dc296907b1626146c08a40538042019c982800f265e14b44f2402180a606dc010932f00822fe2029c64d006e1c340a7805f215a1e748dd909b00a6052c04e80a72316019204ec64d029e176433280a9064201940798779013a49d400a92ae814f1764190810b014e0ad40ee81270a4208a40758b60829f0084007932f0a5e2ef20a5c021265e2c92080c00d006d00d60d882f8805b44a401a4021805a0054010402d805a027e296800e805b00b404f932f174d027ea0590ad0f3a1e8c34d8101065500b6a05802c813b19941908c4d20ce02a485687a50e5617640bf800f013a14b40a5409d82ce05a405483210bb242c404f809c829702541ab8194828b21d461c402da15a1e743b582df03ba1df419580210ab2174c8684021805a0084856879b201e1e743be82b7069e)))) (q (q (ReplayFast.packedGroup 6 0x11402082510076093c01f8bad18ee2824069804700ea04ec9288b9c808f005c000803f006a16f402287790b764f6475d901d1d2201041218e93038a094401d8ba1046e1a8435186ef0d5a48fc3ca81291d6501167458e990002005c01f80350b7616f4006800527b207a40168eba8083005c1478e98806b003401a80b2807f3ae475b803f1d5605446d98927008100fe00b80411d7201146d98047007e2e8474c4047801a000475c85a51d2216dc02080451b660e049579184808b00041c08cab017631fc2db800d0ecd010674c8ea900423adc0a58ded1b6500260048000807f3adc0a581511d5231fc7554039802e4eac0ca400585ae001201bc017192d00be7ae8021042238846338f9e800b00149d5802e806b206c000402f802e0004017802105d6065403b8035028e01cc9cb8e1e806b000400b8685107a154c25f8a2e805f005c4c98020804f118405e401180222c6a010c00123d2009200cc00d095d005e00b8000802b02c45ee401380f212349624001801a00fc00c8013002a00d4000802102f6061409940218bc2004c00a8035000214d406483271875005600a8013832a0004009401580020054010834b015214d40644015802a000600c800100ce025c0984001804e0004017811501da014a017c0190c3a0102013c00102fa0114733400180be0002012c00d0165008e39b86210b76190438780110e3e40a403c9113234a16d2010c09d0002003400785d5035d005606c8166802714d40b0400d802a008c0f9801500260084012800d004600bc01b8047007204c42658027072a139c085860d0ab20062023c127024500e60938004806f06e42e480ae805f422c00a802f1a31009e0938026805f4e74006801305ee305c011809d0072009409880210996042c02b8127014e06840c783450b7e3ea4323820f01e63b8c4148dff0da23dea012c02f004a004c0118021001a005404e8037054e305c0db845d089e48e40668943001e08c403c8cfb012a0dc4295808b024500de0098023002a00da017c013001a00bc023815b02d24ea2023c0130046305c1ca8d190216008451c8131001a422c04e820f00de0c740ce402f804a00840624025a116004c00682f5004a3f0a013c0050142048a012c013004600842e440239a324c1460b80132116008c010800d0b02160c012804b03460684720807b034900960098021001a00940c84023a2c2004c84580850042008c006802f004e0bdc25a91610322013a013c013004200bc013800d10663cfc0c884b52116008c023404f9dba3f040a080031c05011e042813905ea013a017c1b700260084011908b004e0214006834505ee063c3ac8ad2804f005411080130002305c2be802121160034012c2f50341008e0068496804300347398013005e44a42e08013001a422c05740138026346200ec0f31ba1004e006864321160c1c00e8013002e132c9fd82ef00fe13243cc80cf0b86169400a828f18a100768458643002e00341838c1708020bbc3cc40138026422c17f8643001a132c1f24013a116190c00b800d237e16dc2ae820f0cde199c3428d1921d616142c380250025003600e8021004616dc70d8c170042008c00e82ff05f616dc266800d002e0a3c26583c1075a15d40b188d3004e43f4034865f0049008e00e8021002e192c00684cb1036366c32d866f0cce326c9808c1727f6009477c82688043422c00e800d099602140118c17076a4dac02381b70041011e1dd83ad076a068c0c8871f008e032c2ae80ad01fe2bfc0f8818101de066c0f28f0a808f06442e380731c41008e00e84cb078233f2010c021023e007401083c109d1008668c81192116008400e800d0996008c2348f3f00fa077417c80c100a1008e00e8021182e0eb4023802311a5011e001843916fd008e0c58182804344a400ec00d00b2005c010802310321fd4436801d19e23d8c42b4023801a016400b8023182e47a45e38d1900ae132c14781630156011a011c02100b2005c0118a2d001a0d5c394869b1a3208841958a1d010e200452081368047008468c8059002e042c00680230442023c14780bf03bd023e68c8059182e024400680230442008400b810b011e07cc52b80bf0db5023e01180b50c96132c00681971a32016460b80570442008400b810b051e02fc7868659008e0224520808f1ad102fe4df9383018d02d632584cb001a065c68c8059182e015c01180170ce205d441d804714820e1c2e18c4d08720a3c00780b50a561b2a05aceed0a463c52011cd1900b2008c31080ab948205e432593d1001a49442e1808f989a176a011c00d00b207cc60b91e9178e192c68c8057002e042c2658023008e1b6c4df81e527064ffa023c64b011d00860108559008e0caa048c0df0121023e040806907022072023c0210c12346408582af0e121dbc2ac8c17072a011a010c08f1a32305c1ca8020810f016460b84cb0c96021c62683a512ba0204333883b0f0210e420080f0810f016460b809100ee001468c80570c96132c3ac80870e6e0204151881d118206ac05a81491f81024672194031b36100408740218216003c2b78020811f346402c8c1700ae0e5400b810b0c960034265868527324f448f48d9f14ae04640f9808f02920e941928401051e05b40bc853f09f610d40b18747195203c404487d501c606b2047c00d00b2) (q (ReplayFast.packedGroup 6 0x169401780051f3a387c7ad9001208602ac049877500e601c46c68fd3016e10cc0a68ff90242005a005c013009a003c02a800509b600e2003c7370e3e015437f40018042004c0268983000e00048378b7e800f0104010800d00260134027800700ea030c12c8031001e260c034807d002a009c00c800b059e004200cc02100fa00c40318019003a3c62013c02100d2004c026807d000e003400a8075009e009c555800f07c600a42338033261a038415080a5011d00a6003838107c64332003c021002601d40618031001a003c0268983009e044c2d2804b000d003e00680210026013c026800f01d202644c1811b078600aa007c029090a00dc01080131cf6013424c8983009e003c0f9803b1e32052c6e8400f8042004c73d8499009e07cc01d8021002601344c1816301d21e7c03a8f1b1e2204ac22d8f150112003c29381711dd900ee9d5808680530084009804d0f3e260c034884d09fa48f41679247197600ac0108013009a1e7c034884d00fa48f44c1800109fa0b3c923804f00ea030c0f984f509a2003c04e84a9219a32ec2a2801508b602240b880290076011c2938df91e76084478d404783e63c5474b8df30286018a01dcdcb02a23bca014ce9b1f423e640148ef680030084026873700021bfc081870e806f0084009804d1306013c03a80c300ca2dfc3bc90cc806719dc17e817e8027003403480468017002c019804f002607cc018804d00da18ac01b813f05ca078c01d81bb0be601cc6e8806f27fd00ee010831b025900de0108013009e07cc01882cb0615002e00980210062013c0f9803b00160c2a019c021009e00ec03a801300b607cc046816f01b6009c75e80bd0212117c08985a500660f840684033804201f46e680330aa600da02dcd19009a013c1e18013016607cc01880a7043a044c2d2830a8027008403a8013018600ee39b8c0b0da500be026859d039e044a009c03b004a3464026804f0786069c19080af046e01b427d84f901d6325421c85a50b3a05940178083002601fc068824b049a016a017c04d009e0f0c039804d0b1e0adc03581471b5200e402a802f03663772035c13d13e606cc6f1403b804a0c8402780af0076029c09286b28077189c036862306420094035817f0076069c859406b80420094190862300fe013c03a80af0222028c12684a300d501be193808680971d3c0f9403f801a017a01dc107020a0202017c05501e62702016c08f016500ae015802d1bee05647c8402d8206052c6f8402b9bde3e240a88f8c800f2a5c003805501e637ba003c0050072136c003402380ea0082008c02300222a5a011cf9d163605446fa400b858e0472002c025000a00ac01d800b0042045c38f800d0142045c011811300de497c9398552804701bc03d80159c7e15d400a400b801a01bc034807b0152163c01081170e3e0cbc71f8113007e16742d2802d0aa6002c0198e231bc200bc073827100460adc0b682c91b9e080400b403f804201bc054832f00d201ec08b871f02261694003800b1bea00c4190807e805b001c04a8f8a805700fc01d4023837e07046638dd4802f37240a58ee68017052c75640079c22076c7a94005801a00ec55a80071bea005c01d800b000e024c02690411c460024016800503d2012a005c009001500660318f16802f00ec010801702aa30b445c80b9005600349ed84af01fa03ec10580d501ee416a00bc03b000e00340048df50042005c026806904ee501400c93e100f619bc3388031012e098a00cc021002e09dc042832100420b2c163807d009a1c7c00c401784ee467c105807d095d000600b8023000100ae00b802a815f005c0a2404980920002056c017035102ae00b8f6c815346fc00040a7845a0002050c0170e65027600b8b8c812f005c06e4095802e2eb2049c0171741024600b8f0080cb005c032408f949e0002045c4230001021e00b89be810b005c8224083802e341203fd251000101f6175800080f7196c00040758cb20002037c685000101b6322800080d31904000405f802e065202cc0171449015e00b8a2e80a7005c5164051802e252a027c5b7000101362dd8000808b005c5024031802e0a3a017c01705dd006e00b898e801700840068153065e00bc79540078002002c0034019883a000400b827701ba0a3c102864527a2015c6d5809302ba3be406a918b01f2105c9e78f688017000401d80210b7a16ec022804d05d6002ca02902703a60b3c16580191e2e3d9c7c2801b00c604bc12d80f502e6131a00cc2770032082a00dcf9d02823b52005c001002e008402682eb0b7616f432b800b1e6e3d6c7b68051009e05040068ecd24be12bc07b82c9003600c2028c00100420bac0368dab022613b462f8dcc809f000400b8021009a0bac03b85bd0cae002c0678f0503d24eac4a4404d802e00840a982ee808b00ec0268001042216ec2de8045009e18043c3876b05bd013e2f38a0e808b000400b85bd00420bac03b800d065e01145ce8f16809b0844025d1872195001e0068006808f05ac000404580020084175806d0d0a020c19785531e52050476380f709e22f740894041802e00844c98024807f054c010403b9d32000400b8045007e00d42dd901d1d22010412782430b7a00849ec8ebb0ef200ec6d984091b6a01340cc8eab04f221ec1758591150e3a9201dc0170002) (ReplayFast.packedGroup 4 0x1ba4009877704223f6419540138022014c01a804f042e084c03980ad000a01da008c00d00be026c00780910ae61dac3c387710dda15a40f980311e32085c0798600801f08dc0078035009e015c31d85e50656156c2fe87870f121e1434d877d0eee403c951939f0b2647dc33e8045079e063429b81c7218213043c8400f801a014c02f832b001e026c464400f8656014c006805f006a008c02685e10642015c2fe87870f161dac3be91f7033e27d41918059083e01e401e400ba4320ad426c84dd1e3230247c6400780e637da002c07d0041000600680210002003c009804d1306013c2c783c3005e044c2d28599000e00140088015002e00c482180ab01261dd413a823704ce10cc0058e091bce27040d982b70576007c6e2400b80c203cc7f28fcd1ee63f7c0e285cb08f606cc038800a802f37bc0798f8a802b3d4c0798ddc80230014009804d009e00041e18f8d0042004c02689830002013c1e1802f000a3fa400781130b4a3d541388fe31c26035c02e84750b1e00c482180ab01261dd46c782371f9e07142198fe10b9606cc005c3331ec900160108013009a260c007804f00020f0c08985a5005e002c002814f1bee378c7138031208609d411b8de90866071470e8563279a48fa002c0210016004c027804d0002260c00783c30226))) (q (ReplayFast.packedGroup 3 0x2a001c001000a01cc0128035009e004c0019397000e00c400b818703ca0a746e8800f05da0122003c001006a013c0098067026a0032001c005021a051c00380310005001e0a38025000e0002006c00d174900660068970802f00344f14015801a2f62007c00d16210006000800e800f4e5c39b808a80073a6c00180068027027c2f2800d1cce017a007c5c300690016002888d1ccd0016002800f0023013401a400f80ae003c00d8005001238640294005801a003c0088053006a013c02b803100be23843c487850dd2403c8a1853700260854056800500ee051c00391070059004e0088053006a013c02b88e10f12) (q (ReplayFast.packedGroup 1 0x12001c009000300940d88001006a013c0098003000e002c03389648017004c0008035009e000c29a8018800f004c0028051003200d401888ff03ca) (ReplayFast.packedGroup 0 0x40088013013e000c01f80150086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34599 : (runProg 6 (evenMask 217) (s34599,get4 s34599 0) p34599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h52 h56 h63 h64 h78 h80 h84 h90 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4254 u90 90),(R Z7845 u108 108),(R u1 Z3 1)⟩,⟨Z943,Z5305,Z943,Z943⟩,⟨Z1847,(R Z5848 u117 117),Z1847,Z1847⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R Z6841 u28 28),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z4488,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1171 71),(R Z5423 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z6172,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7044,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4780 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5534 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2253,Z6468,Z2253,Z2253⟩,⟨Z3534,(R Z7490 u24 24),Z3534,Z3534⟩⟩,⟨⟨Z705,Z4883,Z705,Z705⟩,⟨(R u65 Z1689 65),Z5670,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6656,Z2602,Z2602⟩,⟨Z3806,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4299 u90 90) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1047,(R Z5338 u90 90),Z1047,Z1047⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨(R u121 Z2958 121),(R Z6876 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4548,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u121 Z1274 121),(R Z5446 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2047 56),Z6244,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3351,(R (R Z7133 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z490 u90 90),Z4802,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5566,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 Z2300 46),(R Z6512 u24 24),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3613,(R (R Z7527 u28 28) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z5214 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1735,Z5710,Z1735,Z1735⟩,⟨Z2647,Z6713,Z2647,Z2647⟩,⟨Z3861,(R (R Z7727 u24 24) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4371,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R Z5359 u90 90) u117 117),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨(R u46 Z1926 46),Z6040,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3046 121),Z6896,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4636 u109 109) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R Z5469 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,(R Z6360 u24 24),Z2083,Z2083⟩,⟨Z3390,(R Z7169 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z555,Z4826,Z555,Z555⟩,⟨Z1590,Z5602,Z1590,Z1590⟩,⟨(R u107 Z2434 107),(R Z6550 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3651,(R Z7588 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5243 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5743 u117 117),Z1758,Z1758⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6754 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3990,(R (R Z7759 u28 28) u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4416,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R (R Z5392 u90 90) u109 109),Z1126,Z1126⟩,⟨Z1969,Z6114,Z1969,Z1969⟩,⟨(R Z3121 u108 108),(R Z6983 u24 24),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4695 u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1391,Z5509,Z1391,Z1391⟩,⟨Z2171,(R Z6410 u28 28),Z2171,Z2171⟩,⟨Z3501,(R (R Z7255 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z621 u14 14),Z4852,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1639,Z5638,Z1639,Z1639⟩,⟨(R u121 Z2542 121),Z6604,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3752,(R (R Z7633 u24 24) u28 28),Z3752,Z3752⟩⟩,⟨⟨Z869,Z5271,Z869,Z869⟩,⟨(R u107 Z1805 107),(R Z5784 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6813,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z4199,(R Z7804 u108 108),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4264 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z964 u84 84),(R Z5317 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1854,Z5956,Z1854,Z1854⟩,⟨(R u57 Z2946 57),Z6848,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1210,(R Z5427 u117 117),Z1210,Z1210⟩,⟨(R u71 Z2013 71),(R Z6190 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3306 126),(R Z7084 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z436,(R Z4786 u90 90),Z436,Z436⟩,⟨Z1485,(R Z5538 u117 117),Z1485,Z1485⟩,⟨Z2257,Z6484,Z2257,Z2257⟩,⟨Z3568,Z7506,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z722 7),(R Z4899 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R (R Z5683 u109 109) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2610,Z6672,Z2610,Z2610⟩,⟨Z3828,(R Z7705 u24 24),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4314,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R (R Z5344 u90 90) u109 109),Z1054,Z1054⟩,⟨Z1894,Z6008,Z1894,Z1894⟩,⟨(R u121 Z2962 121),(R Z6883 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4564,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u121 Z1280 121),Z5452,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,(R Z6256 u28 28),Z2058,Z2058⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩,⟨⟨(R Z517 u43 43),Z4807,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u63 Z1560 63),Z5579,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2321 u61 61),(R (R Z6520 u24 24) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3617,(R Z7557 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u80 Z790 80),Z5220,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨Z2655,Z6736,Z2655,Z2655⟩,⟨Z3868,(R (R Z7737 u28 28) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4383,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z5366 u90 90),Z1108,Z1108⟩,⟨(R u46 Z1939 46),Z6056,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z3059 121),Z6900,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4650,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,(R Z5483 u109 109),Z1370,Z1370⟩,⟨(R u57 Z2102 57),Z6370,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3417,(R Z7216 u24 24),Z3417,Z3417⟩⟩,⟨⟨Z575,Z4832,Z575,Z575⟩,⟨(R Z1603 u127 127),Z5610,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,(R (R Z6562 u28 28) u52 52),Z2459,Z2459⟩,⟨Z3665,(R Z7592 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R Z5250 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z5762 u109 109),Z1762,Z1762⟩,⟨(R (R Z2718 u84 84) u120 120),Z6759,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4010,(R (R Z7766 u28 28) u52 52),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4440 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5398 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u110 110),(R Z6126 u24 24),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),(R Z6993 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4714 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1427,Z5515,Z1427,Z1427⟩,⟨(R (R Z2188 u108 108) u110 110),Z6424,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3510,(R Z7289 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u78 Z631 78),Z4857,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1643,Z5645,Z1643,Z1643⟩,⟨Z2560,Z6620,Z2560,Z2560⟩,⟨Z3775,(R (R Z7639 u24 24) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z879 20),(R Z5285 u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1819,(R Z5821 u109 109),Z1819,Z1819⟩,⟨(R u63 Z2836 63),(R Z6825 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4211,(R Z7814 u108 108),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4282 u90 90) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R (R Z5323 u90 90) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨(R u121 Z2950 121),Z6858,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4522 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5433,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),Z6208,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,Z7102,Z3322,Z3322⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4791 u90 90) u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1497,Z5546,Z1497,Z1497⟩,⟨Z2261,(R (R Z6496 u24 24) u28 28),Z2261,Z2261⟩,⟨Z3575,(R Z7514 u24 24),Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5196 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),(R Z5689 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6682 u52 52),Z2632,Z2632⟩,⟨Z3833,(R (R Z7714 u24 24) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4332,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R (R Z5348 u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6016 u108 108),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6888,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4583,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5458,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2071,Z6272,Z2071,Z2071⟩,⟨Z3376,(R Z7156 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u107 Z523 107),Z4815,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u63 Z1569 63),(R Z5590 u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6530 u24 24),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z5229,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1750,(R (R Z5728 u109 109) u117 117),Z1750,Z1750⟩,⟨Z2661,Z6741,Z2661,Z2661⟩,⟨Z3882,(R (R Z7746 u28 28) u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R Z5371 u90 90),Z1114,Z1114⟩,⟨Z1953,Z6068,Z1953,Z1953⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6923,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),Z334,Z334⟩,⟨Z1378,Z5489,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6382,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3427,(R Z7234 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z583 80),Z4839,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5615,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2500 80),Z6576,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3690,(R Z7596 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),Z5256,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),Z5768,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6795 u24 24),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4028,(R Z7780 u52 52),Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4455 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1148 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z6136,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3203 126),Z7017,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4770,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5521,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),Z6440,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3519,Z7337,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4863,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u80 Z1651 80),Z5656,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6636,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3783,(R (R Z7650 u28 28) u52 52),Z3783,Z3783⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5290 u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5828 u109 109) u117 117),Z1825,Z1825⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6832 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4228,(R Z7825 u52 52),Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5332 u90 90) u109 109),Z1023,Z1023⟩,⟨(R Z1868 u108 108),(R Z5986 u24 24),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u121 Z2954 121),(R Z6865 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z269 u14 14),Z4531,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1235,(R Z5439 u117 117),Z1235,Z1235⟩,⟨Z2030,(R Z6226 u52 52),Z2030,Z2030⟩,⟨Z3333,(R Z7123 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4795 u90 90) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 Z1535 126),(R Z5560 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u43 43),(R Z6504 u24 24),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3593,(R (R Z7518 u24 24) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5204 u90 90) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R Z5698 u117 117),Z1724,Z1724⟩,⟨Z2642,(R Z6700 u108 108),Z2642,Z2642⟩,⟨Z3854,(R (R Z7719 u24 24) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5355 u90 90) u109 109),Z1082,Z1082⟩,⟨(R (R Z1922 u109 109) u117 117),Z6028,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z3022 57),Z6892,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4630 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,(R Z5465 u109 109),Z1352,Z1352⟩,⟨(R Z2079 u120 120),(R Z6288 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3384,(R Z7165 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z540,Z4820,Z540,Z540⟩,⟨Z1581,(R Z5594 u117 117),Z1581,Z1581⟩,⟨(R u63 Z2404 63),(R Z6538 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3644,(R (R Z7584 u24 24) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z803 80),Z5237,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1754,(R Z5734 u117 117),Z1754,Z1754⟩,⟨Z2695,(R Z6746 u52 52),Z2695,Z2695⟩,⟨Z3982,(R Z7753 u28 28),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4403,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R (R Z5378 u90 90) u117 117),Z1121,Z1121⟩,⟨Z1960,Z6092,Z1960,Z1960⟩,⟨Z3115,Z6931,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R Z5495 u117 117),Z1386,Z1386⟩,⟨(R u46 Z2149 46),Z6400,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3445,(R (R Z7246 u24 24) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z596 u108 108),(R Z4845 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1634,(R (R Z5628 u109 109) u117 117),Z1634,Z1634⟩,⟨(R u57 Z2512 57),Z6592,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,(R Z7614 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z856 65),(R Z5264 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1793 107),Z5774,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2818 126),(R Z6807 u24 24),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4042,Z7798,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4472,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z6160,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7040,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4776 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5526,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6450 u24 24),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3527,(R (R Z7358 u28 28) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4877 u109 109),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u1 Z1663 1),(R Z5664 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2592,Z6644,Z2592,Z2592⟩,⟨Z3789,(R Z7678 u108 108),Z3789,Z3789⟩⟩,⟨⟨(R Z915 u90 90),Z5296,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z5839 u117 117),Z1833,Z1833⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6836 u24 24),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4239 u117 117),(R Z7833 u108 108),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4259 u90 90),(R Z7848 u52 52),(R u1 Z5 1)⟩,⟨Z954,(R Z5308 u117 117),Z954,Z954⟩,⟨Z1848,(R Z5853 u117 117),Z1848,Z1848⟩,⟨(R u57 Z2939 57),(R Z6843 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,Z4490,Z194,Z194⟩,⟨(R u71 Z1172 71),Z5424,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z6180,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7047,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4782,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5535,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3563,(R Z7491 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z716 7),(R Z4885 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5680 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6660 u108 108),Z2605,Z2605⟩,⟨Z3823,(R (R Z7696 u24 24) u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4300 u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R Z5340 u90 90),Z1049,Z1049⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6877,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4559 u109 109),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1276 121),Z5447,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u56 Z2049 56),Z6248,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3352,(R (R Z7135 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z493,Z4803,Z493,Z493⟩,⟨Z1553,(R Z5568 u117 117),Z1553,Z1553⟩,⟨(R u46 Z2304 46),(R Z6514 u24 24),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3614,(R (R Z7529 u28 28) u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5215,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1736,Z5711,Z1736,Z1736⟩,⟨Z2648,(R Z6720 u24 24),Z2648,Z2648⟩,⟨Z3862,(R (R (R Z7728 u24 24) u52 52) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4372,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R Z5361 u90 90),Z1103,Z1103⟩,⟨Z1928,Z6046,Z1928,Z1928⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6897 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4642 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),Z5471,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2089 57),(R Z6362 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,Z7203,Z3412,Z3412⟩⟩,⟨⟨Z561,Z4827,Z561,Z561⟩,⟨Z1600,(R Z5604 u117 117),Z1600,Z1600⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6552 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3656,(R Z7589 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),Z5245,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1759,Z5745,Z1759,Z1759⟩,⟨(R (R Z2715 u84 84) u120 120),Z6755,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3995,(R (R Z7761 u28 28) u52 52),Z3995,Z3995⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1127,Z1127⟩,⟨(R Z1971 u110 110),Z6116,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z3123 u108 108),(R Z6986 u24 24),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4696 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5511,Z1392,Z1392⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6412 u28 28),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3503,(R Z7261 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R Z623 u14 14),Z4853,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u80 Z1640 80),(R Z5639 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2547 121),Z6608,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,(R Z7634 u24 24),Z3754,Z3754⟩⟩,⟨⟨Z873,Z5272,Z873,Z873⟩,⟨(R u107 Z1808 107),(R Z5817 u109 109),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u56 Z2828 56),(R Z6814 u108 108),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4203,(R Z7808 u108 108),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4266 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5319 u90 90) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1856,Z5960,Z1856,Z1856⟩,⟨(R u57 Z2947 57),(R Z6852 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4506,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z5429,Z1222,Z1222⟩,⟨(R u71 Z2016 71),(R Z6192 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7090,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z440,(R Z4787 u90 90),Z440,Z440⟩,⟨Z1487,Z5540,Z1487,Z1487⟩,⟨Z2258,(R Z6488 u52 52),Z2258,Z2258⟩,⟨Z3570,Z7507,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z723 7),(R Z5193 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5685 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6674 u108 108),Z2611,Z2611⟩,⟨Z3829,(R Z7707 u24 24),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4316,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,(R Z5345 u90 90),Z1060,Z1060⟩,⟨Z1895,Z6010,Z1895,Z1895⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z296,Z4567,Z296,Z296⟩,⟨(R Z1282 u90 90),Z5454,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2061,Z6260,Z2061,Z2061⟩,⟨Z3372,Z7153,Z3372,Z3372⟩⟩,⟨⟨(R Z518 u43 43),(R Z4809 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u63 Z1563 63),(R Z5582 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6524 u24 24),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3619,(R Z7559 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u80 Z794 80),Z5223,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1744,(R Z5725 u109 109),Z1744,Z1744⟩,⟨Z2658,(R Z6737 u24 24),Z2658,Z2658⟩,⟨Z3875,(R (R Z7739 u28 28) u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R Z5367 u90 90),Z1109,Z1109⟩,⟨(R u46 Z1942 46),(R Z6058 u24 24),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6906 u24 24),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4652,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R (R Z5484 u109 109) u117 117),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6374,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3422,(R Z7217 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z577 80),Z4833,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R Z1604 u127 127),Z5611,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2488,(R Z6566 u28 28),Z2488,Z2488⟩,⟨Z3668,(R (R Z7593 u28 28) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z843 65),Z5251,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5763 u109 109),Z1763,Z1763⟩,⟨Z2735,(R Z6768 u24 24),Z2735,Z2735⟩,⟨(R Z4020 u109 109),(R (R Z7768 u28 28) u52 52),(R Z4020 u109 109),(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4444,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u110 110),(R Z6128 u24 24),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3199 126),(R Z6995 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4715 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1430,Z5516,Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z6428,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3512,(R Z7290 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R Z651 u109 109),(R Z4860 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u80 Z1646 80),(R Z5648 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6622 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3776,(R (R Z7641 u24 24) u52 52),Z3776,Z3776⟩⟩,⟨⟨Z882,(R Z5286 u109 109),Z882,Z882⟩,⟨Z1820,(R Z5823 u109 109),Z1820,Z1820⟩,⟨(R u63 Z2839 63),(R (R Z6829 u24 24) u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4215,(R Z7821 u52 52),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4284 u90 90) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5325 u90 90),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1865 u108 108),Z5976,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2951 121),(R Z6859 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4524 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1232 u120 120),(R Z5435 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2022 71),Z6212,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7113,Z3323,Z3323⟩⟩,⟨⟨(R Z466 u14 14),(R Z4792 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1498,(R Z5547 u117 117),Z1498,Z1498⟩,⟨Z2262,(R Z6498 u24 24),Z2262,Z2262⟩,⟨Z3579,(R Z7515 u24 24),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5198 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1706,Z5691,Z1706,Z1706⟩,⟨(R Z2634 u52 52),Z6688,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R Z7715 u24 24),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,(R Z4340 u109 109),Z35,Z35⟩,⟨(R Z1074 u117 117),(R Z5350 u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1919 u109 109),Z6020,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6889,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4622 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5459,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2074,Z6276,Z2074,Z2074⟩,⟨Z3378,Z7158,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z529 107),Z4816,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u63 Z1572 63),Z5591,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6532 u24 24),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3635,(R (R Z7578 u24 24) u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5231 u117 117),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1751,(R Z5730 u109 109),Z1751,Z1751⟩,⟨Z2663,Z6743,Z2663,Z2663⟩,⟨Z3883,(R Z7749 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4396,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R (R Z5374 u90 90) u109 109),Z1115,Z1115⟩,⟨Z1954,Z6076,Z1954,Z1954⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6925,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5490 u117 117),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6386 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3428,(R (R Z7238 u24 24) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z584 80),Z4842,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5625 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6580,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3691,Z7607,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5769,Z1788,Z1788⟩,⟨(R (R Z2744 u54 54) u61 61),Z6799,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4030,(R Z7787 u108 108),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4462,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R Z5406 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6144,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),(R Z7020 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4772,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1443 u90 90),Z5522,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2234 107),(R Z6442 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3521,(R Z7346 u24 24),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z683 78),(R Z4864 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u80 Z1652 80),Z5658,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6638 u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3784,Z7662,Z3784,Z3784⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5292,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,(R Z5830 u109 109),Z1827,Z1827⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6833 u24 24),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4231,(R Z7827 u108 108),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4295 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R Z5333 u90 90),Z1032,Z1032⟩,⟨(R Z1869 u108 108),(R Z5988 u24 24),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u121 Z2955 121),(R Z6867 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4535,Z270,Z270⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2036 56),(R Z6228 u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3335,(R (R Z7124 u24 24) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z479 78),(R Z4797 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5561 u109 109),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u46 Z2296 46),(R Z6506 u24 24),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3594,(R Z7519 u24 24),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,Z5700,Z1726,Z1726⟩,⟨Z2643,Z6708,Z2643,Z2643⟩,⟨Z3858,(R (R Z7721 u24 24) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4354 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5356 u90 90),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6030,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6893,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4631 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨(R Z2080 u120 120),Z6292,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3385,Z7166,Z3385,Z3385⟩⟩,⟨⟨Z546,Z4821,Z546,Z546⟩,⟨Z1582,Z5598,Z1582,Z1582⟩,⟨(R u63 Z2415 63),(R Z6542 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3645,(R Z7585 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z804 80),(R Z5239 u109 109),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1755,Z5736,Z1755,Z1755⟩,⟨Z2700,Z6751,Z2700,Z2700⟩,⟨Z3983,(R Z7754 u28 28),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z87,(R Z4406 u117 117),Z87,Z87⟩,⟨Z1123,(R Z5380 u90 90),Z1123,Z1123⟩,⟨Z1962,Z6100,Z1962,Z1962⟩,⟨(R Z3118 u108 108),(R Z6961 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4675,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1388,(R Z5499 u117 117),Z1388,Z1388⟩,⟨Z2151,Z6404,Z2151,Z2151⟩,⟨Z3446,(R Z7248 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z599,Z4847,Z599,Z599⟩,⟨(R u80 Z1635 80),(R Z5630 u109 109),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2518 57),(R Z6594 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3725,(R Z7623 u108 108),Z3725,Z3725⟩⟩,⟨⟨Z859,Z5266,Z859,Z859⟩,⟨(R u107 Z1796 107),Z5777,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6808 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4191 u90 90),(R Z7799 u108 108),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨Z189,Z4474,Z189,Z189⟩,⟨(R u71 Z1165 71),Z5419,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z6162 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),Z7041,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4777,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1458,Z5527,Z1458,Z1458⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6452 u24 24),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3528,(R (R Z7360 u28 28) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4878 u109 109),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u1 Z1666 1),Z5665,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R Z6646 u52 52),Z2596,Z2596⟩,⟨Z3801,(R (R Z7688 u24 24) u28 28),Z3801,Z3801⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5298,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,Z5841,Z1836,Z1836⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z6837 u24 24) u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4240 u117 117),(R Z7835 u52 52),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4260 u90 90),(R (R Z7851 u52 52) u108 108),(R u1 Z7 1)⟩,⟨Z958,(R Z5314 u90 90),Z958,Z958⟩,⟨Z1850,Z5855,Z1850,Z1850⟩,⟨(R u57 Z2941 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4492,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5425,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),Z6184,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3302 126),Z7052,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4784 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5536,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2255,Z6476,Z2255,Z2255⟩,⟨Z3564,Z7496,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z719 7),Z4887,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),(R Z5681 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2607,Z6664,Z2607,Z2607⟩,⟨Z3826,(R Z7700 u24 24),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4308 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1050,(R Z5341 u90 90),Z1050,Z1050⟩,⟨Z1888,Z6002,Z1888,Z1888⟩,⟨(R u121 Z2960 121),(R (R Z6879 u52 52) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4560 u109 109),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z6252 u24 24),Z2052,Z2052⟩,⟨Z3353,Z7140,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4805 u109 109),Z514,Z514⟩,⟨Z1554,(R Z5573 u117 117),Z1554,Z1554⟩,⟨Z2306,(R Z6516 u24 24),Z2306,Z2306⟩,⟨Z3615,Z7541,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z5216,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1740,Z5712,Z1740,Z1740⟩,⟨Z2649,Z6724,Z2649,Z2649⟩,⟨Z3864,(R (R Z7729 u24 24) u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4379,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R Z5363 u90 90),Z1105,Z1105⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4643 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1368,(R Z5481 u109 109),Z1368,Z1368⟩,⟨(R u57 Z2093 57),(R Z6364 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3413,(R Z7204 u24 24),Z3413,Z3413⟩⟩,⟨⟨(R u80 Z573 80),Z4828,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1601 u127 127),Z5606,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2454,(R (R Z6554 u28 28) u108 108),Z2454,Z2454⟩,⟨Z3661,(R Z7590 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),Z5247,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,(R Z5748 u117 117),Z1760,Z1760⟩,⟨(R Z2716 u84 84),Z6756,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4002,(R (R (R Z7764 u28 28) u52 52) u108 108),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1128,(R (R Z5395 u90 90) u109 109),Z1128,Z1128⟩,⟨(R Z1972 u110 110),Z6120,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6988 u24 24) u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4703,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,(R Z5513 u109 109),Z1393,Z1393⟩,⟨(R (R Z2185 u108 108) u110 110),Z6416,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3505,(R Z7279 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z625,Z4854,Z625,Z625⟩,⟨Z1641,Z5641,Z1641,Z1641⟩,⟨(R u121 Z2548 121),(R Z6614 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7635 u24 24),Z3756,Z3756⟩⟩,⟨⟨(R u20 Z875 20),(R Z5273 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1814,(R Z5818 u109 109),Z1814,Z1814⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6818 u24 24),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z4206,Z7811,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4268 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R Z5320 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1857,Z5964,Z1857,Z1857⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6856,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4508,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),Z5431,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6196 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7091 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4788 u90 90),Z456,Z456⟩,⟨Z1495,(R Z5543 u109 109),Z1495,Z1495⟩,⟨Z2259,Z6492,Z2259,Z2259⟩,⟨Z3572,(R (R Z7512 u24 24) u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R Z5194 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5687,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2612,(R Z6676 u108 108),Z2612,Z2612⟩,⟨Z3830,(R (R Z7708 u24 24) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R Z5346 u90 90),Z1070,Z1070⟩,⟨Z1897,Z6012,Z1897,Z1897⟩,⟨(R u121 Z2964 121),Z6885,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4571,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5456 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z6264,Z2067,Z2067⟩,⟨Z3373,(R Z7154 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z519 u43 43),Z4811,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1566 63),Z5587,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6526 u24 24) u52 52),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3620,(R (R Z7562 u52 52) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z5224,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1746,(R Z5726 u109 109),Z1746,Z1746⟩,⟨Z2659,(R Z6738 u28 28),Z2659,Z2659⟩,⟨Z3880,(R Z7742 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4390 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R Z5368 u90 90),Z1112,Z1112⟩,⟨(R Z1947 u54 54),(R Z6060 u24 24),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4655,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5486 u109 109),Z1373,Z1373⟩,⟨(R u121 Z2117 121),Z6376,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,Z7222,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z578 80),(R Z4834 u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1605 u127 127),Z5612,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u80 Z2489 80),(R Z6568 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3671,(R Z7594 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z845 65),Z5253,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R (R Z5764 u109 109) u117 117),Z1764,Z1764⟩,⟨(R (R Z2740 u54 54) u61 61),Z6772,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4024,Z7771,Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z141,Z4448,Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5401 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z6130 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3200 126),(R Z6996 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,(R Z4716 u117 117),Z387,Z387⟩,⟨Z1439,(R Z5517 u117 117),Z1439,Z1439⟩,⟨(R u107 Z2230 107),Z6432,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3515,(R Z7309 u24 24),Z3515,Z3515⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4861,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u80 Z1649 80),Z5653,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6628,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7643 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z897,(R Z5287 u109 109),Z897,Z897⟩,⟨Z1822,(R (R Z5824 u109 109) u117 117),Z1822,Z1822⟩,⟨(R u63 Z2842 63),(R Z6830 u24 24),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4224 u109 109),(R Z7823 u108 108),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4288 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R Z5327 u90 90),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1866 u108 108),Z5980,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2952 121),Z6862,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z247,Z4526,Z247,Z247⟩,⟨(R (R Z1233 u84 84) u120 120),Z5437,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6216,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R Z7114 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z467 78),(R Z4793 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1499,Z5549,Z1499,Z1499⟩,⟨(R Z2263 u43 43),(R Z6500 u24 24),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3589,(R Z7516 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5200 u90 90) u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R Z5694 u117 117),Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z6692 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3839,(R (R Z7716 u24 24) u52 52),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4344,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),(R Z5352 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6022 u52 52),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6890 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4624 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5460 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u120 120),(R Z6280 u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3380,(R Z7159 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u107 Z535 107),(R Z4818 u109 109),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1574,Z5592,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6534 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3641,(R Z7581 u24 24),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z5233,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1752,Z5732,Z1752,Z1752⟩,⟨Z2665,(R Z6744 u108 108),Z2665,Z2665⟩,⟨Z3884,(R (R Z7750 u28 28) u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4399,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R Z5375 u90 90),Z1118,Z1118⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6926,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4666,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨Z3430,(R Z7243 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z586,Z4843,Z586,Z586⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z5626 u109 109),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,⟨Z2507,Z6584,Z2507,Z2507⟩,⟨Z3696,(R Z7608 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),(R Z5260 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1790 u43 43),(R Z5770 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2815 126),Z6801,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4034 u117 117),(R Z7789 u52 52),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨Z163,Z4464,Z163,Z163⟩,⟨(R u71 Z1158 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3206 126),(R Z7023 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4773,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5524 u109 109),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6444 u52 52),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3522,(R Z7348 u24 24),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z684 78),Z4866,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1654,(R Z5659 u117 117),Z1654,Z1654⟩,⟨Z2589,(R Z6640 u108 108),Z2589,Z2589⟩,⟨Z3786,(R Z7663 u108 108),Z3786,Z3786⟩⟩,⟨⟨(R Z913 u84 84),Z5293,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1829,(R (R Z5833 u109 109) u117 117),Z1829,Z1829⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6834 u24 24),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4232,(R (R Z7828 u52 52) u108 108),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4297 u90 90) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1044,(R Z5334 u90 90),Z1044,Z1044⟩,⟨(R Z1870 u108 108),(R Z5990 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2956 121),(R Z6870 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4539 u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u57 Z1242 57),Z5443,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2042 56),Z6232,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3339,(R (R Z7126 u24 24) u52 52),Z3339,Z3339⟩⟩,⟨⟨Z481,Z4799,Z481,Z481⟩,⟨(R u126 Z1541 126),(R (R Z5562 u109 109) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2297 46),(R Z6508 u24 24),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3596,(R (R Z7520 u24 24) u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z748 71),Z5210,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5703 u117 117),Z1729,Z1729⟩,⟨Z2645,(R Z6710 u52 52),Z2645,Z2645⟩,⟨Z3859,(R (R Z7723 u24 24) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z5357 u90 90),(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z1924,Z6032,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6894,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4634 u109 109) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1359,Z5467,Z1359,Z1359⟩,⟨(R Z2081 u120 120),Z6356,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3386,(R Z7167 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z548,(R Z4822 u117 117),Z548,Z548⟩,⟨Z1584,(R Z5600 u109 109),Z1584,Z1584⟩,⟨(R Z2423 u43 43),(R Z6544 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3647,(R (R Z7586 u24 24) u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u80 Z809 80),Z5240,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1756,(R Z5739 u117 117),Z1756,Z1756⟩,⟨Z2706,Z6752,Z2706,Z2706⟩,⟨Z3984,(R (R Z7757 u28 28) u52 52),Z3984,Z3984⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1124,(R (R Z5390 u90 90) u109 109),Z1124,Z1124⟩,⟨Z1963,Z6104,Z1963,Z1963⟩,⟨Z3119,Z6976,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z363 71),(R Z4679 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5501,Z1389,Z1389⟩,⟨(R u46 Z2154 46),(R Z6406 u24 24),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3498,(R Z7252 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z615,Z4849,Z615,Z615⟩,⟨Z1637,Z5632,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z6596 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3729,(R Z7625 u52 52),Z3729,Z3729⟩⟩,⟨⟨Z864,(R Z5269 u109 109),Z864,Z864⟩,⟨Z1797,(R Z5779 u117 117),Z1797,Z1797⟩,⟨Z2825,Z6810,Z2825,Z2825⟩,⟨(R Z4192 u90 90),Z7800,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4475,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z5420,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),(R Z6164 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7042 u24 24),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4778,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z5528 u117 117),Z1461,Z1461⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6456 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3530,(R Z7381 u52 52),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4879 u109 109) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1668 1),Z5666,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2598,(R Z6648 u52 52),Z2598,Z2598⟩,⟨Z3803,(R (R Z7691 u24 24) u28 28),Z3803,Z3803⟩⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R Z1844 u52 52),(R Z5843 u117 117),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z6838 u24 24),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩,⟨Z4247,(R Z7843 u108 108),Z4247,Z4247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4263 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z961,(R Z5315 u90 90),Z961,Z961⟩,⟨Z1851,(R Z5864 u117 117),Z1851,Z1851⟩,⟨(R u57 Z2945 57),(R (R Z6846 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4495,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),Z6188,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3303 126),(R Z7066 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4785 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5537,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2256,(R Z6480 u108 108),Z2256,Z2256⟩,⟨Z3566,Z7503,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z720 7),Z4892,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R Z5682 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2608,(R Z6668 u52 52),Z2608,Z2608⟩,⟨Z3827,(R (R Z7703 u24 24) u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4313,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z5342 u90 90),Z1051,Z1051⟩,⟨Z1893,Z6004,Z1893,Z1893⟩,⟨(R u121 Z2961 121),(R Z6880 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4562,Z292,Z292⟩,⟨(R u121 Z1279 121),(R Z5450 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,(R Z6254 u28 28),Z2057,Z2057⟩,⟨Z3355,(R Z7141 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z515 u43 43),Z4806,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1557 63),(R Z5577 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2310,(R (R Z6518 u24 24) u108 108),Z2310,Z2310⟩,⟨Z3616,Z7547,Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z5217,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1741,(R Z5713 u117 117),Z1741,Z1741⟩,⟨Z2652,Z6735,Z2652,Z2652⟩,⟨Z3866,(R (R Z7732 u24 24) u52 52),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4380,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R Z5365 u90 90) u109 109),Z1106,Z1106⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6899 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4644 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,(R Z5482 u109 109),Z1369,Z1369⟩,⟨(R u57 Z2100 57),Z6368,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3415,Z7210,Z3415,Z3415⟩⟩,⟨⟨Z574,(R Z4830 u109 109),Z574,Z574⟩,⟨(R Z1602 u127 127),(R Z5609 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u46 Z2456 46),(R Z6560 u28 28),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3663,(R Z7591 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z828 1),Z5248,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1761,(R Z5761 u109 109),Z1761,Z1761⟩,⟨(R (R Z2717 u84 84) u120 120),Z6757,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4004,(R (R Z7765 u28 28) u108 108),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4432,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1129,(R Z5397 u90 90),Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z6124,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3195 126),(R (R Z6990 u24 24) u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4704,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1426,Z5514,Z1426,Z1426⟩,⟨(R Z2187 u110 110),Z6420,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3509,(R Z7283 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u78 Z628 78),(R Z4855 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u80 Z1642 80),(R Z5643 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2556 u117 117),(R Z6616 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3757,(R Z7638 u24 24),Z3757,Z3757⟩⟩,⟨⟨(R u20 Z877 20),Z5275,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1818,(R (R Z5819 u109 109) u117 117),Z1818,Z1818⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6821,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z4208,(R Z7812 u108 108),Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4272 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5321 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1860,Z5968,Z1860,Z1860⟩,⟨(R u121 Z2949 121),Z6857,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4515,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5432,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2019 71),Z6200,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z461 u14 14),(R Z4789 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1496,Z5544,Z1496,Z1496⟩,⟨Z2260,(R (R Z6494 u24 24) u28 28),Z2260,Z2260⟩,⟨Z3574,(R Z7513 u24 24),Z3574,Z3574⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5195 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),Z5688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6680,Z2613,Z2613⟩,⟨Z3832,(R Z7713 u24 24),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z5347 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1898,(R Z6014 u108 108),Z1898,Z1898⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6887,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4575 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5457,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2069,Z6268,Z2069,Z2069⟩,⟨Z3375,Z7155,Z3375,Z3375⟩⟩,⟨⟨Z522,Z4814,Z522,Z522⟩,⟨(R u63 Z1568 63),Z5588,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6528 u24 24) u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3632,(R Z7566 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5227 u109 109),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1749,(R Z5727 u109 109),Z1749,Z1749⟩,⟨Z2660,Z6739,Z2660,Z2660⟩,⟨Z3881,(R Z7743 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4391 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,(R (R Z5369 u90 90) u117 117),Z1113,Z1113⟩,⟨Z1951,(R Z6062 u28 28),Z1951,Z1951⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6920,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4658 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1375,Z5488,Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z6380,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,(R Z7227 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z580,Z4838,Z580,Z580⟩,⟨Z1606,(R Z5613 u117 117),Z1606,Z1606⟩,⟨(R u80 Z2490 80),Z6572,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3689,(R (R Z7595 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),(R Z5254 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5766 u109 109),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z6774,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4026,(R Z7772 u108 108),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4450,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1146 7),(R Z5403 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R Z6132 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R (R Z6999 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4768 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5519,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2232 107),(R Z6436 u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3517,(R Z7322 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4862,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1650,(R Z5655 u109 109),Z1650,Z1650⟩,⟨(R (R Z2584 u52 52) u58 58),Z6632,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3780,(R (R Z7648 u28 28) u108 108),Z3780,Z3780⟩⟩,⟨⟨Z909,(R (R Z5288 u109 109) u117 117),Z909,Z909⟩,⟨Z1823,(R Z5826 u109 109),Z1823,Z1823⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6831 u24 24),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4226,Z7824,Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4291 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R Z5328 u90 90),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨Z1867,Z5984,Z1867,Z1867⟩,⟨(R u121 Z2953 121),Z6864,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4528,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5438,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2024,Z6224,Z2024,Z2024⟩,⟨Z3328,(R Z7122 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z470,(R Z4794 u90 90),Z470,Z470⟩,⟨(R u126 Z1530 126),(R Z5559 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2264 u43 43),(R Z6502 u24 24),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3591,(R Z7517 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R Z5201 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,Z5696,Z1723,Z1723⟩,⟨(R Z2638 u52 52),(R (R Z6694 u52 52) u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3841,(R Z7717 u24 24),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4350,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5353 u90 90),Z1076,Z1076⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6024 u52 52),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6891 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4628 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2078,Z6284,Z2078,Z2078⟩,⟨Z3382,(R Z7163 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u107 Z538 107),Z4819,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1580,Z5593,Z1580,Z1580⟩,⟨Z2401,(R Z6536 u28 28),Z2401,Z2401⟩,⟨Z3642,(R Z7583 u24 24),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z5235,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1753,Z5733,Z1753,Z1753⟩,⟨Z2694,Z6745,Z2694,Z2694⟩,⟨Z3886,(R (R Z7752 u28 28) u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4400,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1119,(R Z5376 u90 90),Z1119,Z1119⟩,⟨Z1957,Z6084,Z1957,Z1957⟩,⟨Z3106,Z6929,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z341 7),Z4667,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨(R u46 Z2147 46),(R Z6394 u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3443,(R (R Z7244 u24 24) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z589 80),Z4844,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z5627 u109 109),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6588 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z7613,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),Z5261,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),Z5772,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2816 126),(R Z6804 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4036 u117 117),(R Z7796 u52 52),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨Z182,Z4471,Z182,Z182⟩,⟨(R u71 Z1161 71),(R Z5410 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z6152,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),Z7039,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4774,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1445 u84 84),Z5525,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6448,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3524,(R (R Z7349 u24 24) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4876 u109 109),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1659,Z5661,Z1659,Z1659⟩,⟨Z2590,Z6642,Z2590,Z2590⟩,⟨Z3787,(R Z7671 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5294 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1831,Z5838,Z1831,Z1831⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6835 u24 24) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4235,(R Z7830 u52 52),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4298 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5336 u90 90) u117 117),Z1046,Z1046⟩,⟨Z1871,(R Z5992 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6874 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4540 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u57 Z1248 57),Z5444,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2044 56),Z6240,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3341,(R Z7130 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z484 78),Z4801,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5564 u109 109),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u46 Z2299 46),(R Z6510 u24 24),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3610,(R Z7521 u24 24),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),Z5212,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1734,(R Z5709 u109 109),Z1734,Z1734⟩,⟨Z2646,(R Z6712 u52 52),Z2646,Z2646⟩,⟨Z3860,(R (R Z7725 u24 24) u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5358 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1925,Z6036,Z1925,Z1925⟩,⟨(R u57 Z3033 57),Z6895,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4635 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5468,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),(R Z6358 u24 24),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3388,(R (R Z7168 u52 52) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨Z1585,Z5601,Z1585,Z1585⟩,⟨(R u107 Z2432 107),(R Z6548 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3649,(R Z7587 u24 24),Z3649,Z3649⟩⟩,⟨⟨Z811,Z5241,Z811,Z811⟩,⟨Z1757,Z5741,Z1757,Z1757⟩,⟨(R Z2713 u120 120),(R Z6753 u24 24),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z3988 u90 90),(R Z7758 u28 28),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4408 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1125,(R (R Z5391 u90 90) u109 109),Z1125,Z1125⟩,⟨Z1966,Z6108,Z1966,Z1966⟩,⟨(R Z3120 u108 108),(R (R Z6982 u24 24) u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 Z364 71),Z4688,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R Z5504 u117 117),Z1390,Z1390⟩,⟨(R Z2160 u58 58),(R Z6408 u24 24),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3500,(R (R Z7253 u28 28) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R Z620 u14 14),(R Z4851 u109 109),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u80 Z1638 80),(R Z5634 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R Z7632 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u20 Z866 20),Z5270,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u107 Z1799 107),Z5781,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2826 56),Z6811,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4196,Z7803,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4486,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1169 71),Z5421,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z6168,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7043 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4779,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5530,Z1464,Z1464⟩,⟨(R u107 Z2241 107),Z6460,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3531,Z7489,Z3531,Z3531⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4881 u109 109),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5668 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2599,Z6652,Z2599,Z2599⟩,⟨Z3805,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u20 Z926 20),(R Z5303 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1845,Z5845,Z1845,Z1845⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z6839 u28 28),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩,⟨Z4248,(R (R Z7844 u52 52) u108 108),Z4248,Z4248⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34599 ok34599)
