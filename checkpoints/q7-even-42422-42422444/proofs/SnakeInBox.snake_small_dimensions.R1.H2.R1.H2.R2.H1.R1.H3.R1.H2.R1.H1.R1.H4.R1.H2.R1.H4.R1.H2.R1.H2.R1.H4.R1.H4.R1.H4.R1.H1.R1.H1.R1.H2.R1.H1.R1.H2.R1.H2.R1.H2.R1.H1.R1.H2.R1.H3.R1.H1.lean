import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 33538124898341) (lf 9150611967044938924060) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465227) (lf 1130507970141470742) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 7674701301061115166742) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046280383705464964) (lf 918844280247222283) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 900819988146356278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960776315090) (lf 1130525565012131902) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775325369) (lf 8191291205416773091360) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1261056276323049492) (lf 819749693805658136) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1597507) (lf 9150593969139103825978) (lf 1597507) (lf 1597507)) (node (lf 6510321749) (lf 7305631306099873546252) (lf 6510321749) (lf 6510321749)) (node (lf 3440925) (lf 130857454469230) (lf 3440925) (lf 3440925))) (node (node (lf 6509830173) (lf 1026943867054456856) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125765) (lf 9150593983432754987092) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397715736690848) (lf 747685501624123412) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408215))) (node (node (node (lf 1597603) (lf 819740897712504843) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 9150422824656682041388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 138004279803930) (lf 14966972615) (lf 14966972615)) (node (lf 3014766) (lf 1071984264730230806) (lf 3014766) (lf 3014766))) (node (node (lf 1187857) (lf 116554004594699) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1026920777310191670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 138004280311896) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056413) (lf 1044939578295173158) (lf 2056413) (lf 2056413))) (node (node (lf 6862900449933387776138) (lf 981884780365135896) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55531042021443) (lf 1117002666804428872) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832738461) (lf 7453250294686092181516) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 1044957172092092478) (lf 3457325) (lf 3457325))) (node (node (lf 6644129827) (lf 8264916049926136627228) (lf 6644129827) (lf 6644129827)) (node (lf 15638143177) (lf 1035953265466703958) (lf 15638143177) (lf 15638143177)) (node (lf 1603345245797105700) (lf 114361021104148) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3490145))) (node (node (node (lf 581639) (lf 94563771711499) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 123709085556937) (lf 1130507971215212582) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 7674755346455666966554) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 1035927976967716918) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622493385) (lf 972854491231715340) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 936853187909517374) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 109956934729752) (lf 121506840682651) (lf 121506840682651)) (node (lf 112713432342661) (lf 1008918473160179788) (lf 112713432342661) (lf 112713432342661)) (node (lf 123160269275294) (lf 7969849200743446724620) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506497) (lf 8191327260602071187536) (lf 3506497) (lf 3506497))) (node (node (lf 11611185285) (lf 837755299711893532) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 8486529217773582450784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407277777063) (lf 999917870841004052) (lf 131407277777063) (lf 131407277777063)) (lf 3457387))) (node (node (node (lf 1155085) (lf 100062672109579) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 9150611975841031946284) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 138001461411902) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 855785095008075808) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1117019160754192486) (lf 1237015) (lf 1237015)) (node (lf 516127) (lf 8486457139288823463994) (lf 516127) (lf 516127)) (node (lf 12765561280206010400794) (lf 6272586616372495335436) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326223) (lf 127557845778520) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1008922871206674456) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 9150621000632472748108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944727638820388896) (lf 1044949472155140108) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244363)) (node (node (lf 2424870) (lf 9150539909450900865052) (lf 2424870) (lf 2424870)) (node (lf 114912724082885) (lf 1130488178260787212) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 1044926383081701398) (lf 136904835915977) (lf 136904835915977)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 3539327) (lf 548883) (lf 548883)) (node (lf 11068316684945203691532) (lf 6863008545114027376684) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6375989323) (lf 1130534358420930582) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 7453367393773962166294) (lf 7449960551) (lf 7449960551))) (node (node (lf 81605370723245044590002182) (lf 1035937872303685643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 8265060179407863906358) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 1130517868967493702) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153058410315186392) (lf 1044957170078826528) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 85231410240267290920763402) (lf 954857684640038936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 9150620990736868098106) (lf 5570617411) (lf 5570617411)) (node (lf 6241820701) (lf 8191075021639542636556) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 1044942878440718398) (lf 3178785) (lf 3178785))) (node (node (lf 123705863954589) (lf 1035953265466703896) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107668906183) (lf 1035944469642133588) (lf 128107668906183) (lf 128107668906183)) (node (lf 7181475939) (lf 936836688792256532) (lf 7181475939) (lf 7181475939)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 954848888546885643) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 900814490588217388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 96767761621024) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 7305631313796454940698) (lf 958563) (lf 958563))) (node (node (lf 1187981) (lf 116555346771979) (lf 1187981) (lf 1187981)) (node (lf 34638710399019) (lf 8265123229802647207990) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426882073) (lf 675616911396077580) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754267504860) (lf 855780697632653354) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 8043618172539877081226) (lf 100062672109592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 1026930673317609544) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338135) (lf 8781415867995595816972) (lf 6510338135) (lf 6510338135)) (node (lf 3359031) (lf 7969930296323065118788) (lf 3359031) (lf 3359031))) (node (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 1117019159478976598) (lf 58829979607107) (lf 58829979607107)) (node (lf 128108474179749) (lf 114361557975060) (lf 128108474179749) (lf 128108474179749)) (lf 3391845))) (node (node (node (lf 1638532) (lf 1026915279751708683) (lf 1638532) (lf 1638532)) (node (lf 16040452263) (lf 94565114232876) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322191048) (lf 1130525563401519142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056371) (lf 8191102054232423186464) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 8265042167208377647162) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136354476007636) (lf 5903633720499123699724) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260675) (lf 1071961176730878014) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489084556) (lf 109958276907032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377247941) (lf 1117004865827684428) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690051153) (lf 7453376395475658784780) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195205) (lf 1071984268622544976) (lf 3195205) (lf 3195205))) (node (node (lf 1026915284114751620) (lf 918820091662532636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 9150621011627589025888) (lf 51132458688581) (lf 51132458688581)) (node (lf 127008828350631) (lf 5903651740395191353366) (lf 127008828350631) (lf 127008828350631)) (lf 3375473))) (node (node (node (lf 81000834017446539126980612) (lf 918836587893719098) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388643) (lf 7379535399074901999670) (lf 12282388643) (lf 12282388643)) (node (lf 981901281160872082) (lf 138002669371472) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798647) (lf 7305766425083811184672) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 819740897712504856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 860289795624386718) (lf 1008908577555529786) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245066907) (lf 7231817308207136849932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 130857454403694) (lf 3326229) (lf 3326229))) (node (node (lf 12819112095) (lf 1117009263874179096) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 1026937269984608340) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345490641) (lf 8781650055176219508748) (lf 141302345490641) (lf 141302345490641)) (lf 3457357)) (node (node (lf 90067113590792198824411146) (lf 1116978477548617756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 138000521592844) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108541542600) (lf 882802294054748182) (lf 128108541542600) (lf 128108541542600)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 109960491499544) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 8264961094718503436332) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1130496975293464602) (lf 7449862223) (lf 7449862223)) (node (lf 909359) (lf 7674755344256643710998) (lf 909359) (lf 909359))) (node (node (lf 1695889) (lf 981896878281670732) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 8043735279319965663286) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1130517869235929162) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058409375531192) (lf 7969849213937586257956) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 87421711769747) (lf 1035922479140667416) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 8265096218100487585864) (lf 15235326147) (lf 15235326147)) (node (lf 14832853205) (lf 7969741114352389636108) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 1044943977952362558) (lf 3408169) (lf 3408169))) (node (node (lf 123156108132508) (lf 1117019159478976536) (lf 123156108132508) (lf 123156108132508)) (node (lf 128107132035269) (lf 1026940568519524438) (lf 128107132035269) (lf 128107132035269)) (node (lf 15504023779) (lf 855774093314916372) (lf 15504023779) (lf 15504023779)) (lf 3490139))) (node (node (node (lf 1155205) (lf 1026906483658555403) (lf 1155205) (lf 1155205)) (node (lf 7449468971) (lf 8265060173910305767468) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1130514567882424352) (lf 6510223437) (lf 6510223437)) (node (lf 974931) (lf 7305676349792728727578) (lf 974931) (lf 974931))) (node (node (lf 1319057) (lf 125351037157387) (lf 1319057) (lf 1319057)) (node (lf 34638576050203) (lf 9150566945342316298294) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 765688905285664780) (lf 66526426865737) (lf 66526426865737)) (node (lf 210014640652382) (lf 7453367404769078444074) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15944730714125) (lf 954865381221548056) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 954875276960628812) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376054863) (lf 909823891147931660) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 1044953873959813188) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 819740899860201500) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 1008926170412744794) (lf 113813212455107) (lf 113813212455107)) (node (lf 1062975421309026468) (lf 936853181466918932) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3539301))) (node (node (node (lf 106507) (lf 837769590141796363) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 8486484153190006341676) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322158224) (lf 1130511270018580522) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1126035161941164210) (lf 855780696961564704) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 945853788618670227) (lf 1117015860944044043) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 499757) (lf 8043699252721969889338) (lf 499757) (lf 499757)) (node (lf 52233044189211) (lf 7231799293808627335180) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 999907980739330118) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 981896874993221656) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167502018) (lf 981896876067078220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332689952801) (lf 1044943974596919308) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 100617059360931) (lf 8486421093999130017820) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140365) (lf 1117018059967381604) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394310) (lf 792721505414021142) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 1008908577555300359) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416606373) (lf 8043618185729653817398) (lf 12416606373) (lf 12416606373)) (node (lf 51132995510293) (lf 15570698357) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 1044939577892519968) (lf 16577781943) (lf 16577781943))) (node (node (lf 12215050386) (lf 954848888546885656) (lf 12215050386) (lf 12215050386)) (node (lf 105015575691422) (lf 8265123232001670463546) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224371956933029675162) (lf 7969687071156861091852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 127556101013566) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 126450683002904) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258823) (lf 8265123246295321624660) (lf 126457663258823) (lf 126457663258823)) (node (lf 141302345441489) (lf 999881586956746772) (lf 141302345441489) (lf 141302345441489)) (lf 3244369)) (node (node (lf 102815948431523) (lf 981870487788011548) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076604459) (lf 972874286602321942) (lf 61030076604459) (lf 61030076604459)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 9329000472) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 7822257251347178405932) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 909811794976522266) (lf 16040730831) (lf 16040730831)) (node (lf 16040706222) (lf 1044949472826228758) (lf 16040706222) (lf 16040706222))) (node (node (lf 1433759) (lf 112157300195339) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 954863183674900534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 1130522267685158992) (lf 48934106603593) (lf 48934106603593)) (node (lf 761917) (lf 936849888703545382) (lf 761917) (lf 761917))) (node (node (lf 120407060603027) (lf 900819985864507416) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1008916274136924232) (lf 14161633475) (lf 14161633475)) (node (lf 15101305037) (lf 828755799320117260) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 1044949475510583358) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 7527046286976412385308) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 1026943867054456918) (lf 15638012101) (lf 15638012101)) (node (lf 15504007331) (lf 104465416306708) (lf 15504007331) (lf 15504007331)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 819749693805658123) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 8043735273822407524396) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 138000521789476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 8781415875692177211418) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 136347495612427) (lf 14027071633) (lf 14027071633)) (node (lf 11584825526706189451290) (lf 9150593966940080570422) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287234073) (lf 882782497342128140) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 111063023878218) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 1035930175722176536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125907840311491) (lf 8486457149184428113996) (lf 125907840311491) (lf 125907840311491)) (node (lf 123160269373646) (lf 936849886958714892) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375425) (lf 1044953874094030918) (lf 3375425) (lf 3375425))) (node (node (lf 6778363941) (lf 7527109337371195686940) (lf 6778363941) (lf 6778363941)) (node (lf 8043708269824413548682) (lf 9150612001129799385178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13208400242012121219142) (lf 127556636950548) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383))) (node (node (node (lf 1155211) (lf 981884780365135883) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1008900881645305900) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1130525563669954602) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 936845490254381088) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 1117018059967332363) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228341815) (lf 954865381355978810) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 7969669056758351577100) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 972891880533196880) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 112157300195352) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 9150593979034708475980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 8191264172823892541452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 126455515504802) (lf 8265096193911231774748) (lf 126455515504802) (lf 126455515504802)) (node (lf 12248998395249496195084) (lf 137999716098084) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9076870068535266164902) (lf 7674566193072293806102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391859))) (node (node (node (lf 112711552835717) (lf 102263910383674) (lf 112711552835717) (lf 112711552835717)) (node (lf 1507492) (lf 837769593363054646) (lf 1507492) (lf 1507492)) (node (lf 102762974726248130400518164) (lf 1130512370872401982) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583256) (lf 1044942876427452448) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 48929945346069) (lf 1026906483658555416) (lf 48929945346069) (lf 48929945346069)) (node (lf 175926021685280) (lf 9150566947541339553850) (lf 175926021685280) (lf 175926021685280)) (node (lf 6510321755) (lf 6272613637970259607564) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 127556906319946) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 1026940568519524376) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 9150566961834990714964) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 882790193923571732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424597)) (node (node (lf 837765199746654346) (lf 1008892085552283676) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854109071898132620) (lf 122053643190292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630363545428901930) (lf 855785094336987158) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506557))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 24741897609229) (lf 1035913683316555804) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1130512368188047382) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 7969849206241004863510) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980775231620) (lf 954873077803057163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437512784544503578646) (lf 7822338321638029361206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 118761551708356) (lf 127556100464702) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303956185273) (lf 1044949473497317408) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1269787) (lf 837764092583575576) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1026922976736215098) (lf 4765294659) (lf 4765294659)) (node (lf 6510321741) (lf 7453205258689818394636) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 7305793463174249873470) (lf 3473693) (lf 3473693))) (node (node (lf 2214797329) (lf 1035951066443415576) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 8486529211176512684116) (lf 13490512069) (lf 13490512069)) (node (lf 9445746396616225063072) (lf 855771894291628052) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3424599))) (node (node (node (lf 873787397950750852) (lf 837755296490422283) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1062946280693907620) (lf 900814489246040108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 1130534358689366042) (lf 16040714439) (lf 16040714439)) (node (lf 24696963152) (lf 6125039693076896153626) (lf 24696963152) (lf 24696963152))) (node (node (lf 2214731789) (lf 1026937269984591883) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 1035927976699150390) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348761) (lf 127558247948382) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105581) (lf 7969930279830390702118) (lf 2105581) (lf 2105581))) (node (node (lf 8043492070650799079562) (lf 1008906378532012056) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 8412697192288196706376) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7674611223571009454092) (lf 1826911) (lf 1826911)) (node (lf 3506477) (lf 1071984267414585406) (lf 3506477) (lf 3506477))) (node (node (lf 11208532131) (lf 8412490002516081475612) (lf 11208532131) (lf 11208532131)) (node (lf 8560262142083443769540) (lf 125351439925334) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13134604253569890156580) (lf 118759067680788) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3514795))) (node (node (node (lf 1179780) (lf 981879282806915079) (lf 1179780) (lf 1179780)) (node (lf 12819226795) (lf 981879282807259180) (lf 12819226795) (lf 12819226795)) (node (lf 114912724066449) (lf 1130512369261789222) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023603) (lf 1044949473094664218) (lf 2023603) (lf 2023603))) (node (node (lf 3422724115) (lf 119853881704459) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998078634) (lf 9150620988537844842550) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136904298930389) (lf 999876089398591500) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 972881984928546878) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 1008916274136809496) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377215173) (lf 1026932871938097228) (lf 125908377215173) (lf 125908377215173)) (node (lf 122610177917086) (lf 1044939576550342668) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522881) (lf 1044953874765119568) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 9150422815860589019164) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1026943867457142880) (lf 1679437) (lf 1679437)) (node (lf 135805324288167) (lf 127557845057556) (lf 135805324288167) (lf 135805324288167)) (lf 3506539))) (node (node (node (lf 42334217805837) (lf 100064887128118) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 1035922479409578028) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 138001864065092) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 936849888300892192) (lf 974951) (lf 974951))) (node (node (lf 47832447000599) (lf 136347495776267) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 954865382698156090) (lf 4228341815) (lf 4228341815)) (node (lf 12765570287405265141786) (lf 792718206208000012) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178773) (lf 1071975470382039128) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 1026937269984591896) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 1117004865827848268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212113) (lf 8191327223218675843084) (lf 123710025212113) (lf 123710025212113)) (lf 3375437)) (node (node (lf 2424868) (lf 981870486714236956) (lf 2424868) (lf 2424868)) (node (lf 114912724082829) (lf 1130491476795719692) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 8191120063133374562326) (lf 136904835899593) (lf 136904835899593)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 85763786211339) (lf 548899) (lf 548899)) (node (lf 1351112876580175884) (lf 7822239236948668891180) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 7449731147) (lf 1130491477735243802) (lf 7449731147) (lf 7449731147)) (node (lf 909419) (lf 7674728322658879438870) (lf 909419) (lf 909419))) (node (node (lf 1187979) (lf 109958276907019) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 8412634131997808754742) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 1130525565549002822) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153058410315186360) (lf 1071984265401319456) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85232590831888008332066826) (lf 94563771711512) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1116994970223198266) (lf 13356277955) (lf 13356277955)) (node (lf 6241755165) (lf 1044923083875680268) (lf 6241755165) (lf 6241755165)) (node (lf 3244321) (lf 7674737351848366751806) (lf 3244321) (lf 3244321))) (node (node (lf 123705863938193) (lf 125351439925272) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270279) (lf 9150621005030519259220) (lf 14564270279) (lf 14564270279)) (node (lf 6778806339) (lf 972865486348091412) (lf 6778806339) (lf 6778806339)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 85767678558219) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 7822338316140471222316) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 138000521756704) (lf 6510223439) (lf 6510223439)) (node (lf 958547) (lf 7674566195271317061658) (lf 958547) (lf 958547))) (node (node (lf 10805715085) (lf 1117009263874179083) (lf 10805715085) (lf 10805715085)) (node (lf 34638710399003) (lf 8412697182392592056374) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332425) (lf 720652908340871180) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986864191) (lf 972874287944499242) (lf 7986864191) (lf 7986864191))) (node (node (lf 1286173) (lf 1116992771199516696) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 9150611991234194735176) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338127) (lf 101166882062348) (lf 6510338127) (lf 6510338127)) (node (lf 3408183) (lf 8191291225207982391364) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 6863008536317934354460) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 136347495776342) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062977070778040516) (lf 15570763796) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424613))) (node (node (node (lf 1638544) (lf 1035922479140667403) (lf 1638544) (lf 1638544)) (node (lf 16040583343) (lf 1116987273641639980) (lf 16040583343) (lf 16040583343)) (node (lf 8265082710607389065360) (lf 1130534359494672422) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 1044926383752790048) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 499771) (lf 8412616119798322495546) (lf 499771) (lf 499771)) (node (lf 136354476007624) (lf 6124994649384040972300) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 127556503601220) (lf 3318163) (lf 3318163))) (node (node (lf 120956816408716) (lf 1117002666804314136) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289221) (lf 8265123241897275113548) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690051105) (lf 7674737324360576057356) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227973) (lf 1044957173836922968) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1117015860944126048) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941351) (lf 6272586621870053474326) (lf 135805726941351) (lf 135805726941351)) (lf 3408241))) (node (node (node (lf 81000834017453136398098442) (lf 102260353220619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12282388627) (lf 7527109351664846848054) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369477) (lf 138003206242392) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 7674701306558673305632) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 837755296490422296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015844192430) (lf 1026922976333447226) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 936853188446388286) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 119852807929880) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 1035944469373567060) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025113761) (lf 1071984264059142156) (lf 123710025113761) (lf 123710025113761)) (lf 3490125)) (node (node (lf 90068884532267570048622602) (lf 8265123215508996046876) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 1130507969470382092) (lf 130306155323589) (lf 130306155323589)) (node (lf 136355080093896) (lf 891809493309505558) (lf 136355080093896) (lf 136355080093896)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 9328836632) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 819749697295401004) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 138000521707546) (lf 14027448523) (lf 14027448523)) (node (lf 7449960551) (lf 1044946174291296278) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302667) (lf 1008918473160097803) (lf 1302667) (lf 1302667)) (node (lf 135802102669479) (lf 8265096208204882935862) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 999910175803162698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 1044939578160955428) (lf 2056411) (lf 2056411))) (node (node (lf 102815008792731) (lf 94565113888792) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 954873079279550536) (lf 13624729795) (lf 13624729795)) (node (lf 14832853197) (lf 8191102043237306908684) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 8781541996272953114686) (lf 3424553) (lf 3424553))) (node (node (lf 1008894837821505680) (lf 136347495776280) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027399365) (lf 1035947767908483158) (lf 14027399365) (lf 14027399365)) (node (lf 15369789635) (lf 855775192826560532) (lf 15369789635) (lf 15369789635)) (lf 3539291))) (node (node (node (lf 1351813) (lf 1035913683047514123) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 918828889097732140) (lf 4228243495) (lf 4228243495)) (node (lf 5436448785) (lf 999887086058979360) (lf 5436448785) (lf 5436448785)) (node (lf 974899) (lf 7453250302382673575962) (lf 974899) (lf 974899))) (node (node (lf 1450129) (lf 126450683002891) (lf 1450129) (lf 1450129)) (node (lf 11584834534455804051498) (lf 8412724203990356328502) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 48933972287513) (lf 96766418649100) (lf 48933972287513) (lf 48933972287513)) (node (lf 210014640652350) (lf 7969903260431649685546) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18143888187405) (lf 102260353220632) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 8043735291414593568844) (lf 117111478853827) (lf 117111478853827)) (node (lf 105784551419033653416149022) (lf 936845488912203788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473723) (lf 8781560015069509140550) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 8043600157037493141532) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 9150593986731289870426) (lf 120410416455883) (lf 120410416455883)) (node (lf 1062977070777794724) (lf 972881979022753812) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3359079))) (node (node (node (lf 221195) (lf 837769595577647158) (lf 221195) (lf 221195)) (node (lf 97318457409680) (lf 981879283881033772) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229187940496) (lf 1130512369530224682) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 991349) (lf 882802294725836832) (lf 991349) (lf 991349))) (node (node (lf 46730922074131) (lf 1035953265466703883) (lf 46730922074131) (lf 46730922074131)) (node (lf 499741) (lf 8265060181606887161914) (lf 499741) (lf 499741)) (node (lf 51133398212635) (lf 7305586270103599759372) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 127556637818950) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 1008918473160097816) (lf 2214846487) (lf 2214846487)) (node (lf 7822338331541218279556) (lf 9150566957436944203852) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332555800609) (lf 8781541968785162420236) (lf 53332555800609) (lf 53332555800609)) (lf 3211591)) (node (node (lf 127005875298467) (lf 918820093004709916) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 1117019159479009382) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394278) (lf 828750302432985110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506545))) (node (node (node (lf 112711552868493) (lf 1035930175722176523) (lf 112711552868493) (lf 112711552868493)) (node (lf 12349489316) (lf 8264979114614571089974) (lf 12349489316) (lf 12349489316)) (node (lf 102762974726248130400632900) (lf 138004682637422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2039929) (lf 7674728328156437577760) (lf 2039929) (lf 2039929))) (node (node (lf 12215107735) (lf 85767678558232) (lf 12215107735) (lf 12215107735)) (node (lf 860289795624386718) (lf 8412697184591615311930) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9224371956933029609626) (lf 8191048000041778364428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326231) (lf 127556503666756) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 7114244120) (lf 12819095703) (lf 12819095703)) (node (lf 126457663250626) (lf 8412697198885266473044) (lf 126457663250626) (lf 126457663250626)) (node (lf 123709622460577) (lf 747682203089190932) (lf 123709622460577) (lf 123709622460577)) (lf 3342673)) (node (node (lf 102816082649251) (lf 9150566931048665137180) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132676) (lf 137999044263956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 58830516477995) (lf 999895884366594070) (lf 58830516477995) (lf 58830516477995)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 136347495104523) (lf 1597579) (lf 1597579)) (node (lf 130304007577765) (lf 8043618180232095678508) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 1130514567479771162) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 8191327228716233981974) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 112159515033676) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 1130525566220091472) (lf 66526426882133) (lf 66526426882133)) (node (lf 208914994659388) (lf 972878685722574886) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 120409073885339) (lf 918834384642424856) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 1026930672914841672) (lf 15235375299) (lf 15235375299)) (node (lf 15101304989) (lf 7010528436916257636364) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 8191327250706466537534) (lf 3375405) (lf 3375405))) (node (node (lf 2885984291) (lf 7822194192156302082076) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 1035951066443415638) (lf 128107668971721) (lf 128107668971721)) (node (lf 1035953273856082082) (lf 107763951239188) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 837764092583575559) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 1130534359360454692) (lf 114912858317001) (lf 114912858317001)) (node (lf 13651122103079349665842) (lf 101166882177050) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 1008926169741606923) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 8486529194683838267446) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769369) (lf 891789696731086860) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249009888) (lf 114361558761552) (lf 17249009888) (lf 17249009888))) (node (node (lf 85837127663781805736280076) (lf 102261695397912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 954875278302806092) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926708908190) (lf 7305766414088694906892) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7969930299621600002122) (lf 3408193) (lf 3408193))) (node (node (lf 11611185315) (lf 7822257242551085383708) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1035947768177016922) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13208400242012121219110) (lf 972891874627551252) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083))) (node (node (node (lf 1269899) (lf 981884783653765174) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 9150593961442522431532) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 1130534359763107882) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 972874287273410592) (lf 991351) (lf 991351))) (node (node (lf 83418980732527781374738436) (lf 1117018061242564708) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516155) (lf 8043735281518988918842) (lf 516155) (lf 516155)) (node (lf 12765570287955625001034) (lf 8191029985643268849676) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211535) (lf 999913478297469008) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1117004865827602456) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172896167501956) (lf 8486529206778466173004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 12986944728738600517664) (lf 1044946173620207628) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342663)) (node (node (lf 126456052375714) (lf 8412670146501176623132) (lf 126456052375714) (lf 126456052375714)) (node (lf 12249052440094493458444) (lf 138000118751274) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9076870067985174806694) (lf 1044923084546768918) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 1116994970222804999) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 9150422830154240180278) (lf 1499191) (lf 1499191)) (node (lf 121510599237843) (lf 1130514569895690302) (lf 121510599237843) (lf 121510599237843)) (node (lf 206716307144792) (lf 1044943975939096608) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 48930482233367) (lf 1035913683047514136) (lf 48930482233367) (lf 48930482233367)) (node (lf 175926021685280) (lf 8412724206189379584058) (lf 175926021685280) (lf 175926021685280)) (node (lf 6241869909) (lf 792721504742932492) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 127557308973136) (lf 3195163) (lf 3195163))) (node (node (lf 2214846489) (lf 1035947767908483096) (lf 2214846489) (lf 2214846489)) (node (lf 48933703852103) (lf 8412724220483030745172) (lf 48933703852103) (lf 48933703852103)) (node (lf 8302034753247350751392) (lf 891797393312530452) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473749)) (node (node (lf 837764100167843978) (lf 9150593952646429409308) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 138004682096660) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630361895557480490) (lf 936849887629803542) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539325))))) (node (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 1351112876580225060) (lf 9150620974244193681436) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 7449747535) (lf 1130514567211335702) (lf 7449747535) (lf 7449747535)) (node (lf 130307430383788) (lf 8191210135125922136086) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 139275) (lf 109960491614280) (lf 139275) (lf 139275)) (node (lf 11437512784544503480342) (lf 918834385313693750) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120960574963908) (lf 1130534361105285182) (lf 120960574963908) (lf 120960574963908)) (node (lf 141303956054201) (lf 8191327234213792120864) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 50031738724379) (lf 900814488306286616) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 9150611983537613340730) (lf 5033730115) (lf 5033730115)) (node (lf 6510321693) (lf 7674566187574735667212) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 7674728344649111994430) (lf 3490077) (lf 3490077))) (node (node (lf 6509830169) (lf 123152416636952) (lf 6509830169) (lf 6509830169)) (node (lf 119311039013063) (lf 1026937270387376212) (lf 119311039013063) (lf 119311039013063)) (node (lf 1859683) (lf 882793492458504212) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 1089541) (lf 918820090991050763) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 8043681230626878980140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 1130494776672829472) (lf 16040845519) (lf 16040845519)) (node (lf 3014736) (lf 7010483408616565243930) (lf 3014736) (lf 3014736))) (node (node (lf 5435957261) (lf 1035944469373550603) (lf 5435957261) (lf 5435957261)) (node (lf 16644513974) (lf 100062672371766) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882121) (lf 1130534363252768862) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105565) (lf 1044949473899970598) (lf 2105565) (lf 2105565))) (node (node (lf 8043618172539944263818) (lf 1026920777309929496) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 981894677043822664) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 7969759128750899150860) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522861) (lf 1044943978355015748) (lf 3522861) (lf 3522861))) (node (node (lf 11476967587) (lf 8486276978811053899804) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1117018059967332438) (lf 1663051) (lf 1663051)) (node (lf 1603345245796859940) (lf 15570698260) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3539297))) (node (node (node (lf 13422952580) (lf 981879282806915083) (lf 13422952580) (lf 13422952580)) (node (lf 16040452267) (lf 1008900880974135340) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 1130514568285077542) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 1044953871141240858) (lf 2056419) (lf 2056419))) (node (node (lf 1812127763) (lf 119856096428122) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 1116992771199942710) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136903762026697) (lf 127552744226828) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 999903582692819006) (lf 3227907) (lf 3227907))) (node (node (lf 87971467575436) (lf 1026930672914726936) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111478853765) (lf 1035940071327055948) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 7453367388276404027404) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8781623070961850581072) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 900805694495195164) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 127558247759892) (lf 128108608413863) (lf 128108608413863)) (lf 3539307))) (node (node (node (lf 80999653353768227677749252) (lf 1116992771199516683) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 9150620983040286703660) (lf 1466515) (lf 1466515)) (node (lf 14698569923) (lf 138001998282822) (lf 14698569923) (lf 14698569923)) (node (lf 974935) (lf 999900283084193824) (lf 974935) (lf 974935))) (node (node (lf 84022336846697872777953286) (lf 136348770959466) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015911309487) (lf 9150539925943575281722) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610379350171) (lf 828747003226963980) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227925) (lf 127558248431710) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 1035944469373550616) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 981901273039814740) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345490649) (lf 1044953870201716748) (lf 141302345490649) (lf 141302345490649)) (lf 3391821)) (node (node (lf 1400875) (lf 1008892084881113116) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1130496974353940492) (lf 130305886871749) (lf 130305886871749)) (node (lf 1117020816129425608) (lf 101166882144278) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560952975371) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 819749695953223724) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1130493676758532122) (lf 6375989319) (lf 6375989319)) (node (lf 909415) (lf 7969885235038023893014) (lf 909415) (lf 909415))) (node (node (lf 1302673) (lf 112155958018059) (lf 1302673) (lf 1302673)) (node (lf 105015777091735) (lf 9150503894947532996662) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 138004280164422) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315055288) (lf 972874287541846052) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590957989897477251082) (lf 981879282806915096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 954873077937373256) (lf 13624713411) (lf 13624713411)) (node (lf 105180088500219139439820828) (lf 7231871351402665394188) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3211559) (lf 7969885257028256448574) (lf 3211559) (lf 3211559))) (node (node (lf 88521290514576) (lf 1117018059967332376) (lf 88521290514576) (lf 88521290514576)) (node (lf 15638012103) (lf 1117009263874359380) (lf 15638012103) (lf 15638012103)) (node (lf 6778806307) (lf 999887084514967572) (lf 6778806307) (lf 6778806307)) (lf 3440987))) (node (node (node (lf 4630683653) (lf 981870486713761803) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 918828887755554860) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1130507970812559392) (lf 53331750395977) (lf 53331750395977)) (node (lf 958515) (lf 7969714100451206758426) (lf 958515) (lf 958515))) (node (node (lf 11879456909) (lf 1117009265149542484) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115755) (lf 8486484158687564480566) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769429) (lf 738667307118788620) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986733119) (lf 936849888971980842) (lf 7986733119) (lf 7986733119))) (node (node (lf 18143888236565) (lf 900822184887795736) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926090784102505085681668) (lf 1035937872572366920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338079) (lf 855780695619387404) (lf 6510338079) (lf 6510338079)) (node (lf 3424567) (lf 1044949475913236548) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 7527091322972686172188) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 8412724223781565628506) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062977070778040484) (lf 882809985133166612) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457381))) (node (node (node (lf 13422952580) (lf 94565113888779) (lf 13422952580) (lf 13422952580)) (node (lf 97318457409680) (lf 8265123224305089069100) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 138000521838634) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1859763) (lf 7453250305681208459296) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 123152416636939) (lf 12013756563) (lf 12013756563)) (node (lf 4094124077) (lf 9150485882748046737466) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 6272568601973985820684) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 936857585956028486) (lf 3449251) (lf 3449251))) (node (node (lf 120957017759884) (lf 954875276826345496) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907840311429) (lf 8412697194487219961932) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332690018385) (lf 7969885229540465754124) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260741) (lf 1071984269159415896) (lf 3260741) (lf 3260741))) (node (node (lf 6912663591) (lf 8265060165114212745244) (lf 6912663591) (lf 6912663591)) (node (lf 51132727140421) (lf 1035953265735155812) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407143297191) (lf 7010456384819777716246) (lf 131407143297191) (lf 131407143297191)) (lf 3441009))) (node (node (node (lf 81000834017453136196747268) (lf 981886979388424203) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550824099) (lf 7822257256844736544822) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 122057602801758) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130791) (lf 7969849211738563002400) (lf 16712130791) (lf 16712130791))) (node (node (lf 100066162565266) (lf 900805692213133336) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015844192414) (lf 1035930175722405946) (lf 105015844192414) (lf 105015844192414)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 972881985465417790) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 123151745466392) (lf 10671579287) (lf 10671579287)) (node (lf 113263121064130) (lf 116555346788436) (lf 113263121064130) (lf 113263121064130)) (node (lf 141302345490593) (lf 855766396733407252) (lf 141302345490593) (lf 141302345490593)) (lf 3178833)) (node (node (lf 90068884532267569981440010) (lf 8412697168098940895260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1130514566540247052) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355080077512) (lf 909823891819020310) (lf 136355080077512) (lf 136355080077512)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 123151744958475) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 9150404810258172526636) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 1130507970409906202) (lf 14027448519) (lf 14027448519)) (node (lf 16040902862) (lf 7969930271034297679894) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 135802102669463) (lf 8412670160794827784246) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 1130525565817438282) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 101166882275366) (lf 2056379) (lf 2056379))) (node (node (lf 120407194837147) (lf 1116987273641295896) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 9150539933640156676168) (lf 14161600707) (lf 14161600707)) (node (lf 14832853149) (lf 1044926382410612748) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 7969930293024530235454) (lf 3457321) (lf 3457321))) (node (node (lf 123156108132496) (lf 6862963500321660567580) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906181) (lf 119853881704534) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369789603) (lf 127554489204756) (lf 15369789603) (lf 15369789603)) (lf 3178845))) (node (node (node (lf 1613957) (lf 85769020735499) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 9150503889449974857772) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 1130525562998865952) (lf 6510223433) (lf 6510223433)) (node (lf 811091) (lf 7674611231267590848538) (lf 811091) (lf 811091))) (node (node (lf 1712273) (lf 7114244107) (lf 1712273) (lf 1712273)) (node (lf 11584834534455804051482) (lf 8486511180285328752694) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526426865689) (lf 101164465160204) (lf 66526426865689) (lf 66526426865689)) (node (lf 210014640521278) (lf 7969930282029413957674) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 33537319477261) (lf 1008908577555300376) (lf 33537319477261) (lf 33537319477261)) (node (lf 125907571876035) (lf 8265096220299510841420) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195727) (lf 972874285931233292) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 7969930297422576746566) (lf 3522875) (lf 3522875))) (node (node (lf 8338730055520019054755) (lf 8264961085922410414108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 8486529214475047567450) (lf 120410282221763) (lf 120410282221763)) (node (lf 1892455) (lf 127556100014100) (lf 1892455) (lf 1892455)) (lf 3408231))) (node (node (node (lf 352267) (lf 918834388870463542) (lf 352267) (lf 352267)) (node (lf 11879694480) (lf 9150566939844758159404) (lf 11879694480) (lf 11879694480)) (node (lf 1728595) (lf 1130514568553513002) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 891809493980594208) (lf 958565) (lf 958565))) (node (node (lf 46731190542357) (lf 125351439925259) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 918836585679126586) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905995) (lf 7453160222693544607756) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 972888581998313546) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 1026932871938015256) (lf 4228128799) (lf 4228128799)) (node (lf 8412634141899923931268) (lf 8412724216084984234060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555735073) (lf 7674755338759085572108) (lf 53332555735073) (lf 53332555735073)) (lf 3227975)) (node (node (lf 127005875364007) (lf 9150503880653881835548) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249052440094493458500) (lf 137998105485324) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8781695141208057757862) (lf 7010483406417541988374) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539313))) (node (node (node (lf 95118293049477) (lf 102261695397895) (lf 95118293049477) (lf 95118293049477)) (node (lf 1507506) (lf 8412553067204515938358) (lf 1507506) (lf 1507506)) (node (lf 102762974726248130400632852) (lf 104465953628222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 7969876233336327274528) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100066162565266) (lf 981870486713761816) (lf 100066162565266) (lf 100066162565266)) (node (lf 4228358177) (lf 8486484160886587736122) (lf 4228358177) (lf 4228358177)) (node (lf 9224362949183415074970) (lf 8781343810401557757964) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 972886383511928902) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 136347495612440) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 8486484175180238897236) (lf 1646665) (lf 1646665)) (node (lf 141302345441441) (lf 96767358222356) (lf 141302345441441) (lf 141302345441441)) (lf 3375445)) (node (node (lf 6862972516324592599178) (lf 8412724189696705167388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8117504253868195217548) (lf 137999446966292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1630363545429098570) (lf 127555161210902) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 136348770959384) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 8264979109117012951084) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130517866014703642) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 1044953870872805398) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 1117004865827602443) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 981884780365398070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 1130534362313244752) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105595) (lf 7969849215037097885734) (lf 2105595) (lf 2105595))) (node (node (lf 120409073901723) (lf 954863182198259736) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 1035937872303800392) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 7231889365801174908940) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 1044953873557159998) (lf 3391789) (lf 3391789))) (node (node (lf 2886000675) (lf 774704903586414620) (lf 2886000675) (lf 2886000675)) (node (lf 14564335817) (lf 123152416637014) (lf 14564335817) (lf 14564335817)) (node (lf 1876069) (lf 108863462883348) (lf 1876069) (lf 1876069)) (lf 3408225))) (node (node (node (lf 188423) (lf 837764092583575563) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573325) (lf 1130496976098770982) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 936849887898239002) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1008926172627337306) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 1026920777712959542) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426767385) (lf 909804095509004300) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 15570763952) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 1116994970222805016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 117111747322053) (lf 9150539935839179931724) (lf 117111747322053) (lf 117111747322053)) (node (lf 123160269373598) (lf 7453340366678639755276) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440961) (lf 8191327257303536304202) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 8043618171436002656284) (lf 125905692565667) (lf 125905692565667)) (node (lf 981897982156300426) (lf 9150621008329054142554) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 128108608643239) (lf 999913472794427412) (lf 128108608643239) (lf 128108608643239)) (lf 3391851))) (node (node (node (lf 1400971) (lf 1008906378532012043) (lf 1400971) (lf 1400971)) (node (lf 11289668611578869858322) (lf 8486529189186280128556) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6107619411) (lf 12349472885) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 999895885037682720) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 126450951569419) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 8265096210403906191418) (lf 516151) (lf 516151)) (node (lf 12765570287955625000986) (lf 8781325796003048243212) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244303) (lf 127557308907600) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 116554004594712) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 9150611993433217990732) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600452128) (lf 8781559983183671934988) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162443)) (node (node (lf 126456052433063) (lf 8486457122796149047324) (lf 126456052433063) (lf 126456052433063)) (node (lf 12249052438445024641036) (lf 138002266234954) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 136904835916005) (lf 792723704437309462) (lf 136904835916005) (lf 136904835916005)) (lf 3375481))) (node (node (node (lf 6346382602072256233604) (lf 1116994970222805003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 900819986804178998) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 936853183950094398) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956299961) (lf 1044946174962384928) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 48930482233365) (lf 85769020735512) (lf 48930482233365) (lf 48930482233365)) (node (lf 21475344416) (lf 8486511182484352008250) (lf 21475344416) (lf 21475344416)) (node (lf 6241869901) (lf 7010483400919983849484) (lf 6241869901) (lf 6241869901)) (node (lf 3375389) (lf 127557845844056) (lf 3375389) (lf 3375389))) (node (node (lf 2214830105) (lf 119853881704472) (lf 2214830105) (lf 2214830105)) (node (lf 48933703852101) (lf 8486511196778003169364) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005191840) (lf 936833390257324052) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490133)) (node (node (lf 837765199679471754) (lf 8486529180390187106332) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898083468) (lf 1130488178931875862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13355938164155175485482) (lf 127555698081814) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359103))))) (node (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 1351112876580225036) (lf 1116978477548781596) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 5302214727) (lf 1130525562327777302) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 1044939577221431318) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 1026930672914726923) (lf 253963) (lf 253963)) (node (lf 101717107957927) (lf 8043699250522946633782) (lf 101717107957927) (lf 101717107957927)) (node (lf 120960776315076) (lf 1130514570432561222) (lf 120960776315076) (lf 120960776315076)) (node (lf 136904835801273) (lf 1044953871543894048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 50031738740763) (lf 918828887084204056) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 1035930175990972474) (lf 5033746499) (lf 5033746499)) (node (lf 6241820749) (lf 7969714092754625363980) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 7969876249829001691198) (lf 3522845) (lf 3522845))) (node (node (lf 87046200935750735069642768) (lf 1117015860944044056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14027399367) (lf 9150611997831264501844) (lf 14027399367) (lf 14027399367)) (node (lf 6913040483) (lf 891800691847462932) (lf 6913040483) (lf 6913040483)) (lf 3342681))) (node (node (node (lf 1409392645) (lf 918820095219302428) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 8265042159511796252716) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297862) (lf 1130496975696117792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 7231844337501482516506) (lf 974965) (lf 974965))) (node (node (lf 5436088337) (lf 116555346771975) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 1116992771199778870) (lf 1531963) (lf 1531963)) (node (lf 48934106505241) (lf 138004683096174) (lf 48934106505241) (lf 48934106505241)) (node (lf 1941725) (lf 101166882308138) (lf 1941725) (lf 1941725))) (node (node (lf 8043618171440365453450) (lf 1035927976698888216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 1008916274808094792) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338139) (lf 8191120057635816423436) (lf 6510338139) (lf 6510338139)) (node (lf 3277107) (lf 7969903274725300846660) (lf 3277107) (lf 3277107))) (node (node (lf 12013838499) (lf 774704904928591900) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 126450951569494) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909316706469) (lf 104465953177620) (lf 125909316706469) (lf 125909316706469)) (lf 3375461))) (node (node (node (lf 13422952580) (lf 1008900880973791243) (lf 13422952580) (lf 13422952580)) (node (lf 12819226791) (lf 1026915279752052780) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 1130517866820010022) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056403) (lf 7674593220167616217120) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 1126004372998013082) (lf 900822185827434554) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904298930377) (lf 1071933684510261260) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 127556100948030) (lf 3252619) (lf 3252619))) (node (node (lf 120957017759898) (lf 1035937872303685656) (lf 120957017759898) (lf 120957017759898)) (node (lf 125907571875973) (lf 112157300277324) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690051161) (lf 7969876222341210996748) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178821) (lf 1044957173300052048) (lf 3178821) (lf 3178821))) (node (node (lf 15369281669) (lf 7822338307344378200092) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 1035951066711900256) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 130857453862932) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 81000833945388945089052676) (lf 918836583665713163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 1116987273641803820) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 138002266718282) (lf 14698569875) (lf 14698569875)) (node (lf 974903) (lf 127555698163744) (lf 974903) (lf 974903))) (node (node (lf 84023517438318590189256710) (lf 774704900767711256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911309471) (lf 981886979388653626) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245066955) (lf 7010456379322219577356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 1071978768916922462) (lf 3277077) (lf 3277077))) (node (node (lf 10805829783) (lf 116555346771992) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 1008922871206690900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 8781623033578455236620) (lf 123710025179297) (lf 123710025179297)) (lf 3440973)) (node (node (lf 58827831877675) (lf 85769021210652) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 96766419443724) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080093924) (lf 855780696290476054) (lf 136355080093924) (lf 136355080093924)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 100059182202891) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 8043600165833586163756) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1130494776270176282) (lf 7449731143) (lf 7449731143)) (node (lf 909391) (lf 1044943975268007958) (lf 909391) (lf 909391))) (node (node (lf 1433745) (lf 981896874993221643) (lf 1433745) (lf 1433745)) (node (lf 135802505339063) (lf 954863182332723254) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 1130534361642156102) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531562716496056) (lf 127555161325604) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8043735289215570313288) (lf 14161584323) (lf 14161584323)) (node (lf 15101305051) (lf 7453232280287582666764) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 8191246185913173721150) (lf 3309863) (lf 3309863))) (node (node (lf 1008894837821505680) (lf 126450951569432) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119311039013061) (lf 1008926169741606998) (lf 119311039013061) (lf 119311039013061)) (node (lf 7181492323) (lf 127554086502420) (lf 7181492323) (lf 7181492323)) (lf 3473755))) (node (node (node (lf 4630814725) (lf 1008892084880637963) (lf 4630814725) (lf 4630814725)) (node (lf 4228243499) (lf 8043699245025388494892) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 1130512368859136032) (lf 5436448841) (lf 5436448841)) (node (lf 974947) (lf 7231889373497756303386) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 123151745466379) (lf 14026940557) (lf 14026940557)) (node (lf 34638576115739) (lf 981884781439172662) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287332377) (lf 747674506507747340) (lf 53332287332377) (lf 53332287332377)) (node (lf 7449862207) (lf 127555698245674) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236557) (lf 918836583665713176) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115941660810297348) (lf 1117002666804592712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376087639) (lf 882802293383659532) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 8191327254005001420868) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 7822239228152575868956) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 8486511200076538052698) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1044961022799544484) (lf 891817184522125332) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3506533))) (node (node (node (lf 1138699) (lf 1116987273641295883) (lf 1138699) (lf 1138699)) (node (lf 11879694508) (lf 8412697176895033917484) (lf 11879694508) (lf 11879694508)) (node (lf 1008921229322190992) (lf 1130507971483648042) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 101166882226208) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 123154631311456) (lf 14161240211) (lf 14161240211)) (node (lf 4094124061) (lf 7822338323837052616762) (lf 4094124061) (lf 4094124061)) (node (lf 52233044189259) (lf 792716007184711692) (lf 52233044189259) (lf 52233044189259)) (node (lf 3482023) (lf 972886382975057990) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 112155958018072) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 8486484170782192386124) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018337) (lf 8191246158425383026700) (lf 53332690018337) (lf 53332690018337)) (lf 3342661)) (node (node (lf 88859811120685952352403462) (lf 8412634117704157593628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150621013826612281444) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 8191048005539336503318) (lf 135805189808295) (lf 135805189808295)) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 981886982677020730) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824083) (lf 837769592020877366) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 138003608895582) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 8191210140623480274976) (lf 16712130743) (lf 16712130743))) (node (node (lf 10604437650) (lf 918820090991050776) (lf 10604437650) (lf 10604437650)) (node (lf 105015844126878) (lf 1116994970223034426) (lf 105015844126878) (lf 105015844126878)) (node (lf 9224371956933029675210) (lf 7674539165976971395084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 999903583229689918) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 125351037157400) (lf 12819095707) (lf 12819095707)) (node (lf 126457260597442) (lf 1117009263874195540) (lf 126457260597442) (lf 126457260597442)) (node (lf 123709890896033) (lf 936831191234035732) (lf 123709890896033) (lf 123709890896033)) (lf 3211601)) (node (node (lf 102816082665643) (lf 8486484144393913319452) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323533) (lf 1130525561656688652) (lf 130306155323533) (lf 130306155323533)) (node (lf 61030076801099) (lf 936845489583292438) (lf 61030076801099) (lf 61030076801099)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 126450682494987) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 7527109346167288709164) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1130512368456482842) (lf 14966989007) (lf 14966989007)) (node (lf 16040902830) (lf 8191291199919214952470) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695883) (lf 1035940071326973963) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 8486457137089800208438) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1130534361910591562) (lf 53332287348821) (lf 53332287348821)) (node (lf 958525) (lf 127555161341990) (lf 958525) (lf 958525))) (node (node (lf 102814874558611) (lf 837769590141796376) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 981894675970048072) (lf 15235342531) (lf 15235342531)) (node (lf 15101305045) (lf 792727002301153292) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 8191291221909447508030) (lf 3522857) (lf 3522857))) (node (node (lf 123156108116112) (lf 7379472334386467536924) (lf 123156108116112) (lf 123156108116112)) (node (lf 14564270277) (lf 1117012562409111638) (lf 14564270277) (lf 14564270277)) (node (lf 15504007363) (lf 909820588183601172) (lf 15504007363) (lf 15504007363)) (lf 3211615))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 954857684774584364) (lf 7449600047) (lf 7449600047)) (node (lf 6510223377) (lf 1130534359092019232) (lf 6510223377) (lf 6510223377)) (node (lf 811059) (lf 7969759136447480545306) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 9329000534) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455803985946) (lf 1008906379203444790) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526963769417) (lf 855760899175251980) (lf 66526963769417) (lf 66526963769417)) (node (lf 210014103650366) (lf 104465954111550) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 51129505521677) (lf 1026922976333217816) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747289283) (lf 8412670172889455689804) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195679) (lf 127555161128972) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 1044949476047454278) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 9150404801462079504412) (lf 1351717) (lf 1351717)) (node (lf 120410416439491) (lf 1026940568922259546) (lf 120410416439491) (lf 120410416439491)) (node (lf 61029808136231) (lf 999907975236206612) (lf 61029808136231) (lf 61029808136231)) (lf 3424615))) (node (node (node (lf 614411) (lf 954863182198259723) (lf 614411) (lf 614411)) (node (lf 11879678096) (lf 8412724198492798189612) (lf 11879678096) (lf 11879678096)) (node (lf 5839167571) (lf 1130517867088445482) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 909823892490108960) (lf 958549) (lf 958549))) (node (node (lf 46730922074117) (lf 125353654567012) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564735) (lf 9150503897146556252218) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 7674521151578461880332) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 1071967773800644682) (lf 3326221) (lf 3326221))) (node (node (lf 6375612447) (lf 1035940071326973976) (lf 6375612447) (lf 6375612447)) (node (lf 8412670170696942895236) (lf 1008918473831350348) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332287299617) (lf 7969903243938975268876) (lf 53332287299617) (lf 53332287299617)) (lf 3260743)) (node (node (lf 100067236438178) (lf 8043735265026314502172) (lf 100067236438178) (lf 100067236438178)) (node (lf 100344237589254090412032012) (lf 137999045009434) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076843046387410583718) (lf 7305631311597431685142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359091))) (node (node (node (lf 112710479093893) (lf 102261695397899) (lf 112710479093893) (lf 112710479093893)) (node (lf 1458340) (lf 8486340043499488362550) (lf 1458340) (lf 1458340)) (node (lf 102762974726246480931749908) (lf 114361558278224) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 8191237162221244547104) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143619768341) (lf 1008892084880637976) (lf 18143619768341) (lf 18143619768341)) (node (lf 21475344444) (lf 981886980462428218) (lf 21475344444) (lf 21475344444)) (node (lf 1810525) (lf 6125039685380314759180) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 127556637884486) (lf 3522841) (lf 3522841))) (node (node (lf 14966841503) (lf 1008926169741606936) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 981901274113589332) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345375905) (lf 855768595756695572) (lf 141302345375905) (lf 141302345375905)) (lf 3391829)) (node (node (lf 783720904639398026) (lf 8486511165991677591580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 16845766676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1630363545429098538) (lf 1071953478404653078) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 774704900767711243) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 837764095804915756) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1130525562596212762) (lf 16040714443) (lf 16040714443)) (node (lf 24696963152) (lf 8781623039076013375510) (lf 24696963152) (lf 24696963152))) (node (node (lf 927837191354318986) (lf 1117004867103031372) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651826838) (lf 1008906378532274230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1130525566756962392) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056429) (lf 8191210143922015158310) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868947) (lf 100061329932312) (lf 120409073868947) (lf 120409073868947)) (node (lf 55530236715075) (lf 109958277021768) (lf 55530236715075) (lf 55530236715075)) (node (lf 14832803997) (lf 7305676342096147333132) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 8781623061066245931070) (lf 3440941) (lf 3440941))) (node (node (lf 3422904355) (lf 8043555121041219354652) (lf 3422904355) (lf 3422904355)) (node (lf 15638077641) (lf 1117015860944044118) (lf 15638077641) (lf 15638077641)) (node (lf 1603345245797105732) (lf 111062486171668) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3440993))) (node (node (node (lf 319495) (lf 954857684640038923) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 954857686116761644) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 138000521805862) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023651) (lf 7674701303260138422298) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1026940568519524363) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 9150611981338590085174) (lf 105015911211163) (lf 105015911211163)) (node (lf 103972048137830297449857048) (lf 936825693675880460) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3187075) (lf 130854233178222) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397517) (lf 954873077803057176) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840344261) (lf 981896874993303628) (lf 125907840344261) (lf 125907840344261)) (node (lf 1008928926708908190) (lf 7674701295563557027852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473729) (lf 1044953874362466378) (lf 3473729) (lf 3473729))) (node (node (lf 15369281699) (lf 8412553052910864777244) (lf 15369281699) (lf 15369281699)) (node (lf 981896882577490058) (lf 1117012562409242714) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407277777095) (lf 127557308121108) (lf 131407277777095) (lf 131407277777095)) (lf 3441003))) (node (node (node (lf 1663115) (lf 1035927976698888203) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 1026915280154820652) (lf 1499315) (lf 1499315)) (node (lf 14698586323) (lf 104465416757310) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 127555161292832) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187332) (lf 1117019159478976523) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516143) (lf 8412670162993851039802) (lf 516143) (lf 516143)) (node (lf 12765570287955624935450) (lf 6125012663782550487052) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260687) (lf 999917876343980120) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 981901273039798296) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 1035940071595622476) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738332016672) (lf 7969930265536739541004) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195211)) (node (node (lf 19864535076) (lf 954848890023739420) (lf 19864535076) (lf 19864535076)) (node (lf 12249052440094493409292) (lf 137998104690700) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 128108608659657) (lf 792724803948953622) (lf 128108608659657) (lf 128108608659657)) (lf 3408249))) (node (node (node (lf 7526974222789667537028) (lf 1116994971498381370) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437260579116744491030) (lf 8043681236124437119030) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 990910679573217476) (lf 1130517868430622782) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775456441) (lf 7969930276531855818784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261056276323049494) (lf 1116978477548142616) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 21475328032) (lf 1008908578226700346) (lf 21475328032) (lf 21475328032)) (node (lf 6241869853) (lf 7231844329804901122060) (lf 6241869853) (lf 6241869853)) (node (lf 3391773) (lf 1071975470918910040) (lf 3391773) (lf 3391773))) (node (node (lf 53328528777241) (lf 1117012562409111576) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912455614661) (lf 1008922871877861460) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445746397716005126304) (lf 972862187813158932) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359063)) (node (node (lf 1417261) (lf 1026906484061798428) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1130496975025029142) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 7305766419586253045782) (lf 15906676941) (lf 15906676941)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p31055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e143d188068eef1fcc3bb50898d2a0b6c8444fef85ee3fbc397508985ba29e2843c6650a521ad2842c05b0d2a07ec0fc801d013240320a7c165029d408e0b69022a107096c17182b4a103106430c507f982217c460d507d8832027a605c16f05dd2fd6054905c97e7092c30c4bdf97ea2fcc5ef812d17c12fce099812f17e52fd65fa8c0b02622f8a83dc04320f3024430c502b82e640aa7d9c0331f6541de04d809d05dd41d63498c551f62314a839c19d0b6e073a146c173051a03ca838c0a9008541be01e80890dda03aa836c7ff0e5d41ae62285b7190d3dce31d869b1ee61f5a834c6b50ffb1a6c7b987fc8da31e9c36887fd0d69419e7ab87a6a0cb32248308c9aa0c700dc03e50618842413a82fc6d90fd61b4a82ec059006201f282dc6950c162c1a82cc04520af1a84018814aa067104c81950558dba0222829c30320a302241b186dd0f331f6c3aa470f8e1e1e643ac4c43807e0104621503380b21a4c819504f8d26150a824c6930816103c6338fb118c9408e02d9022a0873ec46455041818a1b7a7c9c0331f2540de02f8413013d30ee35f81d68dbf1b7c04447098fb61bba376c6ef0fb61b7236fc6df0de20392375c05300aa3042363c7eb0dd51b0e123828b03ad1afe0098042805300a4827903088130564072414f827e40ea014c02901264102014cbf1206e41448218c37014608f4028802918b630ec820817702e605bc6528c09184604bc0a780f717f5053e062803d0812053c3638089045a312c0eb827b01ca1bac37686bf0d861c2437d81870a4e042a820d0372082414261dd03720a208f434a82ef17e240dc8289043186e007481c8c23025e00a462d869f044e068c625822d007e0084051814f00a21a4c04d817702e60f046528c09192e102406284d720911be63f686fa80532fc481b9051208630dc051814f047a01440ff86950d2608340fe8c3b003a00840149039184604bc03286d30d7e1be4177809b02ee05cc1e08ca51812325c06284d70215414634f8695044a08a402e82432095413e34a9015811a4052826c229209706940fe47518fd61d42824c10b0112411e37d90458fda1b6a821c16920831a5481fc23d05dd40f638481868d8f031401e86c6a0771a54349812580b60492363c6d90db61b7435f86c30d8e1c2437d86ef030e042c29280e6a07305bc8065037a06e1a54177808d049a31ca81bc23d18e540d60198042a0530174814503387c60ef27cfc05f1f3d1b2e365870ea06300c4021502f900240b63f987bca0570a3407650238d2a1a4c8115029848607e2813c3970091053e0a786950d2605440a98c231812409602d9023818e04a2810c12d17f51026349840d0812407e6478fb1192d0bce046808f05e54076123901b8346075a80cc1a303b1405e40287cf8c421b3e36787cea02b023c17750138d3e191401980350b613d6632d86b31eb219d2808c0351efd403e0548046a01b1a54349900b80b604a27adc4210a850bb632d8f5a85d70bb404c82eaa0130cf40d7c51d08fd06b60d681af0ca1401e26290058bc21a22801c50502fe156a800c73905f101c603883fc9fff1f747fec6d10ffa3fee32d86b48d9b1f84366873d05ed3fe612f82749fef05dc7f182ee9feb19bc7f9c2a30d193fc67d180229fdf1b4439c4fed8ab6195c22b879f0ef211d27f5c7391fd31b443fe8fe49fcf069401b81c89fcb199c35a47298e721ffc3944fe3813a15027f0c7770fe61e727efc09d05e13f7621a85589fb7144c3544fd981c60a0a380c7010ef31f8c3bc4fd7819a19423bac7750f131ffc3c44fd5816e09327e9c6cd0e5a0a0a7e8c7750eff1ffc3bf4fcf8d2a0b14163826d03ed3f362908071031605227e5c66b09463f2607184928307060c17f4fc7848207da7e2c51d0bfe0d241f94fc389861ae43444fc18d62187c3fe87ff0f91114e33a85590fc21f8c3cf4449889202442294fbf8b561a9c23f4fbd8cce0b741404fbb8cae126422b84729f73069c0d282c89f6f0b14164805d034a090c0fb4fb58166010a7d9c3a100913e0e1898f829f63017c20d831307813ebe35c85ec85931a541644fad8eae1bc63e386f09f5709841394fa9812e008a7d3c6550b4a3e9634d87ab0fc61fd27d1c1a7035219427d0c41b06d93e7e20e83c09f3b1a2433683729f3702e41ce80449f3302c40b3818c9b8314641fc4db79b8235c42468db68d1f19b4347455d8a4e15727cbc0b100853e5605883970089065e28c83fc8323065c04681909f270e7c0234f918c061aa27c7c0b3008d3e361cc80469f1702dc12a4f8988721d447c3c7eb0ed93e1611f861a9f07017c20d83b89f031a7435085828adf15dc2b786a88ac715a42b186a88a7b105c228808d0a7d14e629e809b0a7115ae0b5856b082e14fa7bfc0b5072601127bec69b05ee1fc43f9873a9ef7071c0df80229ef314843544f7789fa0e9c7bac4db0d361e247b9c7ff0fdd3dc612281f89edf06ac0fa4f6d8ca619dc2d08f6b8fbe1ea63f987a89ed313f47b3c2051ecb1a6c39087d10fed3d8e3018f618a321aa27afc4fd074e1382223c4f909b910fe21f8447013d3d76329865b0bb6181c7adc6770d663d663ee8f578ffe1ff27aac0cf024519e632986610cf13d4e230846300453d4612d82d905960aca7a7c4f90a4a117426d41df839a077a33ac6530ce9) (ReplayFast.packedGroup 6 0xac41d485f10d5e43ba1d4c63d0c8a176c05986a10d3a329426b90ed202607ae2bf9121193904361d48c0c801743543af8c5707fe024411686eb0d26191431e86950612148c83084171886176c0868c7b17ba31146438c31192e0ac42db808915ea1b6c36e87ed0fb6002c3aa911d06c5043631e8c570c8a1bac3af830920c2176c62184170a460ffc048822d0d2a04346208c79184e00a418385b7011217c436e910b160e1f6c082875514060d8c1ba9058821b310c1ff86930d2a0ac40f5841515ee17c461b80a701121b6c3f686fb21c204320f5c1eb20c91056158863d0c8a176c62183ff0d2a10542f88007160e1fb436d8089014e30942db8c2e882b0ffc61b80a701121b6c3f686fb204204240608bfa8613109c1ae841521be1a74350857f07fe08b41848c811892329461a8c9b219e00fc05390b9000d0c2634984d70612448461680290aa217c45d851218d261a5415886af15e2154461b44278122191431e85db084e404c89090dfa1be31ea890d1211902329415891238be243ba890c4d721da442c2f88028a1db1abc6535013873e17a4809804681db434407650d9a0ae3e5a86ac0ef21a300447cb4c91816e447a62bd121217530c664880a71861309e63f80a718591d7e375875f184e435462a8c5b081630f401f822d0d26434404490d90ad6448c62b50d198b6102c61e803f0166313c36e87db0eaa1abc876830722260d8c1ba80451f1f00440774c278ebe1bac61390d498a300c47c74c27984e315462d840b187a00fc1168c510112029c62b841721a23162628cc5b081630f401f80b30dba1f6c3aa90d118b243b420b83072226315c1b1837506ee3144026c03500991d7e85d8c55221e315c2008c3d007e08b4375842508461d7c0449123814a2f94888c03120e11d7e62a8c53060e304462c84d708021bac36d87ed0ebe0eac1e283c718a22f9401a9070845b4444117822d188144468888c4ea243024488fc23f04a944761ba804a8dcf1f1c373511b883e43d288ad115181144666338c4d0be231ca26ac4d5099e3dca864d0c91899445e048809d04a9410e3579042a22b17c45ff511398b616dc61e4be18d421a4c34f805b00b2017c5f083f92202306a888c233187941be13e906ea21f106485d510d82be058c6039023183d442e62080290d26191431e85db18f216dc5dd51098faa441e3a2874305fd410e3499042a093412463951059f62176a86ac6930a864362647d0d518e50c261849105191e441c35790cea20f31fc20a8c78991f441464e8415191d441620c84231911440e21284191935433e3498695191631646528fb10562433c64a5101878e224287fcbb10a522e5287ec6930d2a2bc42948ae6a1db31642108c52a18f056c0ae8c8085db194c1764f758052310434986450c7a0d747ba50bd8fda1d7a82dc05d0472027a1dec05f0779063e05b818e9eeb176c2db860b1775311e3a987550fda1f6c3af86dd075602241e3822d17d642f46274bd981220652376c0890dda039a5eac5b720b50f0634983ad80be0f02184c417084232220f6c23b013d07ae6488c9d0be207aa003c6fb0e321d7c00341eb86ba191431e869521da311a0d0c249218d066e2a18421084a323a005c7190df6014c004800b061204240f484ff05aa3dd2003c2b1045e056c029869509b2134c08785f1075a07b443c81eb0786001c0cd81a1033e07fc355810902560b540318f7317aa2f6401b8082a1f7109487a47bd8f7a1fcc87cc8010d6143de04e8542a1eb092430c50f3846630fa878c425217543be6248ca50c8a18f434a8c8b21db176c875c5b7160d42f611c90bc990b024412a402980523212874c24b05dd439e20f8618a1cb1a5402e824503fa0084349841f0781438e1228618a1bf437c64b50e1a04230da86cd0d9189d1b863708088a1bf1abc64a50dd980e135c602501f994a135c349901ea1b71a4c63c8c811f62135c63d50d9a1a6316a86bc3c3087141fe046809904990ea683f8c22821f08bc15880090016043c1d481eca1ab1abc63750d38d5e3162837c48f20dd1b6636c8088a087410c64a50d18d5e313a867c5f115ed1f663f987d90c75433616e8a6ea18b0b7486250cb8136026430c50758d421a7402a805100ae309c5f28c5520ea40cc247857f18ae154445750c9845e3182863c5cd0c394316349869505b629c2861c08d04a94116046809904a91b060068089208a1b02825c05d209543060ba80ee8e971f6c3a5475b8e6e1d6a85fc0ad04a942f602c8695041e07e285dc23f0c31417e82f8088a1731fb485bc6db0111411e1588089208e04227c3c08908723e1c36c50b5989a0ac4630509f80ba427a361c1a30d8542ce27c845d0a4a1372858c16f207d42be05b9062a127194c84950ad85a20bfa855c2cb21530b6c17b509f8d2a427a852c8010e631fcc39847098e121c2a850c7730e6e1b5a831c23b04a9086602c80ad0432418a606d0a5181a1a54850803320e2010c7cb8bdf011e02344e082ef05b63052853c7e10e79429632490a3836e09da850c6a10296415c838509f835609040fe509d8cee426e34d87df0fe61fc238ac7d10e2942660198276a12f0044018814d024d425611d901aa127196c33b509190021e2e3f9878aa11f0234021508d92fa14bc4b95001a1061cbe39787ff20011f863f187e0a117)) (q (ReplayFast.packedGroup 6 0x234005419b817e03dc072410d80b61a843498695212d002e0a6903a800f001c84f800b021a092430b85c11841002e0058649021f07a413b408989020d62005c00b18c2002c6338007001602240cd82b10342043a156c1a30391066e84f8c4c8113001c005909f0112313415881a10336010c34982a9811a02442a1419b989a066c6374089800e0924840808883431a84349869f0d2a00c482b803517be0fec4de89c1074e26e2087c0b50085022600381a10492002c0ad909f21921bac87a8091084a0aa4626835d0062022436d86dd0fda1f6c37d87190eaa043c30b909f03420d742da85c1055a0ea41b18c8c8753101c2008c8886cf00d4021400b8016001a1aec69d0d4215fc34a804118a6322c6448c2f0562154443841a188460682005c22d016608ec84f869f04a240c41134007800e002c609430980ba3dc2003c00700163182084c2450c39011621085da800f001c0058045021205d4324863d054231cc30590888213002c0228c8e800f002c633800b008a001c63986af18de444434990f700ba1a7c34a904d03f1001e005804521e61a4c34a9119187e313485a904918e621d457b86af05ba001c63787ed0e1a41848398c64808b1a7c005804500ba091434a81f903fa0694114801320e10116865800b18ce002c0848309189a0ac405c86930ad61a7c34a864718de135c43781e9044630e450d820317d200c404080451efe3e6c8048bf718c631ac2378ada8613042420c86930a86002c88882a98d42052462682b10d261a546158be918de04bc26b89bc821304240058c3e8213002c08482a9084a413a156c37500890aa615480311f2d0aa6350869f07f231341588be918d21a4c34a83c715a2135c63741e980663e5a084c00b21e6042401f815b00a63134158819d01121b6c3f6871903d207fc154408998d2100404480a718550aa605486a1028e4172084c00b0d421a4c34f83f902920aa434f82250d421a4c34e86950afe3134158810909ae26f45688af11436018c0c08be2855310942a1400b801602343249099008508b60198fb483d700c47da419b89ae1abc0f541098d2a2fbc61a8c9b025e0f1c4dc4107871a011a005c6950016017411c81fd01661afa014d05f00d1002e322863d0d2a002c084810d02b6431c63d8c41189e00a483085f10bb631e488585b7020e2c1a084c109182a43c48864109a1e2431a005c6eb0d26002c084810d045a0aa40cd8c7b005202cc2f882ad0612150c1ae869321b62bd41c380470062415c5ef89f08613108418442ad816610540c6419b8d26066c64b86af1eb632520cdc2b106ba192431e82a10d261a540cd8367055a2bdc88a85f104fa312a156c35d03361a4c2a182ac86cf192431e82a108424314156c4d721ba09f4624419b85621a4c34a8a7114f2135c2f8819b19490aa61168109021a18f432286950bb60aa463d8c4118f200a405985b70be2109c88542a98c7a042432285db045a0434324800b05421a5415882a9188a301464b906b04fa29da154c22d02120434324863d00160a84154904f082e0ab2157c2dd13550ab615886930d2a0abc1568a70855f18f432285db055e312c2f89088855f1a5413e8c031812445487542ad81221a8434f869514f217c41d38a6b07f20fcc65380311f190aa615886490c7a0a8486284d722463292116c109021a192431e800b05421a4c6278c55187a2ffc62d827d045a3d6c869422d98b62f6c34986450c7a1a5462985db222629dc5568ac1055e0aac26c84d30d5617bc7b941098c9218f400582a10d421a7c11f910f0212303460a8c1b181e30445fe8c1d016609f41168423013e01642058be0845b303c5fe827d181a17cc5eb86930d2a43c460b8c1f091e29bc54e86ad05520ab426a410980160ea4084835d08464184887823f0c9218f415086a10d261a7c059809f00b20fe41168c7b21b631fc8808bea845b1a4c34a82b110a621bc43c886921ba0e9c13e8c448213443c11f86490c7a0a8411686eb0d26310c85d90f107fe042463d8c4118f232046008c7f060e123c26b8a9d039a0d9c6238f8b184d042687890bb221e1a541588109218a43743778c45190e325413e848f14dd1bbe350869f0d2a437426b8c49191609f453c8a6f074e12345358c9f07f20fcc0188f9482130ffc62186a10d3a15fc37790dd021203146228c87192a30c483746ef8d261a5453890fd189209f4603410987fe1a5426b90dd189230d488180c504fa029c53980890db61b743f687db0df61bbc084817f01c90ea6887823f0c9218f415086a10d261a7c6278c55187a2ffc059827d0752108c04f805910c6216c205c3f9074e21521d4cbff0d2643c46298c59091e135c54e400ba1aa1d7c62b810d00160ea4830835d016608b4349840b18f630b486d80290be22bd41c3905918a227c40978bea95eb320461686a10d261a742bf8c7f0aa22ec2205d06106ba04343758af520860ac4830835d0d261a5420585f110ea2bdc26b8007186a1fb436d80890146029c5f79065070e314257ac2b120c20d7405986930d2a30dc80f81eb070e416462889bd025e2fc20f5cca50d421a740f543a9875243647cc43a98c7a19142ed80b30d2a0ea463d8c4118f200a47ba85b70be2109e58381051406105682b8042875318f432285db05620ea46228c8717aa325a1d4c6930a86) (ReplayFast.packedGroup 6 0xf6a42fcfbf1182015c0288487090211547cc88b30f1a1e2c332852f0eca1e74803849310be232c29c84f90ab23cf46b1842d07ce225a42fc641188a237c35c868d188a237c40b80e30546217a803c4a7102d3f1e29384f90ab53efe288845f090131166228c9d8fbe424a622cc45193a234a7dbc11b0f653e863bb87a90b3e18d42394f9b8a0e0ca41ee4f9980a6015c22a845f118222cc64ac52f09c5311602b8055188a1f7c8168c949f2b117c2424f938d32014402a82069f1b015c02a8c949eff070c13b4f7584c209da7b8c05300a231e409d4ec58236052a631c05300ae01447628c6318ca23042888485063a0d0c1a48889112e10b41eb4ec589ee13e428188c1112e117c1a484848bf318ec37785f8992f015c02a85ff1903225c46e8c3518d732046474c45988a232c32d8c6b0ce931167628f71188a325c7b9c343090d311632d8c449ee3145c64bc8a5192e19ea762c65b11123b1433a4f6f8ef211ca7aac5f30e4217ea762c4a5116534b6377871a994f1f7c33d4c9da05a3272652c5231ff5327e1a485b0993b30c446e4c9b8fc2424a64bc4b5102d325646e8c8f8c1617e2646c2db056d322e16b82c4991314546374c878e0a1af2640c6ef0ec531fe3ce855898f720cc63cc17f102d31be08d84d498d712ec40b4c6986863efa633c5950045319629384de98c7014c02b845508be13844604c5b8ef211d262bc24305dd1dbe362876e98a71f7c33a4c51830a1582627c5950b26008a615c50518553136377863a9897117c20a4c1f89f6307a624d0a705f1311e0c58189013d311624a86749883014c02b84f70a1e145c6204c4380a6015c28f85151883230460f88a4987f426c33a4c3d84c20b0a61cc1a503ed30de2ff88dd1862234a61ac05700a230b2618c05700aa3082104c5890bf61f1439281b9041130be3f087be985b10c41ed4c2b80a6014416981810275309e859878d184b1f8433a4c218b1217ea60fc45909c130763868702982b144c2134c1386160e041b64163877a0eb4186819682c3058c0b08de6981b3b140af8df2981308dc6964c07804e00f40518c0503361b1c3694c0582660192601c51b029930066ae85b71a912ff6018807e97f705b4063812097ef180c1fd45818122023c30c457b8b021a942bd4bf1816600d47c640e582be09f40724bef8392098c13a4beb82420494067841497d305a40ca4be3873a012a128c0bb04a12f8620b854097bf13342a1459b8b3619425eec05902952f6e28f86a897af44440a24317862e0c543284bd580aa08bc8234b078ade064257ac25f04e5286e05d8254935710841b948758e520bda438d02b0022010a437c6c7207921a6007804290c702640c6485b847a3e2a42ac0b7031a1ffe04c8f8a8ff7147435447f985de0bc43fbc26705911fd611e82548fe7155c21c47f186060d823f7c30f06ad1fb6283869a8fd710841b647e389fa3df23dcc7b901b11f6e1e780668faf0e6402447d18d0e17b210fc21f0d511f1e836863a8f8300841aa47bb9f460722384c54f0916061c38480e68f731b1c37140db88de036a3dbc30b06e51ece13082c88f5b0c0c1b147ab8e861a6a3d1c16903191e867d285a28f2b1e2426d4791815e0fb404047878d360c463a182f8861f0c4418786508f0b092c178429f8d7a1d542ac42998532190c14f470f8e1e0d8a014c05100511e0e29190748efb010483947738d2a3eda0cdc1530335168e32a85a280d30144034406d80a201b2085c05302150d8e020836280cb0144032436180820d821b2c04106c9073e01f81ce81d700f407540e7807a039a074c03d01d1039601e80e48757015c1d5406780a2019a035c05100d511e632b847888ef195c23b44758cae11d21d7c057075d19de32986768cf7194c33d44738cae11ca3b5c2d10409169632a85a48b3f19542cf45a18caa16823b4c7e30f6d1d963f187828e5b1f8c39647138fc61c4a37ac7e30de91d7e3f187aa8d5b1fcc356475d8fe61d9238ec7f30e391bfe3f986fe89e71f6c27946e58fb61b9236cc7eb0db113c63f584f08e8b1fac3ae47438e8a1d0a39ac7450e691c963a287248e2f1d1438b47078e8a1c1a37bc7450ded1d563d187a08e9f1e8c3c847498f461e1239bc7a30ef91c9e3d1876a8e0b1e8c38247218fa21f0238cc7d10f711c363e887688df71f443d6450d8ffe1432377c7ff0f751bae3ff87b28dbb1cdc3c346db8e6e1dca364c7370e9d09763e3825c8d8b1fb43a4469b8ff61a6a35ec7f90d351ab63f8869a8c771fbc34d45f38fee1a6a2f7c7f50d3514363eb863a89eb1e54286425d8e4e0972006c6c9001913ce362800c89e31af40064409818a00f420444ef8cda401a26cc05d1f8d0ee602f83b881070164041408180b202021ddc05f07750efe02f83be83fb01740fe41f580ba07d20fbc05d03ed07e602e81f889af01747b741fb80ba07ea162c6950589135634984f089a71a4c27944278d2613d220ac69309dd01fe02c807e80fb016403e42c78d2a0b1a161c6950585102e02d8f548247016c091412180b60482093c05b024d0ffe1898fa0875302d47c9435d8fa21c821acc603044503b60b380ec8563180c1f941a182d6150a094c0b9089904362948a428017001c34a823d21860bba003c00700b61a4c34a800b02ca4344094400b800e0434350804320e2))) (q (q (ReplayFast.packedGroup 6 0x20ca897c7cb0c4944b63538146a21b1644886512b8d4a1a8c0cb857108fd44a6305835b8b120d6c2fa512784ca09da892c4f90a4e136a891c6090b1e17d2890c60300f6089288ec335068e008a88cc2d10372082a88ac2dd20913a563af87cc9bcb379474a827d1d6d444e3bf8492a21f142406a90c2a21b177c2d5510b8b5a1934139510383721692880c42f0c3d43f602f805b0a2a134a66bd0fd19ae0f1466850fd878e0f2c7054f6f863a3dba87bc01903ad43d63278274a1e73e4c2ad50f18882160a877cf570d6543b639b8472a1d714841fc50e189fe427286fc65b2139422602c805d0c02422286ec4c108fd436e3538224a1b3016402d851f0295434e24d8c3e90d3022c43450d1812e024c02f805b0a82134a84ec6532139433e2f787e10cf543261d384daa18f116423a50bb80be016c28890ba8cd719ac7ec50c388ae127423a50bb88be109a85cc5890b4142d63908732a1371f3c2f950998be61bec2cf5097844a02540458254a113070c1134c4d989a17da837c7fd0d65418616690609b0717cc36786229aef193413b4cfd9aee41bc6c1813119f93f4e7e988029aef35dc71250758a4e1372839c017012603d2677c133025a33ba62dcc5b0bdd3cf679e8472a0e3194c61f4d779aee04cc673506f825a04bc65b4d078262341a835c24103560762832c039010141860f3863b20da0aca0d8c1b103661942797c65103660b2273bc78b0f3a156a278c03f033213c273ace750a9a155c73b4e759e5e154473a505f8cc61aca82ec0b702d2027a82cc16b013d07d611c820d034a07d282bc5891ed9413e2d2904d9ed619da824c2d105f1411e2c485a2a0870f1c1e28cb8a07b19e4168909aa0770b447be501f8c42404e36787e4850b424426e427f84fe18cc1424cd38b6e334a7f6c23d05e13e663a187929f271d5435e40db805a036a7c6c05d0486027a7b8c51502953cee066900a8ddb00f43764f298076008a793c5971dab19c43284eb58b6217fc30080829abf027404881d90026011a6a3c16d018e03d264bc5f7191b0b5c0f282c28ff31d3c403878f0e42182c2fa85678c5e1ac210ec2ef057a1fe2056c21d015a020212bc56709a9093e12b808f049d3206290807b029931ee306862098f33d5c3584c4585a626ea621c699092e3fb2620c5870b4130de22b849708e9237e2dd86eb8dd61e9a419c4571065232e29490871183156c452c755100d20ce24b908708ea1de440143518a2e11fa107c35110660b4c10748178c161aca107cf8d0f86205c7c687c3041e1d3c39387211182232c6208c370be6195c4524817841e1c1402883511066014c09d813d102e31e446548c18e0a230240bc3511066311446f84c3102e2292460c20f06a23dc441948b385ae421a44bc33d090d083e1a88833188a237c284850b0a0a13fc452889711962304261845f2012083a271c63d0d510d461a888c100a6015c459845d0a5e310c2714c6388fe192c2d54c37841e015c0288487063a0cf41ee889691bb117c80448d384860bc2444c7c50e4a21ce1688206909714d41dd43ed88be11fa1a8cc4511be0d441f688cb0a0222947df84c5111222cc21a86650a523f0430588dc87db0d4428a8693188a237c35c885f0d52229428388970c0630dc42587c50e4a3e4a1a8c5150d26014c02a83510d520fb40a5814d023605e4439872f85960b6c39782b686a30d4463188cb192e30d446988970caa3e62631c351188a237c02b805100aa2374647872110be229432b8f990be6225c16883dd10960ca430088d290bf130c7df43ed988a237c02b80550d72232c1f6884b00f632023b3c2cb19190fb662288df0d72232c028805505a2081c38d87230e4a1e24393869b0caa195c4698c6311490f5e057844e86b7167c3af87be86a31d8c3778f8c86470d4400a835a841f083c444885f114a1d9c46584ab00a20c8c80f84351abe0f842244323841e222442f88a50ece232c255805707da225c21684491e75083e444885f114a1d9c465901309560f5c02b80551a8e0c8c44b8c7b1d662fdc1078ed498f7222442f88a507ae1d9c46584ab0a02404c6a3832711a6325c21a8323112e014475a83fd0826114405c814d18f6341a75ac3e3188a237c02a8eb51932084c35485b30d0609e26a3c88910be22943b388cb0956015c0288f271a8e10d479483e3089140c62f990218d9e1892809c88910be22943b388cb1096140432b901287db015c0288d5707da10d479d501f80720f9c1868352a027015c02a88dd05a2401e30585f89fbb1a2431f85ac8ecf222442f88a507ae311446f805300ae1ae46218c1f11821a4c3b386a89f7719342d84f3d8e6e1af23b3c88910be22941eb805700a6310c60f88c10d263cf432b80511f32225c19183dd0ece1de47dd88b29f33180c61b884b0e420b442f94f3d8a0e225c79e8c370bfe23743df88d30b121d7c193859e9e7b311446f8d638d721aa2621c78f0e423e321ebc4f707ae232c62085190a1e146c3c68897118220cc3bc832308b2205c23b43d789ee014c02b80510956358c60f8c43118220cc2898897085a0c8c1eb87670ef211e440bc0d5102d358e27b805700a21e3c3868d631182144c44b842d06460f5a6b1c78b0f3a12ac27b85271fb9217e029805700a23efc460885f09ee147428b8897119610b4632878f0e1a) (ReplayFast.packedGroup 6 0xbe293ecf6b0cf549ee39b8478a4f310a42bc517b88ce047c26a4c118a5245ec60852778d2a099c79352758626106c1dd52739e2a3c341bb8f0686230c44404527185ba2a42937c45908ae2e42936c26705ce0b0a935c49b173949a6161816f0245499e2c492659f4a1682931c319019e3ea41d6445188261142930c66d0bb5497e0c0817d13014976332852f20d1496e1d6841307f9496604d82f0a4af060447e5255803e0eb2929c5291721494628e834b0909493e3df875f2279493625b84a51739312616e8c489c5338a42d951358cbe44d2925c23903f9492600e801f03fa02741d652358132026c91a52478486302a922d19905fd490e3c58c7ea483110c04f523f8852306a91ec66705ba1aca91dc7370f5d48e620f8245246947b68f686290c5617ec8a684e0a3db18ec7aa878923d948de0d981a50b5948d60fe80210759326e64d8802a4670cfc886523181721142917c103058948b62ee8591244d42662c39098a31b17748c6522b8f96187a914c6630c1a1ac2913c66d0ba148963068b88a447149c2948b64895712bc255522188b2449290fcab7243b14bc8b64c1f88b21dd460f521b9eae421a3bac77508e548663a182f6973714bc5cd52179796149c5df5215813206527ffcfff0ce917f62c786130bf9484e16d8b04a42306942d8520f8bb6174c2f0836ca41b11042638578a4173d5c8fc52098bc2174a903c33f0b61481601d83fca4070d041fe5201991e182c8ffc721100a1aca624cc490cf147f61a691fb838a16c28a7c66705ba453a8fcc60d20bd47de0b2809ea3d71ab464e51e18cb63db28e1c23904a939ce32a8e72a323060409c517f835609040fe44ab8956125c4a051578cc6453e0e6876e9e5712844ae4e75a14a1aca739c5891ea9363624a8e730a9a155c73a846f1b1939ce8a78f2b0a9e39ca8a7c46f1b7a153c6c45135894230fa872c4bb229d1c260ab870897ab056c5ea505d805a470a2dcc6630b711d86058804a860b0c143b04c3b847630ea64ac60b22691f6e05287da98cb08f482e4c05804e3012606c45d19291df627c8c6482c30584606423184621df22aec4f90ab9437628b90dc986f14548f548878a22221a611c0272321306e290917e818f031c8ab4c1785ba3f923c2c1770f0930462808c3690e302cc438419b807a066a083c0b3020d303e029869300ae306c7d88c1700aa304484f8c0f21ca308c322863d23c147d63498695024e007c092809b075a05bc00344e982e213a226bc24109ad47ce1f4821723df47948f78080a3e30ef41dd845f061a1212637c3bd0776008418c8c6f03f547be009801503ee02741dd51ed8c6a13828f5c11b09a547a608d91e789aa193c16451e5811e02440fb80210775478e2128245013d47862db85db041d304e2108c12a3bf10c42ac51dd80ae22d47a788c2a3b7213430088d4910f046c8d54883898e130c4438329110547667b28206a3af099c14d51d589861a328e9c75f0b41473e26091cea3a3472c89151cf88be0d428e6c71d040d472e81691c98f9618828e3c1b91881471611d81dca38711bc06e51c18346076a8dfcc2f0ce946f631290130cf546ee13082c49d5f107c0844c4585963112683c4fb1a0d17c677c8f010be23aba716c329208d341e2848507139533c66788d071c5946e628b8480a36f31042d0858916bd2cb6306860b165946d633885910ba146ce0598254a3632e2c1948b60a35f3a5431044e9819e13a25fec0a917f946b60d281c8a357117c26a51a98ca20c3c815c59900451d5e32d875689b306ac26c48df8162457230bc0c72055185630a809d0c2d1dbe30686b310061cb43b482810c6e16ea3a9c5871882183446f46c586fa0f3c01580a508060c0c3b791530ea61e643628771065a12bc21c476f86fa0f3c01580a5093a128c196876f0871469e24e84a309522e028d2c0b322b9468e0258049012200541b651498cba161c8a48676a28f161c8a3879ca34314840a6519f8a3a12128cec4fb08b211ca7cccf9909b93e4e7c98560a33711a43284cf1826604b467851998eaa1d028cbc5ff1ef14656320864f0541464e28983f8a32304cc0518066a31f192c242518d8b2216aa8c5c1e71ea116e630685b8a313183416e905ea30f197c33a51859ffe424a863c11b22b131e627d90c68eaf19d463c87dc8de31d5c3cc86f120aa000c07351838b2216b2714c5ed0bd616442d845d98b0e167a2eac5d90c7e1752675cceb1c5204c46804ceb826604b467551818cb61ac28bfc60300f60ff28bec2db1ff545ee3bb879d22f314042ad517789f241a28bac6010d5145ce22b8472a2e331e43cd516f8c3217628b6c2dd1fca45ae17b91698e8620228b3c5150236051a8afd15f1f95459628a86a8a2c718040e18fbb04e545862c885d6a2bf1dfc3cd515d8742012a8adc1fd22b3099c162515782da03ba8aac5150299454e181837906c1403e018900ea04f00d4813476188020f141d5832d0e961d825ecc09b17b11876048808f0c3913a6274900a835b06b40eb5151863619428a7c185189219ea8a6c7210f1d452e07782a0a2931f7c8a3c7a90b3d451634a86a8a28711841aa5141898a402289fc327227b16242cf513b8a3615fa89cc1691f1944d629391350c6a18c489bc7bd0be944d629387f9224944ce28084ab22630c9c7d048338a02)) (q (ReplayFast.packedGroup 6 0x32529e3c2610bc6149c27c92110f3a156c0bc937b020641d43c68779278d4dee896937aa78f178c8ce831d0b561a9c9e2d11102994f0e2948b96a783104c1de53bf886246f29dec60b26514e9e9d38a3aa777182c9c28620a773490c59e53b7a75e41d29dac10323754ece13085ff26f6045c9cd9363269616ac2d683391ef54ec629385010cb612b4612878d100641d47fd93af82060b5c8dd53ad874a0c741f953a7966a194c9d3521188b21ddc3c5847320ea0c740819210a75728d416890f3030a256a9d4d02d1eae417a9d3c2d1265d4e36130939b009148de1518ff883ef09848dd877303ee3eac151938c98cf17fc91b82610592045c7bd8c66a74b1e2426e53a3830a43ca9d0c499096625b29cfc49f097225729cec26126c6008a9cdc1c704ed4e661688a428fa71d543e9539781564e5601c814aa727182c91e539189b24e3e14582c2a71b234c0b4912c91a70b2446982c4a7170d1c2d75389a20e20229c3c6151d7d325e3e587c9205a3d5c35886b70c5e325a9c2c7cb0f9240b47ab8c8f191a4c329c1c0910a8143e635690f8a70310741dd41f785920b1412181f6a4431af43a7922116914dfe2c885aea53b079494e50d38cbe434a9bec3c70c454dde0c282fea5434a849be5221874e4882908d3770ee64b7c2d880130d4e02ae0a3814b015602021a9c60b0c3d07de90881f7002600841a9537da6fa140c27c8b32a6fb2cd427e8b70a6f74ddc3b985ac9dab164476a507588b241d29a5c5950b264d2a9bcc5210bfe005403b834d24b547ae27d91ea8edf199c3b753778c9a165496f53758a0213ec5d95373976611645c0537181264c8a9b7c41d0a814db622b8f3c983f13ec60f5237a46e4d2a9b5cf431d0e15447a55369a68a0b0a9b3c1b503e6027a9b2c4f916f14d8e02d801925bd4d7e28f935f06760d3c1308bdd04ee06fc9a553618b1e18242fb50e585a243929afc51f04c212145ee827726bb11849adc4631ef54d6699d82c526af05a40a35355858a0b1c02e9344a6a724542518a4aa6a3016c02e82c6a69f25fc2518b96a69b12ec25084b712814d2e9a2934980464d1e08b92de9e2f3c5c25484bd16313c5e4a184a512d939be9a38f170aae39ba9a3c54f0a9a39aa736ce6d1e2a154478d534584da09bc0114bdd80b62f729a1c59503694d060ca8148a67f10d4312533d874e253a99dc147029602ac0ca525ba4b60fea3f1cb570fc62ec299cc63b0f123d7a921c3a719293d3e29292431e9d410601e9040a0bf163c3098c9720bd4cde31882d70bee111c94fc1e5253d4cd6320847d0d114cce98882d7266345ac359530f8c164cc41d3930ea66348f4544528f8b564a3c2d9532f874e13f480385f30c7607943908f5705860b5c986532d88aa11fa995c52f23014ca680f9092a64f0b5c98853258bae174c211836ca64702640bb8fcea64317fc919531f8bfe4ac298ed23d05ba45aa96bc1e525ad4c6e29484a10ead4c663fc84daa62f14bc3585315955213f4544531382061382987cc8f261a079416b929f261d4c46337826722970b0c16284d90226045c8a5471f8e3e1cf417b82ff05ae05e4161814d03ca0184103530f85ba2aa46068a9ea61b182c2fa862f0d654c2e38f873d0ed6082c0f280610586053416b817905f54c261ae93078e7e0bda982c7a705ae43ba981c6ad0e760bfa608c49718214c0628084f916ed400e2949002a5ff0d7c2dc52fd8a0a140c4e952fb8f1a1d947e552f9861a0efa97bc50309f22d4297ac50509f227c2459cf5711654bce5d88c0d173946462829190a4a7149c92952f18a0613e45a652efa5de13f427c8b58a5df2ecc2818b52a5db0b7455852eb8ce2166432852e9977213e45e252e78a5e149c5cf52e5a5ca2ecc27f89faa5cb13e428289f2a5b3192c32092d8a5c714749714f9385a23e4a971c07725c30d2c1fe52df85920b1412181f6a5bb2acc27c8aaaa5b72d5427e8baca5b3074c2ed52d785ae0b1a96ac52f17314b4e18e8484a5a3194c8674feb83e2089a7f4c26705ca0b0a624cc4913aa140c4fd4c498a1614145ac46799fd60be22a5c2dd0cf231243ee854b1fd14b3e96785030a0a273a967cb550a1627d2966c51108be4b2e01d8484a593149c3c688030efa4b1e7fd8c8b8206322a962c2dd1ef92ce65ba84fd16714b0e3099123205e417a960c69504ce19bc3285211a42207da95fca9109f22a4a95eca3909f228ea95dc2f105854136826913ca557448c81792aa8cbb197432f8ba6a57344f4876d0ed0f5d01c629080708287050c11352b789f6141c5a652118b2a484295ac4fb0a022ec2959c3291e794ac634a8f78a55f1d7c39e52ad80760d5a955c6130cc61ac2954c4591e794a9e1948fa0a54b06e47b652a385a21af2950c4fb0a0e14045a5529f82060b1a94ec259059130ee0598c3aa5370794610527ba4f61eba94cc5290d614a5e28385f2a52b14044da52938b0e19747b6521b858a19d416b921b0fb9319e2d985ad069a319a948d16b24793e4e0c28f92a51f19343b9528d8e8642b279ec6571e7946fe8df8c20a517323435951e98a2a47a28a8c31922a1479e35291e6a513126c2568b989c5b1d7c7165287a50e4a244e3850313b14a26282850b16694a1e28385010a12273203fc03700fd4a164f0850b16794a0e0c08786a5030b74549527f85ba) (ReplayFast.packedGroup 6 0x284a483c52709f2182c64a83a7120e28b40c284a30cca4422883d38927d12cfe59f8a2f0a0645c259fd3bb0a064bdc9f58b3f0cca441a9ddc2d127ca1ab439d93e6a713040c9ac91baa53f12bc3bd48b389461564081879b116646ea2b3c5270cae1ab494f88010acd4cde27c86550d5a18ec40087890dde149c2c4860b0d6e4cdc358535985ae40ea94fc52709f21ab431d88010f121bbc35b90750bee0b5c94f455d85a24dda17dc2fb03ee4f449ac810324a64e2427c855d27d2189c31584470e9e201c60b86b10d6a182c16b931115794e269298a4f12f22edc5c882d1030a182c3329327a7121ac22afc061063a0e949dd42fba6b2040c9e882fb021a157428084f9121a290c5298185094619942c4860b0d62200440387a9205a1d542fa855f086a44f42d0802f0609157608691711426242c52481850c164c9c40088070f161d5483a84470aba28dc22a84352282288a993cc170d6e4c9c5064a138cca42cc3a78807182e421c35882d70c164c445095171821a24345218a53030a128c332860b221345c42ad42fb8caa4d6408193d127d213e416893eb22122e544b5860b05f606143338a9d26220b5c18886b6a2134fac332910885f713e430586b110022014404902d0d9e1d0c9ec862303ca10d42aa82fb05ae0b7498882c327c629fc3279140a21313e4168910712fa4c040c293a922122c92883c26105a2182c64b86b10c4620242aa9106a7d713e42948549172a182c31187d50e864f9a9f4c2d10c761e2435688010e764f9c60b93e52166111c31890690d620b5c305931115494f9616886ad10021cec9bb896b27ca25f29f3c2d126ee4f7a9f2c6650c161ac2884c43522114f8e28092bea7c3140495e410d8a4e04329acc26126b14f7e293852912d54f763058ee69f9f051c99d809902d23f3a9edc60b23ff47fc9ec53598a424d629ecc5890bed3cbe34a8f2f25bd4f5e28a811b1912109c9b8936ea7ab3e9489e53d38ee60a8c7d553d18a2a046c991c26126b10fa628a811b04c246ec9b188d3264605a426983e902914f3e28084f916e5442688486248def1bdc3d253cd8c4a4e9e9d382f6a7974c2c3af90b8a78f3a5431253bb88520fd29dcc0b102994ece899922aa7572edc52985a505a21d7c98553a98a424e862628896a3df4c048f7539f8b1e19a430481cd0b754a6e39d871d040914ee20e853aa4830b44527523b883e45441d64e2d8876490223bc477247644f260fce2d0bdd1dee1d38329233a307c3bd81030e424a6c16453838a3e121c13b803b061e0d529b6c32926d94bee22e92faa6f71a5496f82c9003a4dea97dc52525f642ca9bdc02108d206c28f7cb85147e47bc4b3535f96e628e44af91ef8caa4cf21eac42f07a931be12481ac8eaf4e7c58684a3127d07de3ab811b04c21dcc7d581f7263e4ecc34186ba92874e8458c849d128507de3ab935f04c2046c16485150d2a07dc35d86a918de4dc489691e5a7060652637c51509a631bc8f791e501364d020fbd1bb04c20b2412187731f560a8c0fb82f10bc605a49bd53a78d9e1cfa9c6c6570a02433a613c65f184d254634d8f7d0e4a0b5c4a88204a6e7061448652f3819603c2919d15f0ab1113e04d844e984b0b5c4a8c1e518791f8e39d90ac8eaf25442ff938d24661d5c3f193bd265e2f1a4a8c7570fc625449de8bb092a31d5c9af87e304c2196c4a88b7f16ae261425a867b237a30943ef878d0eee09dc8ce8773078a040c97949518eae1f8c130935f274e1f8c32d875704c2254461284b52776254a4a8c60b0f9a18823abc9510bfe4e3491987e326be4ef43ab934b97764cbe30693288eaf149c9d88b8912ce183425d8756a63319ec908c60b203d3e4e214861e92a31f8c9af8f9324222d444a8897ca4234ec459d895112cd3e4e9de87e2945703dc2ad495189764efa3f1d38d26be25445158bcb16fe178c32b93b314b20b443f182d705ba30f49dc8ab6945725449c68a2b067e17fc91993ab17a62efc63fc52718cf183480b9228945725445158261177e149c9af8b8d16c64c042188993095e484463f4a2ba6be4c045158b7714a62d4432b897d095e10c47c94a2ba71a4d7c5158a3f1676259c2188185215a46642ae4a2b84c24d8c9cd934b278e12bc24b897292a34e349af8a2b12a22ecc5b885e30cae4ecc9508a4d05a23df416b82dd187a4ee4554495194564e344a8833f0bfe48cc9d59319177925465158950966b0b446c14951a6be4a841308951166610c430586232446325a4a8c657166a10c4517933d12a12cd632b860b04c2188c3e58c970d5a14a49cc4a2ba71a28ac59a93790bfe48cc6338bc926330984309928f8c421f2c9d487c898cf17fc19f85e3251e16ac02d859318cd2cd6515935f25422cd45ac9373074e4b9c98c4b35a6be09849978b3527770e9c9dd532f8cae4d7c950932f14620b447be82d705ba30f454493b989b219bc15191d6a65f116432b826126be4a841d3932f263214bc1688a4494574e34515833f263e17fc35d93ab8bc64a3c2d585b300b6045c2c98f7aa67b0b440c29221a51a1a6a515d35f14564ee432b8a2b0a4e13e464a83a7146a4eac1688497244128ae9c6935f267a28ac64a83a7129a128c5984a2b8a4e13e49218a2b129a06142ad919921594f2620e83bca67b09849b1939b26964f1c2578497267a)))) (q (q (q (ReplayFast.packedGroup 6 0x49ac52c82770ee6046c5d88277036e147c168871f092a121c926831d164e0cf45ab84fd1f4d1c7e168851f0cea1f8438f53d7a5d6008a935c8b30b12196c7b6c277036e3db2872c56721ca2dfc459865524d629641688b7f0cb619d486787e9256a1d0c08d82c505ae0bda9e9c11b05894396459865b0ace43948df8a3b096a243a872d0e511654f462978a44a71b14bc952532d863a4cb2963c337090922ce13b877302360bec2b381b717662f2c5cf866525ce22ca845c66501c6305c249d08b09254a963ef87dd0f163d5c96384dca4fb28b4859521d83ca40b49ec4f6b83723daa8dfc58925493ffe32d8ffea22749f42d05057a2261f723cac45f27ad159e82b8567237e1e5282bd21d04ee1dcc081938d0cb6415a9dbc2d122d9415e0db8c2720ae242c52484bb1ed5415e61384f90caa415c99e8972a71b487413b851f0ee6046c99b865b036e4e347b58a52a71b196c33a87e105a21c7a9afc65b1ed5309e2508c26a66f128425d896aa51b411c1d387a70f12137a90ed33709f20bec13b8655243a4a34533521d89f20bec3b98103036e19542c485a124ce1e9c3c490b324394cde13b8773023606dc17d91ef177e295428f93caa51b4cf44c9521d85a2292a8f7c2d114a946fe2568ffb276246fc52982d1271946fe25690e58cb6428c7b54ffb82364c523cac79503ee47bc3ca85670cb607dc7fd84f9257a257c0c284bb0cea4a343f44ffb9ff612ec484921d12bd3fee32d86530cea433c3ee87e71eae1d549af85271ff60bd42ad5049a4e24c3a3cac56705f6046c16282d70f2a046c16481e5058a0b5c32d90490a464612824c5150236134c87283a5237d159e13081f705f641245e28b870cae2f44530850105a21ab440093371772182c2b3533782360b1416b9075a10e2e92824c2fb20ea2f2c52d9049266e4dd4883533785f641d452d82d104c2046c8dd82c905ae07940dc929ba5360bda951c71d0e754a7e29385011eae1e249db8fe4a20f182c1005075a0921404130936305f64a8c5338915095e061499b8a550a4e4a7c2ad8a350f3a14843c5910720e94a8e99b850105f6195416892a30e9e4f4483a810323760b5c7be53d18a024cf44bf533784c24d8c08d85151f9d48761689336a0930bec5c08a410caa41245bc84f924394126520811b23760b5c82487391eae421c5b753afa14210e29a3c31d07e94c563b982768403195484d86210f961ea481690b904024f62927d24f27b14c3e81d8a38a43b4cf44b45049a09206144b44c1f8caa307a7b5c6751ed642e290cc4b5093625b2872c4bb1e553f2e32a878d0e9e1d7c35e82d12172299a6eec2d124412d56152827494af0a947d54795971a259c8728a3e83bf1ec438b81de8d2f1e543d342fb9bee1a5c17d81f7261e2d5452b8bc3156648745bd8ddd175a13f41d382d11f96040c5cc91ed08ba07947af8c3d0f260b5c90c4ddd8d2e0bec0fb8ab3243a37745bd521d8d2e0bec0fb8a5727a248745d650efa1de1f22987c2fb03ee1a5c52b852105a2098413b81b725031c7c90fc71303c54876168865709f64b128b8c2dd05ed377608d8fca920f0b7430592908d2f1a5c17d890705f62ec452c82d1173a37dc90f490784c2046c9e98a59156e2614130811b0ee62e7448380e3049e06e46ee4b3f854617843474a31864e12cc95c4a27a35e42e237dc66508ba14bc14286b48c4700749a3455f8b12200440287a90e3a40b43679047041617d42af86228d2f4f4432a82fb04c2289c34b851f167e28cc8b84697944e09849e882fb0d2e3f2c081827504ee0a8c0db86fb149a28c45088a45074e14bc6069091182d1bee168930f0df64c5427e921d16811bee1688655254617cc3a786fb208e0c7424284551ebe4a0426e530f85a219545a593bb0e3e3df417b875f0e76411c38e83d322312cfe5268a31167e28ea940c52f168145c695082d10c761bbc7ab92a30e9e40ec98793ba944f098417d85210d2e3f2c08b811304ea03bc1518a268d2f4f4417d8df722e21a5c0818a4d14762844522860b247a116427d852f050937de1308a328d2f0bec9e8890722e2044c6fb8c3d03ca4ebc34b93bb09f64a029ddc2dd15511a5e34b8b8f155225dc071824f1bcd1a5e27d8b670a5e1a5a9d7c2d10caa17cc39093a98c164f626fbc53905ae0bc4125823d271237dc27d8b670a5e4f726fbcb8f155225dc071860b1bed4e2632a903aa64714bc60b517184c24f448dd937b05920b5c32c912583ca4f6a883c1031f9d2cfe522890f093a1dea513c277036e09d49d4824f220e2844522890f144e038c59f510785a24f2a59fc4a7167d3f2e28f93229927017c04f46978c161a5a59fcdf10d0e37d2545c52320d128b608181469183230435a49079a8e03c400e826f25bd22ce30586b10e93419c85c4697a7b240bc35b42fb83ee4f4417d890725e21a5c29c8a2d04c2494c54588b30c562cfc4c58ba30e923f2c13a82a315792cfe3158695074e4aac8928c930e9e0efc18c831b100e19449608c170cda2aea545c2611686255422e87491f962a2c519c2a304e928b65c8925304c225e40c284a321e6156c315879f0eca3f2c13a82a315551a5e34b88b294270b443d591148e93199429387810e921e2c40390b3275e1ad2483c65511670bec9e88b3f09f2149c88389071466292448984311166) (ReplayFast.packedGroup 6 0x360068ffb1ede292427d86991dc63dac5294ee38c163d6433d82d70fbe48741614a49a77a3b8c52984590cf64a942978a489edf4ef451f82d11ed719ec3ef87e90e3a1d0c17b82d705862e660f28b989e7b196c7b54ee385a219548674c9788ba3f2261bcb1702912e660dc876a801b09840064b178a361aa41f7913a961f1ea49154a2985a2241a100c60b145208020d9d363058a4b7c164828b03664d9a523c2d105ba45b49e6852324f12896512861e8ef7182c51347759472159e30582098372289a006c00d0412159c52390e5161e309c32a87750ef63f3c5334775946a2d241688774961f47bc7cc45678caa2dbc52082d1161e43942b38b78961f2e345b7866502360b1416482d7224908260fb851b0d2a18146b1400d801a0822545c11326e129fe9d2863a88e7199424986b0841319541048b8d14ce2eac168877508e62efa3bac4fb0acd11ce53382d103ee146c08d82c525be0b2416b81f303ca44d40c4814900c24c24103420984121dd451884fb0c1629fc332847294ff08045254a318c162e5c3328a5523de283416b92ed058607948a593d90ce21efc5de875f238d283630593308eeb046c3b982c50592090c89a82e70abf0a9413943ab8cca199c553420983ee146c5b78a410cca0b441048b790a5e06e42af420983ee146c08d82c50592079412191350a6e062461b8149074a0184104400d801a1a540fb851b1ac61dd41d584fb146228fc5b6852f08ba28340dc8b6d0cca29fc54c931105ae1ad44008803100a1ea43b286cf0b4a12441bb862494ff422c4b34a0d89f62c4c506860d10862e22518c60b14531884512c60b192e133c9c244f5992e18821d5c1f70a361a546b18775001a0eac5bb84f5164a0c9c0fb851b21464eaa27aca0d0c1a210c5dd43ab83ee146c34a8d630eea0eac0fb84f50c1628948d7913e944b1a6458b8665263a4ccc53f4745a2d21aca298c69905ba0c4491e44f58c1628321d5c3c30a8a04ac27a8b650e8a182c5068b0f0c421f2c64b93850f5214c489e831f0755283635c851b098e4834061816b0316150c04e842504a63b8a421c66d10851dd608d83e9058a0a1617282e72269003600682850caa07dc51887750cda19bc5128a0d1452298c193860d1f4247223bac65514621164266937b02062a2c5068a290eea2922506c655141a0c9c16892a8941b283458f4a8b83ee1ae42638ff3144928c651f8a0d16d91dd629783270eea1372142c2850019289622c84cd0d72146c220920d0186148c0b588d30a86040c09f841d09ba0fd47b7878c941b0b442b34285850a116426681f70d72146c5128a310cb219b433786150c1611cc5458a23141a131c90680c305ba05ac78f8fdf0a852a2e35c865517322c74551920d05ba0b445454a31850a116451284cd03ee4dec08181131462182c0cf8201144528c635c851b088248340618543027e10749a392b8944b0c9c95c48438d72131c8024285850a1964336860b08e628dc5cc8b6a88e714bc0cf86b10206200490e82c8850b13349bd810304bb182c0cf8201146d067e332852f08ba0a1435840c38d72131c878400d83ee146c35c8655054e4124512827b26220b5c17282e7226a00345ca8a530cca115c16890691e7a148c193920d1649003632a85892712210c4228a430c16199422b86b310021ddc81687d908e611d49ec832b0642030c0cf825d001928960fb851b0d2a358c1f48655144a294c55782dd207528960fb86950a36358c1f49049144a441c5074a258caa2894318845727320b74305906e944b07dc35c851b229a290c4868a3121162894291920ca29b0b4432a8277036e499a824c1f70a361a546b1865520924c4416b82e505ce4c3c89ad36303ee046c7e6809f076614d461b504987d24122872d0e509f613f459e50e596f2141c5a9503d864e440a7e7cb8d16c60b449594f99972e4db45a94c2788b211745b74b998c1208024c0c445087a027a38fc51f0901159e297871e888f26042548b9885f745347af41f78ace111c0fb82fb178a28f69de8bc2888f159c0fb8447147a30fc5db82fb17a2098413b87730206309c5d14c3f8a3e117c08d8887084e10748724a3d83ee0bec2b3844717a22e1451e8a4784c23fea51ed3b1176d1e5630586208a97128451e444784c23e642b381f7088e152c27c8a470f2a2e4432d84a10cea1f7c3ee902d1eae417c8438bb505ae19c48a54a478a02159c0fb926b279e2da408d865b2435152e2a587950a3e4d8c7cc86530ace07dc7e78103148e44d48678a3d897625ba2a5cf990ace07dc9358ffb0ca6433c92082d1276228f2223cf990ace07dc2a58795088e1a6496e84f923e22e42223c54b0f2a3e642b381f704ee1dcc0818a47226a2e442238aa08a973e642b381f724d630fc34c85010a962a5261fc1f70ace3e6493586531ff649343308675187e40f43ee9241253e28f2935d28909422da2926ca9527622aaa89ac6532269291e9208c2705a2291a7ccc56705f607dc13082770ee6046c9748bb90206298429382d1131a061499e82ff0c563e62223c5270cce305c16e880120d21e2c31584468acf09842b3522f89f62aa28f8c4a10a95439628f848502960f9c8f8502b89fa2d5a593c4fd267122ce2cb902a8abf182c2af86b08e3f117435e925d0e9e0b5c91784dc8acf159c459865b21ca)) (q (ReplayFast.packedGroup 6 0x2b42987c05b00ba0b22985d30b1702140c59e530b8a02141c5ac53098116024c9a0527980be49e2755c17705893a3608b814a84073aac69a82031d19282616e82db14114ba616d82b4a5c72f8426952dd8a021582126c08b012a093295dc0b703294ae608c814aa5671904992496b823225aa94fc0350091326e1328c9a8fb700ac3ed528984c209d2940c16f201549e61868022a4d707345be40e7817e039a933c24303f940e6010801d0d26402c81c809b249b0f04003522b86320ee2911c60705d9487616882f694671994519521b848e07628f8d36f084d0446088814702ce03428f5c2cb05b60be2841c2cb210546061669082a29b0ed41f94b158a2a119c08c8b151f534e042134b158a2a2c5426a83bb02323ea28a5d0cd04e944fe33890490ca129a616d8a68a26b2c042948aeea24b1bbc2fb4bd581822f5278bd34d1e2d43c616d8ae4a19b098c1328022a14b0cec7ef504984d241223c8c0390f21412613580229ff709240ec4f87a4463e1a7f9c2db05961ad485282b69fbf449c13b826300453f3e28f8fcb9ea612027e4c27904ee097c1524faf80f643aa7ccc2db21993e1e5b3852f16e11d5e9ef89770a5e25b2255c4ab0ead3dbe16e82db14f53db639688029eb3146c6b143ab8cb60eaa6eec16b0a8137062908bf69937402c0a24b158a2a1052589c19502892a2e12d81cd1f79291e16d91f8946310bc8184a2580de0522509c42f07b525ae23384d492bb326c8c048a785ba3d6227ac4f5093612d44b5477588ca0eea259c31d0403196c82641b383ee003424a81b3112e146c243834b009106ce0068201142606cc51f8775096506ce0068201142625740fb85450786125445384b5036619544be82d123d5229e16888a71152259c25e909326521f943f4860f0c221b3c3a1862505fe060c0bd8f86942708044ae865b0b12099c7b6495f8cb646fa4aec201096600322b7c56f093612d44b944f592be12a45b244b3892a07dc4ae8f5d092a07dc4ae84b3171a264c24e8baa896712540fb895d09ea0fa658a8f990966127459041b384ce07dc08d83e923763f343b9843d05ce06cc13943b18762370227ac49503ee11041f4895d04ce1954518860b142605e42bd852309e9284e3058a1309f63772509cb6f05a21994297932687d3099c08d91bb07d20b9489a495d8d723fd21d8c16307623e7a100c201122719cc7714775896a244a311c4b1097a25722bbc577093612d44854577946e12a4484456f96da12a44b3443f887e12c424d8b1e887f2c4c2528b6c87d307dc9b881890af509767ab923c840300343118f6f092a080412e81f7151610f4130851b0d2a358c35c83e9087e15f4089854284bb3d7458a8f991f5e3f22100c1f704c2062446981030d2a1254545856f07d210a4100857704ba284a2bbc57712161264482457789661274511425d8eea182c512825c840307dc34a8495151615bc1f4857702f2146c1008a131f92291c4944fc98966127458f4a1396da259c2538b12840319541008faf1f92126448f896b09f6284a7e4ca2912313ebe259849d145229f2100c26104021dd258acb6f12d2129c58a4f99929612644ba4f6f801a12540fb8441151709840fb8f990af62a2c469811b0a8602747b782769f3309840fb851b0312234c13b811b027e3dbc04e85430af21a8c0b183f89edf0bc461c8c3c9ebb2904525849d1229225e28d88968fa307943e84f5b8236109a425c1f708be046c96f8021109530de4bf84fd12b528ce3318ba89097146c443884b084d1f461d285fa8cbb023c04682f0887f07dc28d869511a64dc40c48c3686170c2c1b741a98b1217d2006c261001a09dc3b9811b022606dc9b181f70a3606a451987d12372121c320831d0076452c8a482ad05ae0b949af8049067a10fc32e8f5d1eb60dac623857a9ebb192c3208f5c8cbb2d7c5dd8a630cba13f458bc2d121391f46130800d04ea28cc0d48277036e07dc28d84c10fa219ec88987df0fc216142c485870f52169418e84850c8211848a5828b264a298c168930a9467188c00641a983ee146c58b81a90ada4f120d4cb1703ee003413082770ee6044c3118a330236040c0db93630a361a547b781a91f3246e424384550c820c748a59383208e0b943d387b10ebe1e243a1843f0af605e47d78f5f215a28d27d7d1ef261629527ccc26104ee1dcc08d8623146607dc08181b70a3613042ba814d006e072401081a506aa0b0c24282d708aa3ebc7cc84fd040228d27cccf990df60e9c5a44fafa3de4f2c52a4f6f83ee146c53382d1250106a60fb800d04c209dc28d81a9090e00ec19e8048835309840fb800d0c4628cc13b8773023628c458b86a304ea06dc28d86950ae213049718faf055a072401081a503520b0c16b828f0ca24c9423e8f6f07e60e9429792c317513e667e584e0962f09840fb82770ee6046c089851b0d2a1aa43028b170a8610f47cc81e90b053e6658b8261001a09dc3b9811b03ee044c2a180910982012a7b7c60b2172419c35b4b178d2a07dc28d86a90c0a3dac58b814c9ed70984087462383ee188c35c8ee384c22d52311c26104ee1dcc08d81130c4607dc28d86950d5218147b591b9090e3b8c230834b0a864e7404e81a525753dae130827503ee130c1524ee3890e0fac2bc4c978a5e325a006c2610019292627d850716a1) (ReplayFast.packedGroup 6 0x32a242dcbf12086029c200855108721dc43cc84070912469466046cb86ee32e401a8375009108c60098f96839f181c1188ca919662fc465c840f196a237c66091530eb21b2c1168cad215e32bc11a85b70332073c13e885b196d08c666380b102ce32cc7cb800f046202747c5423183da416c6578231196132d665a848d198246946594cb5995221c60b390d48e1f00d47cb4231998a51a41ba8bf119720e341cf8cbb1a9616dc181870f17e232e40598055046a00fc2db8231081e0c0c13d80ed195632d44388cb700960dd41cf836328a632faa3bc06f029951d647888f7095a23faa39c2db15bd29d616e82db14e929de16e82db14ed51c629083f28ddb2f2c2578b8c8dbf015436f40098dda0fdc0048360a8df0b240b782c2a8db05c42728124a8d70b6c16e8a7294d30b745344137826e4462922c185248a156aa34c0b30095519e16d9436a8cb1d0c855546380b2016c7b84d7f8862158245ec5ff117933c66788d7e917b14741a4939c912b145c2608f72912322f444a84f9112122f627e85031179518626091b8a8bf1a6c3a191eaa8bb1a9498446df845e1b7a456c50709fa22b2a2dc6031ef15166321864d0ba1449699981e7224a1c6a429c2db10a5515e02c805b028a024c04581950a362f72a28c45d09b935ee0c093028fef017402d87f699ef04c467b4ceb99d635ea456d4511159214e16e8852a8ab1e641b154538eb61b823d9c05d00b61ecaa28d0bb1191513e2ff85aaa86b1644a1a518f8a3a0d248c78c9ea89b007c2328c1528321052970c0730c06089c11481f101764b84011544b93c214044fd49bba89613fc27d89baa89726f42848adaa2530ff41fc831d074a44a28a0d141067a118492d5369a6aa07c49b4457188be0cdc1a8857122994d56011811f26a92fde19b83b517ed51261d9853508294bde34a869315ed40ae97b902b176147ee300834f23f5511e2ca81bd193d4bd697a89f909fe2ec23a2c2db0e8a47aaa22c2d50a0a1ab2a21c32922791d4685c8a9885570aac26e43e387c602bc209844c8e8f1d443a35441895a12d44c1543f896a25ba3a4c749102d50f6165943b85b20bdaa1cc2d9286f0b2c7be54358356176aa19c1b921714cce1669332a8633e84629542f83e20b223e0c0130f8150b6127942b8c02070c8c154298c0216b2a13c42f0c494f1e28e834908fd4e669e385a49d5705c475544538cbe149422944938cca124c35a403180624e62a12d24d061a001a34bc4fb08b21624194859f074e1a5a864c45d2191508e30585f6a22b17fc2d94fef8a3e121266fc133025a337a7a8cba9132212745c546e182aa029c3704245848a07f2713ce270e4217d498686290ff9389e40285f30c4e1aca6c3cf5105b23fba6c2c51d090d360691e9169222902e62bc80b90af933fe32b85090d5933a66748131025a33fa674cce90266389a6bdcd7b197535ce6b98cae9aff33046bf812f1b1535e66bc812f1b0935ee6c3812f1af535ce6b9812f1b01404e8098624a1ef43dc04f528d80360d526e2c4fd251936e66e2848f1b71508626681229b9b05546e6541f8cc2197c53e541d819603d2a0ac0112829506e12d82b4a83305c4090417582ea03caa0bc05500a633826a5c405081e352aa0ac01f06a91b2636486d697c702d45f154138c0216aaa08c9f7030a23ea737c6b90b0539b67378e6ca81f26d40e689f6a81b16442ee85ac835706ac12081d6a817406ca04c033280f023c02150638166418aa02d33b2807059c0a35401816206529ffc0f301e2023400880468627106c189837287a30f4410553818c1a405c8fc4f85830a06044794c85847e32147c247f386f61fca93fc30d270141c635182229ebb141487947978caa41c431792648df3192c26a842706364e022bbc2d324fd14ce2bb8f5c821714cc08586f90f2d4ff621783250c3e3a542cf53fb85ae072c14d53f98e3220129fbd1f920ce31027edc6931fb5433e329850b05a6433a9fac03b24f10f5e1f183d6a7e71ae426386889fa7199c7e98fe4a7e307bc0fb53ef8c06093a9f6c403091a454a203c407060e0d829f5ce5d1caa123c6e851ab8a2246aa9d9c43527654fa61a1860122194f9e3328fd3210d4f9636581cea7c745a48f553df8a061ab28efc50323bd404e8098676a7bb0b2c17b52b9868644327fdc5cd1ff546461699190a41b146490647538cc61d4a073c0f701cd47f628a92b89b8301ec6e040c38a32030a7adc5151eb540e630191fc993f17fc64f4c058146301261ac503186925ae28a896a87db14441f646f18d2a40e2136c26d05851b7e01e86de87ef00f437843f587ee1a9c1fa40e782a6039a7f8c0331fe122962ac88a50d694f6e32a86aca79713f42f753c5836e16929e1c1810a0a156a9d5c5271fc94c2602d805926114e9616d9330a73b016402f83fa9627016c02c808b01262c4a9ccc0a901014e162c9833b0b554aa627d92a8910b12a425e88849467196c51945cb8b9619429c1c2db122d4dee0bb82eea6e319c42eb50a5869e42929b6cc5702d205bc0a45367811e48529b1c16520154d7e97393c317654d4e011811726a94d36294829ea68f071c8a55341a37605a44694f2784be3c9a99cc1e70ecd0a5614a8650a667079c1025327a6a6296a7a7c4f91e9d4c7619d846109094c469888af109fa2b4a988c4f90a06))) (q (q (ReplayFast.packedGroup 6 0x15f40b380b88cf30b7433c42af85b60aba014c3c7080200a205cc0b9031a15f2941c5052505533e06888b2a99b0b6c31d906920da18cc8a654cb84aa0882a64c18523d51ade30586b69ebb06047ae54c785b64e02a62cda71cc203dc6fc5257a4ae27e40be8984a98711742978490a9430b8c7f2548b886a10bc5a54c91830a522a206c40d192100260538008a533199494c4bf78a222fdaa26c3b52899432627e90c8962b007458a52b38c964aca0d9c59d036500362ce800c912f130444b54498a2e52823f8c4030fe13f6e3018fda9fcf084c7f3541780660ab2963c51d258d4e862879448882714749d043d788260f5a9a7c41f21c5483635c920c98971444625502580a2505a0b6c16d2049434e32b90d2a66f0b449e6520f8cda483a58ac01116294ace23292b2992f199464b52e9a66e4d3a8a6c2cb25d1188e289914c87d3188c1f44c2d8a0630b29f0c54527c14bae13492eaa4c713b493154c18a32160c35183f2a97f00e418683e706a952f60b78f8c9f3f13ac7cf470981f61c22a5dc51709861ae42bc54b98a3217fc220833f07e550c61cf839918354aa685185a4a4af061492b44db8a060ca42569430853f1af4954874f053e136aa45d1eb214e522aa38c55909b610a41d294709aff140c6bf48a58a522292a51c2d9294552dea5981f69b1703546c554b58a5243baa59c603256152c629482e320d1529e07194a6848b069412254af8c1a24faa56c4c511b952ae0468540a9533a0c3438e62a94f0b8c12d93e6a1df060487750fb8b22458487d85d0a2f306142579178a94b074c0da5021982e408440254a384b619aa62dc65718b545a633282db215645a435a54a189861202a0ed41d0901415e82b867494ff13fc0828a7ea03f407c33b549f82fa47aa953c507254d449632b9124a93b180c8a2549b85a63df2a4cc2d30bdd43be60b91690aed3d96349845f259a1eea588c60b0c1a2f4a587c2d500c6142c7b2820a961b16640fe496183863f224a1c58724524fe42dc49418c162c3c89e493fa1de187a311c93f094a188a49fc93f095212d4586493f927e126c4a044ab8956250c5888961094e2d9a26fc4fd09bd16ee30691f927f216eaa4bc1ab187a0b24123816f05e152561758eb6a9270a8c57a54918c861a32905d20b0f4d0bee1d382fb0be9523e2c3936ea91b45a417e46c980560cb4364806681ff00f407f548b897619ea3dec60b0f79421e16d90868d6f405c35b40db81fa036aa44c33f2229521e16882cb1329382666b8e08a90b0c5c1b64863811e218a833d0672279037e23780de853f0f1414f5483806e052a0c9c08b0126064aa40c1e726c111de1948476a8ff17dc85a82b2a8fb097c9ebcf2727ad51ee62781c320a551e60e18fde8797342c1e58e78a8ab070c7ddc6a7214a3eec13b544b88ce11947bd5109a19a49343284e778a4e442226ec4f90a4e39dc26e53ed803a00440e453a7806601229c6c60d235e471a9c5c4310c3d4e0e18d83bea6eb35dc2d7536f8652167a9b2c5910bbe4e2a96cc50b0d3548669d38620a34f07047ba515385a60b2c4de51258a12035462d50c1a34e430425a84bb16cd416602f841d20b143068d390c1173d43562208196a183469c2578b6e97272e4c2948baea15f3cac4c38969092e25d2795cf2b24322582795c4ad1e5541f64a68953095a256a26fc3a70ff2137a832c2651efd357e1338d5ea0ab0cf46c250538c0216c2821c11719893fae0ff81f69f5f11749c64fad85ba48727bcc6430c823fbc7adc2771e530c749e24d878d763de26afcc891eb63aac9b74d4b867a132a663c2d127b5331600880aa99874b347ba4cc183763faa65fc1c104ed32f6a2585090a0a2e0265dc0231ea60cdc7f74cb98c0607da65bd37526ca2e02659c0af00f932c63018fae99574d7c3584ca98c12163c892485b87ce4be2365c2dd27051716352814c86c30f9c832426b83461dc2117c20d049d07b61388770820f041c66240098806054c07d837b091a07b40028008820f041c65941ed81f60dec1b041cf871a17146af8370820f073c655885b020e07b46634107995e32fc0e78cab1952041c1358cbb0d9632f20f6d46917e232bc65f81cf19560e3465d822f0d96330c0f68cbc995f0e7c6a5426b883e09aa3ebc0350fad0d860a9848d06c11eb620183770f5902ee05d8d86819b033406787f2995b0b140fe47f38b92173c328440781d63eb420345cb8b8e172a1fbc26925b24baa14ac40f0b6e0d8a117c60d0aa205e42918cbb080610a466283a1198215ec2448611115e0fda0f6ccb919760c0c201804100be0dd46568ca9083a0a5466381cf195602cc3f981ed20b608f46578cb1196e16dc0aa9455045d0a5620e8ca904d708fc3f940cb84d6032c14a4107884632a411f87f3001e041c6624d87847e41f21fbccad0082073c5f88cab1972055c1bb905286c30fdc1b04d4b816a012a654c08d013232a2656c0a719591fc61bb87f0996b0b2c6c341b1836207f2656c1cf195532a612a8cb29923123c1b24307860e0d8a0e7ccc5195232ec0e78c91198d32a61c6876099233244659485b801e017c0458cbd198a011c1cf8cbf071a1b2c65d47f38166027a117c055045e41523b8c30f1e511b2e3658cb310b6330c5f89043197202cc0538401234a010c66080110fe61dc43cc93ed2182) (ReplayFast.packedGroup 6 0x9c42e18429092a0e8c01986c306d60da492687f30a9a0ab45fe8d33090e3d4c353805d212d34ce24a85cf0ce630222a6c6730b8610a43cc80090b7a09c40f4910d2642070c34f86a7006205342a683a3090e173c1b487f31a6a30246994d35a1a2512a699d28708d2033c678948725a11536019838b2816010c0ea90790a99173e2e184290f32068c00485bd04e21b0c0f48033074615ec7c087f309d2173c353851b0a3244345fe82ad20c634ca2e7c0090b7a170c21483a30b92173c0d1879904e21b0c0f480330b06051c83186a3221a0ab4699805917fa1ee47d894c09a6708941208cac99b7130466cc517090d335e7a9848498ef002435390db221a505a2e1c033008602d4048808d01161e640d180090b7a502c1518671222208b413886c303d201ac2e1849507160f9c66b84c91ea6172c63b4cd78ce2068c6018c770b8e172c3dc840b1cb236fc67780f7237a23fa63bc27b0a9a0ab40ff8e831b7e301c69945c3874617241b487b92212150c7a9857b18123d0a2dec79903d201ac01981a3073e0e842e185e10bbe16f415681ff04e2502c13d822d00864444045808d01221b5c3dc86511ea6150c2bd8c091a6a396c6038da2981343048574c05891a122c768436386c6402a207c40f091e122c786440f9e1e123478d40418082103c82849c9a2fe08923dcc6930ca20a5e2338465004501ae035940b052e1ee413a406ba81648dc0354307834619c44e4830707764c8415686030449272618c8f268b830da492680cc80d701ac1168df4819b0da40668022880f19c41d185d10a9a132458682ad1806436c5f542198b9a172c1d180cf0992300c09041cf8c96533a035d40b0f320a1c36180330086023c80c8671016a0284048808d0116444411681e900120dd40d18fb3039e177c2de85c1055a07fc03586d70ca23d4c20386a30d4e160c0a285410431101e65682248433272420390c119d608647958d8a9393387c70d86af1c051b5e34f909f044901ae338806b06c7007c067910880d716d4011900d06023c9c23284610632048c1fa812b18060d8c36b806b19b10d8e66b8e0906c633524e3c6190ba11e667fc940a86c70f3c708406b80d61b5c70a80e906c51b5e860907c86c71b5436b87990db60d8c21c8e0d0aae375a36fc60321a900261cc8008880f4304a3a43e78086023c322907b0ba100a6013802886cb301c6ce430789b232b493181b126d20eb2115c9c713aa272468390d281d3100c20284011e65022601983648013404400480891c3240443dc8efa811302241248406811300cc0d18089045a0f9c1ba8383001203a48e0822b0706516413a422ba38216d40d181d704564074201804103d21ee46ed8e131c0e015ca29830687cf068c019830d223630140d581d7013a1b7c15683bb07ce0f9411246df861a1b7a602c1a30066022604483648dbf0cfc1dd40e99c1e1ee477b4009a816002480880e903d23a0a074c1a3006603a41b2d40703b1066e0af86de81d300241cb83750b6a07540cd840301d21bcc3ad8c05081a0d942468e871e9602c482c40e984f600241cb81e91b1e3a1c05f80f9091a03a20cdc009070607a473d40eb82a6066c6dc80ea801340441c183970012502480c8407011130162018c04880f00cc83d40898ce20e5c1c18033236a101c2e882ad0d4e180c3258597011100260d1909503ae08ac0044c0586ca0c1c2468f3e904f016402d8d651e7e39141e3812f104d00267698edd00123b82203cc0507060e5c63b86710ba2165c322864b2022068c019825f055a07fc1ba81d504f607a47fc822d0086444436187b901160244112915b235245fc08f80bd075a30247388e7b1d0e376c73e815f091a101a604cdf51b4a301c6b28d611aa230240044c7780660ab40ff827b1b8e07a47fc8e8b22221ee46b58c071c4130168da838322191ee6148940a8dc73a2c73d85b71c951b1e2c1816b0af10f5619283d482b70244a55415182a205640a9815f1c490546363815102b63752363cdcd1b91135e26b9029053515362ef91b4881301748f14219891212346db8dcf0262336a0fac3c50be906760ce8e830a9a4daa0cec54f26d5039694285090a0e275206cc0d901ca24ac24d891e81cb127425a8aa681b3247454784a915350306175934511a501966d486c7251201945fd8e3d0182014c7fc827904ea41cc1328ebb043207d484a8d391d5a3a640ce803f01b241fc07a40d9804e09940ff81c1219a0c0427986d5180a4dba032c06504f1019e05f87b9081101960f48da91bf6398c7fc827900ca444469c406582a603dc05f8c77004e04cc05180d901ca1b9436a870b00ca019c0c382d10a063df2363d2891b5204ac7fc94df04f209d473182650d8e37ec07b91111a72538401380e51dd51b1ea6f9289222245540a240e5817e036437186c71d76039484a8e98a9c305140a685152501537e0f48278a2ab45540b654dd838201229b7c0f502ce398a68fc05500a2347a6c5cb9f12ea05fc5b784c92182362a8c8d1910a0a321a93dc507065249ec9b74311862247e26ffc489091637fa1e0c171083a403400f83c0a9b7190c32685d2a9b352142ed4c9fa78e192c64f4a8b85b221d454553d58caa4f52800c2d92001535e2188624a51b003c94654d58bbe460a853c2db214d534e0528028a14f0be48539092a9a3)) (q (ReplayFast.packedGroup 6 0x147c708c64b0901383e16994869c1b2f641dd4af189f614045784e098d4e160a702c4fd129937ee1698f5c9bb7115c892402989fe00a26eac4a90936258a6cdc50909f627b261fc267058a031c1504c25852e51f2592c2d319fd2c8e3ee8f570fbe40b49d48c25102d2a061e69102938b182c9c548a79502229c84987e90e860b7417687e10ca6182c4e2869922e12716a4c89c4914f229c6cd87b3164630fc6ea4b239502424c3ee8f5705ba198440b8b250cc20b743ee8f57102e305c2978b1e914f2a0416e8d9b114e30fc59191850a5e2c6a453ca8107d2229c3058b289baf1aeca5b4dd59b9e0fa40064dcf8236098420689c702ee234a540c65b203e182c5404dcd8382008a3d7c7af2371372603d852102911cae071825b05c61cac3354db981c64f9a395c72b1fa61cc42918db92835371e29391769b7f038c2978fd29b73040c8d54db783ce4ea26d4c7af090133b6676807b1a5d367e29391de9b3b182c3e74c1f8a42307a6cdca691b170bac2f682a51de135d601d8f529acb079c9ec4d618f4e1bbc9ec4d39890a17042318461038206ec0114d35a82a1dc2699c09101360632697c51f1f7e120423187f38fe6052a676c51f1f7e1204243846308c20d5467680390fe5345e265815e9977147c03d814b022e2f748d38f75037632ea685c1bb1ea5341628f86c302be46e401d9142928b2cac4a284a9163533b69ca835488a713e42294cd383a617b49924ccb96aa4cea653c223217e089a63bc0c7280931be6a3940498d3093c75e4c638c96193ca6c4b5582de4d5a3d7c64f16a9048e09193ed1ee91cde169817d05fd187ea4e81b28b9f1ebc39b85ce860b0c1430f4c5b836e42e226dc5070652136c317863121da167a629d2a718a5158618e923f0ac1272625a89c8983f01ec6e0814b074a4c4a070c0e12171301e301807b044d038607087b097d706dca494bd7830a1e1a586d04b04490d6e1d3835a93934a9c653436585960d92226c0af0899020e04180371ee9271e8d388268fa71f4c9c54827a3d232240f882968fe74d8c0a647998bfe065a0d7c337035d02de05b91c28ed7334c665432d86060cb23adc45718b51bce0e1860122151bae77a8e9b0b6e3bfa2e0c5c104ed1b5e13b864f1fdd1b0e13b864f0901172e2e582768b9f12748b945cb8c9e46e22e4c5111f29171e0f2876a8b87182431045c18c9e1212207c40f1c0916f632782768b7301ec30182288aaf18047ac454d891e37c2273d19905f910760db8f74881b09849e9440ba1ea3fba203c58706be10062cf86eb0b710f9e28b85788797103c70143658caa42621b1c45f08150c1e32686430c92193c2eb8c6f28b1090601d8bee84330cfca2741f58bc60d0c26286890d461a94631415f8a3e121a0a9c1f50c3d054631f8641098a31a2098c595034616b2097c151026204bc6c44151820e04b4682410593d614bc4f240eb80b647da070c7252665033674485571e8d02f600493a681433cc479c83771e8502260a9815f1cd501ae028805719d901a6029904080cf139c20e922a8053041437d40278c16389a004c1a301121e640d180090b7a08b42e1842904e21b0c0f4806b06ea00cc0db80270d2a4d4461e82c5048206ac066867105460e8c0219111092a02340488307014246d42e882ad0b2e22cc0ff9369017a01a42a184290ce217440708585236a0fd413d85b51dca019c889802927d62d0a034c1ab236a0ab433885d10b2e4da42a18068814319c42e385cb0f723d4c2058c03099101a621483f5035619c413d85b506ea06dc8da85d1055a22cc0ff80bd00ce2d743bd8b6280cf3b94014803d879639f2014c0eb0de61d6c20683651aa1009ea05867103aa16f40198043007a02444e38799001216f40f4806b01c21b0c88882a30b8610a401e83a30ce207540198043011608b41f380670992300c048808d004e09c40db85910b8e073c1568103060e101c014852301ca01a407482d3299a0282074c6550cae2e1a050cad715ca2c1460f8b0a80d327a48b489c280cf1e640d18009045a09c40198f5319ae19445868c76807b00cc3cc86c30346010c048808d01160a8c338822d004e09c41c585c906d2173c3dc924d004644fc2a1846318124d7c76f4027804e00cc2a682ad0053180c11691111391009e019854d055a07fc33985c30f32068c00485bd04e207a403580e106ea34cc014822d2816010c888827b0ce2022c04880a10dae00f40e787b90ca248ac7a984c90a8a009c0838d9b1b3e00ac0344027804e342c07b8d2f19c600b40968066804f009c6038e5700d310041e38439214201a201ec03303460024035879903d21b0c2de82710b8610a4339838b045a502c88880430116023415686d7007a028404881d50ce209ec0ff830702a2171c5868c7728ee2fac2918da501d23ffa0cdc05500a2015c69040e981d2086468580f70336345a10ccc071cbd05463dc8362807b19c405e80bf018a22cc011947d1aea17442308218805334cc019854d055a00242de85c308520e8c01981a30f3207a413886c306d60da492687f3104e3e0c2e08ffb03fe01ac5eb80e102a200f45fe8d651e9a3c746e18f3f014a08dc0144827852e017ca3188271d0d34ce3cc86c303d200cc0d180090b7a170c2148495074617045eb8d328b830dac02d85c09a671e640d180090b7a) (q (ReplayFast.packedGroup 6 0x4c741a790cc8b97336c82881bb0b95198688e90528ac3117c7d491aa81b3158406c8661125212a455246618cc2036448986770fba3d5c3f08561092a194c4b9856f21ea252454e88fd05a63e844ac8eff13160d0c1f693cb12f93e8646e932312f93bfe8699140953b03642b091090add244e2b084b509520364330867316da19dc3f487431226436c4f34913892a244a06cc5611dfe2a7433980d8953b3e8477f8a9d0ac2125448f865f094a24641a183ed1242442c47482d321c13e8677f8a9d0ac212544928fa111d20b4c32d904d213a0c7427f91e8953b3bfc2b0867301b24a542b08eff097a12a424a89b114fa4ad428584ff150a237454e52b585a6437a94ac5611dfe19cc88580d8a50b0d246c251bd892a3caa8b8c2d305a2239a885c561221312547d0c67312253bfe33086770fba3d5c77f48f391ee12844794da983860d0c89349138a3e36a22b0d3190ac2244c53c867b12c351943f44561a632158433982a50cc219d43f48743251250f449d45618ac2198433a87e90e864c6448990fb28761cdc4e045618cc219d43f48743263215844898a1f22e1158633989610cc219d43f4874322e24c6433086750ce60a9416592852216148403d8561237a2c0a2b0c673054a4c64884807b0c060b2c34c87e70eaa1f7c7d09131063a229c86a92890ac1442603d8521221246f67d591a71d1a46f40dd842924a5442e33982a52632198433a928505961f9438a910b252a2c0a885d3190cc219d43ef8673054a4ad4953928922154ad698c86610cea1f9438a8673054a442494acfab250f06dc0f1424188160902942c2791e9a5372931d0cd04e505ee0bd82fca4bf4e9c7e4515b8b7202dc603440b8816436419d915aa497089c925822896ab012c80793b88183045c5aa80c0a03b40740d58c3ca4a7306c93c8cb0848309e4120840aa47f2cec2818b7e8ac31584581522f85960b4450b47d1836e0c743e8522b85a60b444cd51f781e6351ca0151e987da24827fdcffb1395449e893917720a6193465f5155a11218049c285b3069e51e21b7d25f22a90c561b7831508fd042ea56810a914f19cc4534827a1fa209a4e3d0fd138d136e25684da8c3f148430f51e38cca530a2b8c50f0ae1114e2508452a14b429480cd0d920313d3686c8f4c9e5743647954ec58a2a3b12361c51f0d8505462f18150a387144ca264b15803e2c52609c593182501ae029806a81d3194c07451b988c24b1a8ccc4f928e1450632a85ee9cef022c970415d89f239da085c51d2281037e0ae810a805b00b406f45718d4615c27a8d35126a93a6e74d8f50a3074224a2a5177a11251ea8b0d35126d1456e9a382788fa3301c3e88dc0863f0c7c2c5859ea2ab23e40c289f4a2870b441658a18a27f0b4c16588ea8ac30b2c34c8aff221224ec26d8fa1030a158456a50a5a1b2429250fc2d10596287a892c2d105a6266288dc2d105a6269a889d113093612d44995113926212a456c510b85962b52884c2cb15c5318e3208c62a1f70b4c16589c0a1eb12f42528972a1db0b4c16589b8a1d30cc486a50db82fa15da869c9590a1623f2860d2f125b542fe82890dc834334cc0d046d7a1b21b5c79f8276a15f2dfc28289dea14306dc96985a4a13f2c8c849509989f214144f65095952a14045595073a56a41ca83ece0920fa4ad40f38af0a0fb41cc0f38adb95b613e456e507ba57e14049175079a79e2dea839d30116fd06d60f281b4a0c741644f884fd13a5416627f850b16a13cce97e8f330a162d5a828c34520833d4ca304c1f863a307a4dfc2cb05a626fa2a5c54b088d40a63059298929b25342548b30a0331b5c9ae8fee8f5f13043d74fff9166389a53fc45d0a5e29fa787c1c726c9273e4e7850b1e1d08ae683822b0a1613fc5994ffb89f22732731ce6313be141c4e94e638a12142c59d422b8d32341c731822a9fa723e428589549f2b0b7449241ad8c9e190c0d694da9ebb30f4a3782f09cfb494c73e4e23a37630f408993f1013d35ce1098148823b047467b84d30c9e3aaa67bc11d084d337e15286f2973735cc66f8cf71c452cde95b8b3709fa2dca5c9cb930a4e2e6a7a6c40b04ea3cfe1a2833321992a0e5418a890a0e2a4a54ccab70a022a62541c5030a022a0a77bcef7152614144d74f3984c609da799d2fd13f13cc64fe850b16b501fe03f82229e57147c98e86c326b61202793c63b1eae305c16e854f0f0d3c6e28584ff150d273e4f684fd139d3c3e27f8b4c9dff0b7440b4ef78a124a522a9c5470aa619e2768c8b30ba5169e2d38ed09c134f8495e84fb1499304e19c944e83b341ac0ec47fd8a061ff494c45af8d4638222bfc2d724390e3e9bf85af071e460c35386a326fe160c609857e8b5f460c35386a326fe160c2be837f21f508ee04e837283b3076411d822284a308ec1284009801216ba609cc1321f507560ea86189deb0e0c05e91609dd750440be818113053b4623e86509d7705bc874407f80fe08926eacdd5287e2da2756c2d105a6268a74dce9b16d612a44b24e9b896a126c4b84ca585ae329274cc021002a0722745d06b2032088a73ed2d51759398e27e89d69caf07dc3f94e45a8c2121428885389a1732fc6854e278d26117c3284e25868a121a70fc2e51c3d3886133811d05ce0b1270fc2e7013d386e1688a1c9c2b15040b884269c27) (ReplayFast.packedGroup 6 0x3a82a0ec07906ad506e19e8cdaa82f00dc13b541183de027a885d10b0a0a5042a0ad41509f213fc4d05415949a14144cf541189f226ca796c31d1e59278e29489e289630c9c2584c538cbe314a84fc65b213d4ee64b09092a5ff099c71351838b0e4bfa87ec51521f93fee0578ffa8ac314442b04eff80263bfa134c59904d1449e27c918283eb070c89341af88c206ba0a8c15103e9464616594cc9deb0b4c8c841258cca52c2091c1230249373e3d98dce9bb712746ed4e778a3a39da682c3991de9154e34c855282b33cac682406982b201a2452c66511490676291819c88ef141c23b4d799af2128425d89728a833aac2a052db9f5e2db25b8c01f1fbd0c1618281a882a7182c0a94b67a7724272208cb711f5e2d9a062c41101892cc619485a483b313f459841d183a2076220bc4170b050a860e982a084d309a4a52494d929a4b6c24d894e871f177c1c7439587220e542bc540b8bbe4dfa653c50b07b9074683581d1194d501e88886dea71f41ac9c7540581b2500e12f8276a2374ef488d44b189624672801c4a320054fee59e80631481113e046844ea7ef09dc2d38f64a64f4fb49f387f3006e0202903c08b00850c3e187859aa0af197c82b405d80ba01640458095299516b690385ac9217242c99353f592fe0e9c4ad528385a64a0a94dc2d12535481e90385ea9ac3358485c53f184c20b24a3781228b373e8c2cd53e7a90602aa98ed0d91a720d141998fc59dfe008a2fbd02d0d5a195c3148b8d1f8a17da279c0d309e5169e852840b1e56406413885a6a0030b2c80052658cae40ea379c3470bd61bca8aac1c31b5217ac8aa49d5a4ca27cc27e89d4a4cb142c27f8b52a21f177ca1541cf8c9a073a84cc1b924c92a765d1910f131523ce47984bb095227921d1c313074501f654e807c948b145c98e490b948a12ec250890a948b243c2548a449aff2f140c08a009af32e74254898493eb42644fa47d38fa635fa1f3cb8106522d6201cc7f300724e5a154c51705520f9a3d0c6550f410196217806499d333a46bc8106a7c303dc74353d9a112313a9e7c2d30596270a8cdc30f23350a6614c82c4a6f7302c9bd84d4928b19cc4b789448ea74fdc9fd875285530aa40c640df830a037a59ccb3909f6141c5a753b98c5e49929d6d3ad0a1213fc51c4039807202029d6c99b09f6267a9cac50115f54e2e2838adc827305f409c40df82fa2682062c0c501bd27ee0be818513f54e1647f8505130d4dbe85589baa6d333fc39d41739a8e234c0b982c4a6cb0b4484d536385962c2a9aec07b06621b7a9adcc391eb94d5e5a4850716dd4d1e6da92fd9c0e03dc7385273885e4cda785c2d3140d3c0e305899294d74bf447f46c785a24d1a0b3c16728390636363818d0b05114616e82db14d50df61fe845107f50de693983791e0a0dec781437986f20df478550fda1fa0a5c26a408181021fca9aac60d13210206040808d20154d46165893ca4b3027492c534785962882999d2250a022f1e3058bc69f8b2e347e28ae4a44b182c9124f1f94d22cb478f51658d264592978cf1125e23c62996cd431e320f3c7845323802a008402f87b907793cb62c385a29e4b0b4416989a8814302849918f2d06f63c92991c37d06f23cda517ca2f16f213fc4f0531385b60b7453653018a1e45ea4b1c6550cae258a97ec181130d4bc61bb8f08a5c31ae43464b4b8a0a2d2a932c65524c94b765e5852917552f1e3068bc6a5b712d44a652c78cc652ba8f8d1f109a9175e1b480bd0bad2d0625484bb1681392e32493a704ed08860d882209b2b392c07b8d94a29709e40e0914aa57b1a84349869f000e509495e528d9efe070c32694289aeb19549634323a5aa0c8c94687c10d8635d424052d58a3e148419152d385aa437a963c1b9161d36fe171825b1b7d0a660638298a57f25d4297897e973707345cd449984260b2221fc43f17562e3424c8b2e94ff143c2a142cf859e29fa95ec3fd07794ade3d982610f71105e20b857ca52b06fc0e38cd6a47f4a7c2e051e98c1624fa8bad3a704f1442613b864f090503860dc80e09f8b079c5204a2f8a1213ec4f948858686177c78792b926fe1a9c88446f78e22078a080c43502fe035496e86f70201204e349851522e920464428813094a204203ec07d231d02be28184fd0a1627aa03ec8bd069214742ff931d24b600dc66b944700fa024405783ad1f8925be25e84a512dd25565a184a912a926664cc850b09fa267a4ccc99909fe28ba568cad10a1613f44de4ad195a213fc4dc4d9b8f5240b489e93ad0351276e6cd8b7309fe276a8c1c4ff09fa27324fbc9f709fe2eba8b1c5b9180e08e40d84d4b9f7e352c2e4430d8b72448460d8cb1034a017401d830d27ea4d4c4b592489e373c6c4d684fd1365450650585011421442e4da84ff155142be85785010a1227e2884c1bf19ad440691f85070a022d5a84bc05d00b2425a629c49b18a5438660f919ca1b7017402c82268fa3162482687d1217112b68a184ad1c370b2c70d50bb8c9a099413185b106720d340115079a0f24f3c27d8bac81834d4c0608022912342ec44850538afe30f24facbad09fe27d25f8d00f17e208a27d4c503159d0d1e0e1908922c609cc19a834721993e8630591009dff06ec7ef450d8b12167c996850c953b0d242e44913a30642240e191271efe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc3518d2f0296044c0ca92bb011e18640fb920f04d608a20c9c6411f862f64230864f0c96191c2629325290a174412486411f862f640c8851f0296160407540958116118c22f86410bba3f0c04a847d08f606448c686011cad025623086410c9605442ee932508c6193c32386890b661a8c135940c8117025c04a80930116191c320819310861ae4261868d0c32318c15190f6832743640c942918a5245a2024c4891d9d00960128035253e0e6402180b31d8d00960248303016608b40258043004a0a441cf8d6c85233c5407e8db0804b0e846c88d351a0a0a443a584f3033200fc01291111ada0e3419681071b5e1b146d9432d885203f46a08051079e0cb436a8c2287433c1c07e8dac8607012476180fd1b31012602483a1060608b4763430380920e841818e92809351a402580491b32023400880f701de379a181cbe307423c641c583a106ea409c6c88be31a6a444405381791e123c446a1932d005e0c0c0288db5268e04cc61182910d921b4c75080d309e134d66c88d35054936460bc8d93298a36440258049011a3e3a6c9ceed01fa369a6c8c3a11de134d669a8d9101663ada6c8cd351b4e03f4776915d1de11d2e74e80fd1b2513ce74880fd1b210de63538227045208e48d9432d8e963c1c1bc8f0d065a0c0c2794d6d9e3a03f46da4d3582f20a8c69a86870fde4d1a69ac2a30fde341668280f701f636ca682cd6d01fa380a67ecd05221933c6351824f208a416c11340398a3e3efc38f815f08c600e2674c6950fee4f5a02fd23b2209016602c805f07f132be5a6852f1685326ea4191ac8f1b16247af878d0ebe167a515c1b71f91201e24b85290a02115c94c84731002201c3bb87551456430a602c657252d29fe1a1901887a719543d4871d0d5a440c1e9820a93470bac0034997922a079c49e47ad879e3e243d648ed816a02a41fa42bd857a3cea3f7c0f101e60044847461b9dbe12266028df3091237aa255cbd90c3a485430d426384c637ac6f78ccf0d8a37a2228c2dd1245098e07d8262881f12747cc43eb9bfe103a10dca7714ea4c4c2c3821a84c7396467d8e530d8a3952125cf8512d9086e93d845083f3392c0fc40458a3e515c33686830d0e1aa4361871f1c22057c7df827108c2118c01d87ef06aa09ac8d683eb07e205340a587f3296e30f4a5d818b0496011407541f9a74e07e2101c21b049d07e647680a1a74e0484152868703f20282090d3a7014204840fcc27723460c1a090cf75054a028433685dd04ee193c326826304ca29fc0c891110096012494f808f011a024405980152212075c1108121241e12ac0fc860719e2080c4cb899b13464ecc4d04a7f94fe0a92050c0a1001e012253fc04b195e023404880b10af629fc73747ef84e200ec0dd87ef0d0a1a04a2d8d348fdf4b541918d8328b619f43f74a69829a3f840a540a181424e9c47647ff8ffe4aea476d11100962d547ba8277011a02c428a8c9a81434a7c05042e98d723d8a050d3a7014107ee161823d1eb9028605081fb0bd23dd45f193ff2222012c8d18049011e0234058801105d2048467485e914d233f49a388ec99d34bc467482ae814307ec9d380a08b67120c24386410d4a1a22050d1091eea17a41528f1f0956012c8d180b5014216ca78fc5e90d721a24321827683f74a7c0fd4b2d97b248c22d9c2eb0c2a3c7a0fdd3a703f635dc2d886a716a907ee15281fb0d0e52ba0fdd3a726ea3eec65781f5054a093c7ba82eb0b6609dc79c864d03f616c43538b2d298212ac88891a3040628241bc54c19cde52c6058818c965b18541758b2d14d23b222d9c6a30d0616ca7b0c5ff1ec13eee7dd8486a95f4e9c94f9374a5c319bc97054ad8d4a1714a55c14b084b0594a004045884a011281fc2db1d51089662b903f044952962ee868aa437148c519511da23a07c49a14e2ba3f63f1c86e4d7d83e209a2675c227016e08a2674cce919d60ddc097c12f1c5604bc6778d7c9c5341ac90d82c293c7149c4f1434f8c0207141a78e28a3f718042ca81bd0b613f1e32591fb1ea531e663c8fc69fc3059495d4c799fc231e22ddc6630b75521e305898ea3ab19bc35c868a97eb19bc8ea4197888217fc19f8bf5032d3f467e88c78a8fb1f2c030871d0415188e1da8622a8f7183484d4fc18c1a3f024f2c17d13c951e619c834d209151d62f3824f28e12f8616593a28c471194311851317c21052a38c61516223ba2a31c50b146151662f68e8ea7bf19549ef5455971a14045e54f4f867a306c6e084291e9d475635c91d4a8a706ec3dc4a1b980e16e418e82391436306a6b0c60b1ac1482e8a883be946728cc35a51f1868a3fba833c60b20ce1aca893d20b0bb1360e7e7834b090d32ce3068d82928714a44a14037806e32ca7a7c3a51e9d2d2e288912689bb117426e40af815e2d2a893c45f23e1016e02c805b0a42052a7fdc2671f5d2d2e7fd912716954f5e13393d68e8f1d1c1964c258d263092768c5811da1513e05a83fc84db07c413643a387460ac21abc07906821b7a00dc00f00360d5c9ce424b813a092c1b685daa89b0a948a552058a4201dc90252038a4201dc9014d8589963612a25c44300e1511e19e815e8713176c1c485d2a4ab495480540bba19602ec8738cb0a87f02d4038543d87220e6c23f4d5183723d9a68acd150b6e3542a1dcf110b6e) (ReplayFast.packedGroup 6 0x16a413580d9261516a613582810c060ea42d4826b05021b24301833907511b26135828111c21b2434986031b0e0ea2470c6990ee3424c16d86cc8c8b2e1c2808bc48b5332dc3498d868a932b942808b00850309ac14083a903ee16a416d82ed0c161912140ca410a02296a135c26b246e450434c83a903ee16a416c82f70e723d5c9c9864484d709ac27b83a9143a43443fa86990ee2373c522828114ea199c2a48501141a2e122a4c6670fea1a645068bc2850329141d48a1d09ee43443b88dcf0d26516c34c80bb0a9251ac17b873b0e7a1cfc3d4872d0d9e286c31086250b0a18bc31b933308520a043368cb103960ed447085d28a931a64280931305ee1cfc36786250a9245b2522c3a9143a13dc86887710fea42541d48a1d09ee43443b88a4515311dc603d91fd0d2619bca49825f054606ec3b8914b076a3702522c3a9143a28fe2c48a1b0f521f2c3ca4a1b8b42167c0db8a1a8edf0b743b74a1da46e2872511ca2327162b4a511c5011f5128765418a0585ba199c50288050d9e1e548804a05902e4402470c683229509ae1d492a11c121fd483c88e105ba41ec135907291c31a64839885b9b3a4c1a122c5890d3247fc319947e8177091411f80ba848b16e412291208d932bc456d464594b2140451f45a99432140450e43a987523bdc16e86670d324cc430590ae875348dc65e93bd215d04c62ff866f0d2646349908591069a51e432887b902624aca1accf01190a3af2005c6450016070ca14400b8d42180400583590b52084c1d483fc86b31924322863d0c8e1804364833f17e1002e32290390d261fd430081c3044e3ad41ac885b00151fd664081c322b51bce34a9235201915ae51182550fea281212ac25514fa2c240fb856b179e095453e8b0911c21aec30f86f3063a46c4519c51f1a711bce12a8bc90ad62f3c53e8b090d76187c5b0843112822f4a2b5ca7d161209542b2c1f7093309847bf43398d2a361a150d1a704c2045c746849916e1095653e8b0911c2098412a939b0542419494681c30de645dc2f5855f271e4472150ca7d16120954130939b11c229941508b610bfe15940f2856b036e06fc94d82d726a6304c19c85eb0b5b444486a456b8bfe35dc2d6456594fa2c2461e82d714464872150ca7d1612098415081e5187a0b2416b811b243a2ef439c8f5714650a8612a82a1243a4a6c39c81b71eae4294563926517150a8653e8b0904aa238416b8ac323762ef408b82a10cae2e2c8528a451ef50a861688a7d161210747b4425584aa07945e78bd316220a8212ac25516c229f45848261187a0b2416b810302362ef427e86fb175109565e78a7d1612179c2b281b314fa2c24130851b11c2469c03d8e8d04aa301c890946f037608f42b5425594fa2c2415f82431f9a0954a38456594fa2c245e788e1081a30f48dd8bbd03ca179408b81130aca2e2c27d8b1b14ca469c0f7856a963719541688d508acb146c4708d83175214bc2b245e583e206ca2b2ca7d16122f3c30f84c10aca1794a348ee495870b5c53e8b09218e0b745614b19874e009a519cba90a5e28ca563ca7d161213f42838bbd1716486c4434a7d85b60b2c17b8a238e7e1b3c58886209323180c716920324a50c0e7168cb082ff05fc18148df8cce0b8c6e341938cce064a35ec52509f21af4879874f02f249f23fac73713211d2e16d929a89bb128c26e46d58cca182c98b46c98b621a7c32843eb84c23d720fdc26103f50f2e1f583ca824f116427d91870fbe1ddc3c58c1f22e50346325864d01a1020604081268d8b133429c42f389ca14e2023c695201e011c04880b505e64af21e8c69907a117a60bb8f8c8ad7260492944f38ae2458223ed23703f24a2223dc68d0cda17a21d0c4c302b10d5633694a4865b199c1408f6d1fc90c0e2578c7885334f8c843412183865012045c08b02424e0458e408b8116048416b82dd05b629f4563825f187a41ac14c408b83f20a8c04542a9854607e2124c2e328fd04860908a7d05522b1c16d824882430aa456382db05960484303929085530c0c1548a7d237630f40fc82611f56525c6a3822f1bc90c0e09082a924b22fca154c2a905ae092604582491636048430386210f961f243d48f570d6618bc5f585a08553099c1248b1b0242181c1618b1f03ca0a868e593a8849304843038249246e4ca4590424984920aa41508b21144619b453e81210c0e07e4168868b0d722c6433382dd1b0245b42a8893e8543048430382a08553048430385dd16420a86a0f901e8493070ca1585dd280a2c820c9d18b05c639d2090c121163e064c12485dd163609ae3058beb144d09269de8b2083272c7c04582a30c163c02090c12114f904a632e87f482432c7c05bc60b012b405c9c9408b9642424c3f286cf0c42182c58f40458116117c323864103261784022819110c634cc28b86b909861a3466c8095025215ac4c0834b29a205a47a981210c9e1904150409589861ae422f82a8808b064c28f804511be121a022c1930bc20254045864f08fa011488b824f016e31941618cec808b11f40c985e1012a022c23082491ea60d54022851f03260254231845f04d60c0a022c5e10c8e0694890804517dd0c0e8ad8e5684d7178432386410d720114346424988fa00ec361419381161184231864f0c96191c3208fc317b2064428f81930d12)) (q (ReplayFast.packedGroup 6 0x18343224753866a4432155d0930fbe1e2c15590de8e9b4e9c7ba40738e9a01cc1d98e1e8e2f48742e1c2d1239a1cea2ddd00f00964a7ca2745258b86149457d87170b762c02292c7530a4a0484580886f8bc64a323a9c7530b8629cc2928e1b21be2c040a881df0cae4b123a9c5c30a4a04c40a8886e8b87170c5808717a1261f9436786210c162bfa2e1c5250546170ca4981b70e2e17841168ebc8e2f2bec151866f04be1d4c57e45c38a4a0a8c1a3c3470bc631a2292c9350a4a25cc57e81e30e2e1f542e18afe92e725cc2ee93a7253e4dfa3acc5dd285514960db94051602524c3ac852515f924d65808935280a06dc33d87e50e2a078a49acac9126a129c5744065889201924b9cafb12e623842ddc7590b7525ce564893515f62c0425e867b0fbe25cc4c3831d064a361456949879602196c8268afe92e724d425e8afb03be04c489848e1a74e524a12ec62104ba1f22437c0d916011d6653989350eb22ba40fc80e310dd1d66470875928d60bac8d28eb691c31a3c2f091748b7729cc57e81cd0b0e16ea437c5e128d60bac7638e07208a03ca2ddd46b0b751d66a3582eb1de11496a35938084ab34546b541f595de24f40718a7a831f1d6450a412d8b121e82034c4c1098a01a44c38495025a063c0fa852512b6477c3ce87a914fe1b5c12a8f29131914960fa84c1067a09562e4853883eb13140348993031e04b426084c500d2261c4ba849503ea0e94625897f0fb6117427c8f4f067a07dc48a893d059a09543e186ef0e9e1d5414091990bfe263212ad48104aa4c844c68f031ac907d603484c5031e04b4260898712ea3c0c3329029192a4aac89b880112fe09542c4902d110e263464793e9132d063e03484c512ea13042948986825b01a426289750982261c2948069098a125426088ff025a26344c386551bf504b626084c500d2261c4ba886f12fe14941a1938511fe12540fa8539122a0b54470878b0d5a42cc6368bf9025a41fc0c78c3291c325d4332898712fe14943ce880123be32ac4ad932126a921be1a185c888a713141528f4c855b0cf428e84c1098a1b5c15693ed1a96467c63b91952502332a034c4c100d2261424a931880d31254034931912e501a624a865b0cea1f747ab84530982131481480691a962562034c4950cb619d43ee8f572636184481487df0f16036413d806912f9114e24a93be88571a6c818874308520bfc0bc8e6e80d3128422990b30a4a1174215843700d2415a309c613273e4fe491e4289851203c23f8cd091a02123c66447dba7ea264a119c23329a51d2e0f3874a8f5b164c2d8476f85b628823acc1b9157d1d3660a864f285e0a5a3a4c22920e201e40f880228def07bc4c84445a5e6467a159c1e705664182142c267050a431a038c44500e1104622c90e0852b0a542db93e50eb1083628c8d6283bf077c91b841083bf2a4c20886f71476077c5bd8601038650343b741df8dee28ec0988a930caa50e456e81df0e9208340fd474982622a4c32a94391eea2b720efc13115261954a1c8add1eea06dc0ef86f71476070c5bd8a930cce0b743a48b7e83bf10440ef82a308223af42f093a683bf077c3a6476f96fa49ac3b741df96fa104430681df270219bc16b82db15ba099c161906b0c2a475c3418ee88e9b077c20882a3082219bc3458fb30d19077e5498b7d0dee28ec0e18b7b03be3102208cb8101b21d3456e82670dee28ec5c081312126437c16989d904d610423a6cb8102620b2c86f42ed85b60bb237bc6f7152628a45bf46f78dee2b743a6813105461b9a3a6cb810e8f0b4409890de8def0b4409886f721be2e0237bc1ff02620a8c1278c5d28cd1b9e16881ff1f56093c0db8c5d12a11b2616d860b0cca4cc2322c2d10b530b7499841759a8e05d497984d488074f6c37b424988061eb20cec1e704b60922066c19d019a4daa2a4cea51e9216dc79b44d793262e3406a8a0687534c4c25786ca81bb1d3437380dc86130afc93342d99c2a14e2015c7f100560f3c3a34133879e4ebc3ed40e7826621bc07342818caa18ea135ca0d1b9d04c61358131050228a447042818262096c1d4826b03fe07dc13d80d909ee1a6417582d9196a0bdc0f3907d0e761cf4a2a87310e5a199c8b6933121063ef412785230c0e4ccc08181cb1d6e135433681f90c964822098c131075209ac0ff81f70d920b6c175824f1532079c3058ea906123b22098c26b03fe093c098826b03fe0ea40fb907320fa4ef426b8cb6826304c41d4826b03fe07dc12785a911c24ef4305854904120a042ee861505463afa2d4c645246e2872098c26b03fe093c53288e104d60ea42d481ff03ee13dc86893bd0c1615241048281026218547744a6584d607fc1278645143a29661518ebc8c8b09ac1d485a903fe07dc349824f03ce135c35d919704d603849de864489af19bc12f82a309ae3a9a50ec8e127725152502d0ab255e471a2d4ca1d261609ac95083a9140a2a0c84987e90e86487485582d70b512916081814a944719a416e860d266116a68638a228567182c34c82b328fe1cd431785a891c30ea413581ff03ee2b8c2808afe8d9329b42808a728b53202440b4281a72a2b7a135c3a904d60a042d4930b25421b244708a0da18e0b5c8c28523138d238613585a911c21f747ab930b1446440432d82db102d2386849930a8d93) (ReplayFast.packedGroup 6 0x11b634a89a2888f199c8f4443f80464d14a1741a7a61e069c01143e993f629aa1a8c26d03ed0c162c39098834f069c0d292691f7107660ec87ea85db178c7ee42238356471411142ab803e14841da91110fe5076621089ab0bc23e720e3cf351e8a07162db8ea2805f00bc24a867305da0aac0e2854b1e56048447992d31215071624a82ed038a501428b81bf038e12047b988111ea5071601790df055625bc22382ed0a2e07640e2802f092a036484987df0f160c1444b825f06a2389424080ab0072490422a8103254a3d7c65743518d86240c86c81bb20a10c164df8ead0f66172a0ecc2ed1af2125487a8447055607641a1835108c61184a0283e909520c121f4c8191ef50c1645b8f7a855700bc86f93bd21ea111c0e283e901b20bb401783050952197c22e908d0cee46141558ffb12750c1624a90930fbe1ea41698ac313cd0bb69de856e838b4ef40e242599d5a437a0e2c4950ade43d41f68447068607140eccba30952262a0e2d093035f1f7c3d483ed063a4f14a02402f838a06bc017856f0cb6424c3ee8f570c16205c16b80d9218e0bb488941c5835e12547df41af835e10fc12c84fd03b2125401781c50952151c5a341c592b2253c32f8305209906be0ec8495005e0c1424a81c5005e076421f8897088e12f425280d91022175c0d7859d0ce645244b88e130ce2334a223c3590952022a21fc1d9092a0714017843f112e3cac4a2443f83b212540178f2b04b213f44aa4305863a057a12cc305092a196c33b87df0f521f740ec84f70ca60fa428690b904b2428a1f4cb95095225f2182c1d9005e46f45c884a912f1076627a84fd129a07640e286731baa0fa416ac5ff04030cfc2d641d98ade0764236820083b30b5418281d916c90c162548e0509e90b560178a3f05aa257c51b42d58cbe19dc3ef87dd0f523d5ca1986d5147100be9de802f05aa12a44be84ff11f90b564f384ff172900be24a8673005e4ef47df843e805f125416a84a90cbe00bc1f688dd063a0d0c869904d1fa500be16a802f09364ef45c28e6326424cbc5c4402f85aa15bc84987e50d9e1f7c81687a90cbe126c1ba84cd209a42e4017860b06090b5624a8fbf277a279c2848b6c838b0b540e284951f7e04c216ac131092a3efc78b813105aa125422384a9171e13f4a238b40888f04c44bb84fd288e254a16ac4950ce612ec28184f9096e1284045894f11ba4ba20e2c1c512ba182c97a41c585aa13440988495088e165c4928e7d280a06f40e28fce924b111c8158131092a151e2c491e1096706dc361444789a2151c09884f7092a1fd403d8603035e2494223925b09662e72268cc9d0a8e24b416a81f70a4a1cc44928b8f173a134499c492589521d5a082c10505ab4ef497a41058ca619ec3ef8925020a24b416a92d0925b4f44526492593c6511408646e988be1724a5f8426805b11bc01684bf0dbb1b7437448e991d22a2c47d429585464fcc0fc4235846a0a52487c1c304e523e62ee942c8f570b4c3d5873684c7098c72d8df101ee368a473c98911f22e6c49240df81be239c0c0890e922f128c91941438d4e050a481d0d9146504de168871d026e4f6a475c1b9243e1cf2126c24d1dc111f6336900487430e8449d440b886a44cc89743a18742149430586210f923d5c94c893287431da435c83a1227e146c49d840b1fea245c309893910862d52205c3a10ed244fc28d84c716a90e863b483a1108624e426386b91fea1b2c9c043a186b21da4205893708fa24bc192893b27aa141c2858931074223aa23ec51908fa1a7c2dd447d881624dc3b486b91ec6240c0dc847c88170d64496840b126224f44978519128f17fc2dd493d8a0e28c2205c359125a1da435c84c308162b2c47593c728c624ba496c7690d72195432b8937126205442618ff50d960bac6418c750cfe2b2248cc0691f9d241628b9051090d1da649d9211212624f2304c7a906524aa2114c1bb045111f63bd893a86b325241ac89050c1611f4150891888fb182c1ac890515a618843e587a9286611f430489470bba093c52c460986b2241431087d50e861f2c816948126c224b40f2905286b32b4c1ac847d0c162b6a1acc35915a617744a386090c421f343b4939f12322b760e1949286b32b4c56e89470c120d6431087cd0ed24e7c151891895bb2b4c56e8607285611f456dca270c4206dc3e48f5729262b6a56ec60b15a63c0431087c91eae0a8c56dd39312312b4e9de894a85e305a443182f095931ae42618ac895971904564c2a90d192b1e0a884c30d72145c86c85cb007218148a24ac38dae3d340af82711eb52a663d4841d0b492a4e9cd8c4e9507054420545c58d4633ac2e24a7d830a0a622e5c4c10b9519162ff90ba8543199c322402b86ee00aa00bc01705411bce34986f282ff03540bf4a7399fa5352448c3431c55175e28f8d828513147c98e40c981920a2215ec0191dfd05be0b782bc8b2f224409844b98b2e175a080c4b90201299634993f694770a1c9c7413985a604e250ec7b31c4527666dc863921151ca68f5872929451a2e34582a3108607e2470d1f71bf1102e154840a914f4c3c9a4447d91c2229c595847d13b22b2a366c65b0d9a19da470ca0d11c22caa506d3bd1651276616582db10b62ca24c3c2dd15691fe63fc90c892e7189c99849358eee1e2c20846698cd2))) (q (q (ReplayFast.packedGroup 6 0x14c02a8ff310ed03be07e851500ce014c02880550362061c670936d19ce03bc15e418781fa061c0d8c13100a6015429281df05961d9c32b87c683370b6c43540fd80ce066c08a845f0a2a1a4c02b805100aa03f46908c4b22fe056c20482d90842343c600809d041e19b40d8419b8a2a05248d5816b169503f63498187020d019e033807b01fa22ec108852f115d03f602b819b111e325444c406781fa01ec28a8067043e145403a807b00a6015c02a81fd048a0d947208e351c7e090c62b937b01361dd21b2c05300aa10c443387670e6a2024843888c848b01ec1228431057b0b6c433424580a6015471a821722ca38f43418e42843f0f5c22792e283fb14540278b150df210fc23292c11b9d019e28a80fd00ea01ec02b805503fa087c41386f9119a019c3058c8f25821c8442e88052479087e029805700aa087a0fec04f00a6015c60c842709a6119c22f84650a4604c421f91910a4903f6029805700aa07f408d80fd043f23342928c8f216a1d9a07ec11b00f603f2108c0531126233426f88ba83fb01ec02981fd1126233445d860b09fa067c45741fd80f6021e043819b80ae014461683590ec61e248ee4187810e046c077410780a6015c02a88cd191e1f143908735100a1d9c9c9852510ba046c3378267241503f604380ef80a6015c0288055185a1d8c836835901b71d9c43b408780a6015c02a8899191e32543e2888f0e6a046c3b38866805b04ac0428003010e014c02b80550a8a1ae428d802d029e516c7ac819b043e085c0778e33027e365c72681fd020e3acc2c180fd030e1c2c1c986e501b63ac20fec4c7055209e2077c14f0d72516c28d80ef27924f042bc84c7201d03be35c814f28b649d47ac82170aae014c02a8b1503fa019c275927f0a6e03bc6e58e3100aa014c717900f1086131c86e86151c6e38e424692251162223445a846f08d611da0fec6b9029e146c10f8075009e07f409f90fd00423f7a0fec51b0d7215f489d84c707c5066e35c814f28b6146c2ab805700a201540fe9025033649d468f8211023613ac69380c7199a123c458886b116a0b2c16d80270c160912108c19b24ea347c35c805100aa4f2497c93c11a3a348c2bc8377098e220c44041fd83fa015c028814f1eb2084469841fd829e3d64108805300a2338c0a78f59042a1ae4a2d851b03fa046c16093c92782482c2bc868104f107f61b3811509da13ac62b80c70d72053ca2d934f22fe155ca248365013a0edc15e81fc86cb49d402883bb0636498410783c106ca0fc43b58cdc87e301442478d530d5e34ea1b2c8b110d6223445083290a0e0d921e0cd131ad216dc6a74367a46a4924805414f80ae014402a86950d26303c0a78be5096a2fb20a7cc0f0de21a4c34a807b029e0d9c18481fd000e02741de4367981e408c02b805517fe31543c183c118b100b635c805700a201540168c0f210a2f9462a814f20660f0489d402d805a0aae28d8b54820f146c35c813f1cde105c226402d8a361ae426382ab005a4e5c0838791027e160a083c51b029a062c1b3402d90860aac563820f098e0dd491b851b0a8a04ac02880550062052c0838d47005a0fc469284d91d5e49d46888d670b6e35321f8c05100aa0fc468e8cd109b203e468681cd101d0fc6028805508de20fc42b83e585ba1c5a016c05700a235146ab8cd501f200b2155cf590a361ae48cb8441241a4fbc25d861f07ca44440a583f505563e7a1f2c05700a20f941f88d308977015c0288055109223544398d2d191d12de95190ac896b492437944b1a3ea303a254d0b5191d1286282850310490d6602b805100aa31ac6164127824e48dc2b54127824e0d649de8a6286b3424c3f487430afe50140db90930fbe1c7412f85c70585049e093812121261fa43a1835913121cdc4fe4359824e424c3f48743096d049e0938cbb04d6424c3ef84a109760d649de8b8886b31f7c3bb807b09f612c449a9441096a0d6436f831d1531128665d812103fe19cc2508989170613ec25a8934824f04840938ba104be424c3ef87a90242049c4b88b4513922dac7ad8902894b1f9438a81e38372078a093d0930ce61294254826b19763a6c09384bba77a2eea093ccbb0fba3d5c0939225265512a684987e90e8612a425bd09f14061cdc4c744a9a77a2f32252c4a9094a27f479892b4894b097c8498277036e1f7c3d4802f094912a612f909304ee06dc0ff87e50d9e1f7c3d4826b0952240c28f831d002e0a242d28a0d179a3e845ad44a98ce62ce47d78b75169e314c25044a5a17216945af831d0652433c5c48903140512862b58a5d04d62ed224dc261292d0ab63a381ff0ce6128424d84a521261f7c3d484a90a3e167412f8f791f9229940db93ed0fe6169403b831d02be0ab468b44a9894a424c3ef87a90e8e126c28f84a103fe1674339825f1ef23f245329326894b126c3a381ff0ce60a94120445388a600e224dc4a121261fa43a1865b093642ac8df89c089431d1c24d81ff0b3a19cc7f590930fbe1fa43a1825911e612846638d4b1e7a4bd2250c9cd0aba23ba24dd0930fbe1fa43a18137826e42b212cc49b280a06dc12c82d121260f4c3ef449ba80a06dc12c80d90ce64a4c24d89a1134a196c849850309b619c484e87e724561d547b280df021a242c2ad449ba80a06dc28582d316cd09661e192cf04b1) (ReplayFast.packedGroup 6 0x14c3b3852505d2219a013c01100ce00b4258805300aa20d443b88cd0ece1ccc39a870d1012291c10788431116009c1748898804f015c028850b142500460ff8067005a12c40088027000a20d444c88cd05a6142c2878d6323b637dc32a92c510c1001602b8055191e000e30591ca80030014001800100a6015c028805505a6142c6538c0507b639cc09e813b085e05f406e832e804f12840278359004e2092027c835113230ac60e8c34804f015c02a82d318561c0c3838721017500460338513005a12c43018d630022192c232845f02da04c402b8055191e182c3908805004e0b4c41792991055009e02b8055191e1bbc0138e730c760b5c32b91612072228a008c0670a2600b425886031ac6015c02a810b0c4e18bc3318667041e01e4008818724ee04c47aa8860802301bc008810b0cce198c10780790cb218bc31380670a2600b425886031ac6013c02b805500d604c47aa81068023019c027805300a20074008801f04de047c7a88eab11a601cc0d8410b80de148c0338513005a12c43018d630215061e28983b5066e33dc311410b805a015c02a816d0f7a323a037c0670a2600b425886031ac645ec20a810b00de05b641a88cd05a6060461587050e820bfa085c513005a12c403386031ac645ec20a83b5009e0154313862f0cb2198c333820f00f201ac09881070c163132083c02d106a23346438c2a80d701ac9a28ffe80f3019c01682d3246e2082037c3b500ce144c01684b10c06358c02b8055191e4804305902d05ae1f2c8b0807900d601bc1a08f9307f901be30180791f260ff41a692ad1ee901ae03c86030a26042c966834b1cee0df2033c02d00ae014402a883700d6019c27b85050a12142c46888ab113a117c9d088b90cca01bc42788e3191e4804305872105ae0b6c16e880510fa2194358949d1f7e45642918571098215d48b0836d1036031c03c817d0fe101be02b805100aa21cc38d86ef030d019e016883705a6014c028805500de213c43987230e0a019a037c8e3005a20dc169805700aa401c02b8055005a20dc1698e7311b2195c48988aa80d700b441b805300a2231c27f82d300ce00b441b84ff00a6015c37e878909c2117445c4067827605f440d402d80ce1c6c377802d043d019e016806701de213a033c02d00a6014402a810702da046c471806719c201ac9a7860b19e9019e016810702da238c0fe8721100a019c027807500de209c29185350a6e305c04f886503de3fa20b6c02d118e05b43c78721043f07f4471421189823f3a0fec05700aa323a0cdc07b009e046c7e68dc900d640940c483b32821041e016887d005a041c02a87330e42015c0c3cc8f11c505b6016805300ae303445c410780a601543b34067805a041c427806710ca2344027805300aa206c0c2816d118e05bc397887c82df3edc8d381f1052e357a0b6c02d11a2206c0c2805309ba22e208ac2d100a201548ec4107805a0b44468805100aa206c2e1937680cf00b44688067109e4edc29488b880cf00b416e8107118e09ec0298dcf10fa40040c2881a805b00b4033410985ba041e02980570efa42449d5408785ba2162033c06703ee019c0298055010e211c41e87670e621ceca64880c810f021c02b805100aa041c439871b1eae1bbc9868876820f021c0298055059a0adc39880fd8e7642aa077c05100aa21ca05dc5fb0c521a6a043c2dd246e0b6c42840858cda4822033c0fd00ce041c035805100ae01546908085010e34f480a94bc810f015c083805100ce021c0778d5c810f019c0288057020e02140358ebb1a7a03f405d816d19aa021c6ac819b091e352408a805100ae01540848d20822b014402b85bf1ab503be04380ee81fb02ec0428067020e021c0288057013a01ac0b68cd51ab2302c69e80fd084608446a440fd80ae014407e4107810a02ec083809d0136107c17781870229041e04380850176019c0838115204a05bc02880551d76346c10f9121208a07f210fc05500a240940b68ccd1a4e3e0c68f8211891e066a0fed00b003e3e2c64083b882df026492a411580ce4094028805517ca021405d811521620bac0b791210cde482a08ac067010e0452083c085017648e40838c57030f0d9c043806700a60144679818719e906c61518ce4820f021405d9234810f02ec29c40858176019c0438107036214ec04241b180a6014402a808d0136044c6708dc9227246ea042c067010e1484042814a830f1abc6734085810e52dc033812b010a000c0288055030e0afc8908d271a324aec30b868519f233343848d24830f09b40c3808f013a28720c3c11700ce02ec04394b71972061c92992050b89061e0838cb907c250fc81b41079972013c02b805100aa43ac690806b03e207bc089830921020c0c69e8d5d0a7a03ba043c087020d045602880551a52349c3578d1a820f019c02880bb00ae0154690806b057e34f40838bd9029a340c27b811505e6356208ac05300ae014402a86af1aba10646aa85511176233417a91ec820f019c028805700d6015469082bf1a7a044c05d805100ae015469090e30a7e03f66ae80ef8d5e3562043c69501760ef49c183bf06324b0492c91bb0176021c08340bb80ce3b1407780671ee2013c34980bb23fa180ca2d8115044a03f427683b5229619f48b18fa31b9903f602b80511a7a357435786ab0c16)) (q (ReplayFast.packedGroup 6 0x53e0dd8d7c827b0244025413ba382088a08ac6550cae2a52085d373149904260be818112ed041e6bd8bb281df0d449a940dd976a210c5d640db997e3d4a05dc181288a1f8a043c215235901f6a1486610bd501e65e081cd156501ce1a18da914fe336c2e4935f0a720fa40c8824f1cb9019e3058a068023264c008935107421b244ba40538cae1fb2028c2d1060900461308067131a264c781858904122454029895b27fa252c0088969197e01a44ba805107da199418e8333227a4c148b0401180a6256c033801111fe142c4c9898d0caa510c3af949880a7019c4c689931e06082448a8655147e23fc3e7805305a617ca029c99300ce26347818209122a28fc47f82610d2a1a6427b80531f22142427f921912d225fc16b8cbf09e5014e9c280530261019e1308f0300ce0a94495890f05422452033c26113263c0c947856b00ce256c34a8ed509322454168807312d2195c283909a80e7117c028406fa73e1ed438c902d100a417a033c06f00ce0b4448a406f80ce24544c98a29125601bc029841d050a25a44bf865709f62542037cf0300ce245447f806f00fa25a2037c6570a124d92033c1c30fea3c0c8c788ff12d22c948e4405786522a643e594d680ab01a482a40539326014c4c6801112b628fc0d9891501c20e82029d0a514fe4e9a008c3c31e06264c40e898d0b124ff44a5805312d200b400840539e06264c283805306520d6c927897f03ca3eda016c6d71e9a09c401640539e06264c32b805712b6014c02a898d06524d449ea40558386015202bc3a100ae26343fa8915059a426a02bd107147e245202ac3a1214a25a432b850728cd014e2838657074224544cb82cd23b230142fc86cf26f901464ba899312b625fc3ed92bf0ff100464c6891512b600446ba88fe8023245416889930372195412082a504be1d2c00883a10d36212c61b402d997e09dc0dd8918802306e416887430e4a42ac17b8205191a0e82002c03f03c100060378011000a226401687df0eba000403388a8800301bc00880051132000406c805300ae014402a87a90e621d74039831d2292167c1ee820f0b0a18dc34c84fd0ce20ae446192ff10ed01ce3c580790eba01cc0378011000a226402b805121ba222c192842f07b101e600880051132014c02b845508be230c27e84e080e701bc00880051132000402b8051055a233442684db0a0601cc454867b0fbe1bfc3ae8c2b07ba20d4027c31d1205004603780010022013a039c02f0001013e000867300a6014402a90930fbe1bfc38e873110e61d9c42688770c06013c46686bb18564ac441a404f8002014c02a90930fbe1cc43b3887700a21c74439884d0f16015c0278835033601ca027c00101b2014c02a90930fbe1cc43b3887704ce014438e8873109a013c3d487e100de194c5929499115213fc461845f00f2083c33886510b0a167c18e85c880f301bc00090930fbe2c9445486530fc2526427f88c308be1ea445a87e50e3217648c1831d21ba222a037c001000a235484987df0e3a03bc090884c80d70a1c9c8406780ae01447cd404f829e12c2016d093000100468498c2f18610006016800100220b4c033805300a220340be804f107215dc39d86ff185604ec42384ff0a12211442f883e809f0044000802d101a05f4169806700a60144151804f108e2fd4970883f092a210428480d508ae11d4380813a809f0004016880d002230ac38387a520062102016c01105a6014402a802d096e081a016c02d002205f4407805100aa0f92016c01105a60004033802d00a6014402a866f10e6093c1ae873f05ee0b5c151825f1c760a749448bfa802300b4000881f00a20154008806b005a000440f804f1052195c033805700a20154151824f022a34ac75c8ea70e2e04c48f982db0d724514411406b805a013c41486570002207c27b8114809f00b4027882f0002207c168805100aa21cc1ae873f26ee202a027c02d0002207c033805100aa1ae42618ff500230f944104001809e00440298057000222ec03586fd0f123034457406b809e0004008806f117613fc169805300a204ec0be88148003019c35c806f0022014c02b805500d61f143e187350e9e01e4000808709fe0b4c8f640878022014c02b8055117e0b4c3b38e7310da13dc285949d111d0006008806f00ce1ae403587c30e9e01e439387c50e0e1c8401684b1010e00047b0888e810f01bc03587c30e9e1bbc029805709fe138431582d30c7501ae008805700aa01ac647807980a6015c039c8c3181a22d2035c05700aa1e240358c8f0022230c46a82d309fe0a02035c7930e6a1e2403386b90022014c02a860100d6230c169876709fe21dc8a285171152195c31d406b80ce015c02a85fd00d501be016805700aa01bc3c78721191e20d2037c011005a20b40298057181a20aa027c011005a014c02b804f105a1df4084878f10421c84033802d15ba20c46188834809f0b4c027406b8eb2083a027c5050022019c029805700aa30ac0c086fd0e0a1e243a0877d009e2b7445f8e731185013e04382f8804f195434d4011802200b402b8055004e013c41a84a900d5013e029805700aa30ac38186fd0e4241b464780da804f004402b8055004e323c3e287c30e421c1c39a8727009e0004035c02d00a601543b38822809f015c02a8c8f0f8a1cd4033802d0962) (q (ReplayFast.packedGroup 6 0x1954037810680bf083428b8059032e131c35c8ff500de017c78d890720c5083602c8197098e1ae47fa865500de08ac083d3db0f961884962860b155d017e32a842a80b3017c0058bb90caa27cc0cb806f00b229540dc8b0f16a6041ca0d8a2f27123d9c16d81e527e22be2083c05f00162ee432a89f300de4b94083405980be004402f800b177219544f9806f02fa083439e87bf100615dca4f8ab115f2097c5df905f0bde15ac27b89d525ca0164517420d8e264a1c7e441f9854a45d20cbc0bb22e9060680793a706f248fa080d49104e902ee0cd81f8801702ec48980bb0386017c03781810016443ca4485e3145e2de458886572135002e05d81c32112060432282730336002c3ac82a4801701bc02f80bb0302065c0cd808b0016180419b820d056227bc5d7810112f50cde0cd85eb19bd0ac605d800b0c020834306866300de16a49c093bb13660404490419783360ac20c0c0bb00be01bc11581810116066c0cb82b196f22a443ac8a2316e9065e32b806f0d5a200405d81970eb20ac45a79189150d0ac632b893c832f017c03789f328c62d4a0c0c18100be275c1588b78830302ec887822b00be01bc32b86ad10024a342f189f30ad62e5c9148ddb257d02ee02f806f017606044648a5513e601cc5178b790cae51ec2b593211e1e2d4c58781b728160cd47ef4181817601bc2f1815103024c840cb81310a720cdc32b8f8719450cde19b947b04a10cde356880128f62ebc8148bba830302ec0a8822b00de0cdc4e58b3326d2060219bc0bb02a201bc19b89d70cae4b1491b89b2866f054415880530e8606060a882b10cae178c39b92c505fe060449082a323aa25da158d23716ca49c454894b52702077c4218b748457341c599850b13ad02ee05d819b0116017c1158a5525da49cc5a9422b8176093c0cd808b00de08ac15882dd05b626cc5078a8714e2018ca31808381062f9a158c2f727021cfc3679427169d08ae04585dd048a1124a458edc817702ec27b89468177093c0cd805f01760ac411582a518b90ac62ff824f05620cdc51c9381069246345284337a0764e046388c5d0bba1a1c9428b748563066c16e82db141e29c415486e6817717fc0cd805f0cae08ac15890c505ba26cc50780bb041a2aa2158c65724ca526c4cf422b94aa4bb481d405f80de437c158805f04560a2c990833684570ac44fa89db28360a2a02fc2b100be08ac06c909303361fa41a18743055a506c9b742b18456196c1588ad112c219da158c06f21bd017e06c819b06960484115867300de437c27b805f15a226ec22084c1067a01641a641d3a80a06dc85c906280bf01bc3b840598336110430180590ce2097c26089051c22402419e81d30c8e017c158434d8bce0e8a1a5d0930fd21d0c3f38755045619cc1a5810923d614943b4900315cd0d2e4de89eb192223d21a1d4151332506c9d6422b8456424c32d8b2321261fa43a189f10e6e25f2115c22b06834ef45db422b85161ecc339806f21be0cdc990888504550cde9de934a865f4cbc004812680df0b4c03789f3277a27c2037c2d300de0a8c4d98319816e27c2037c06f05a627b48a98fab036e1dec4f8406fa2a601bc16989f080df4ef418c806f0eb20b4c4f9406f85a60c649de826113de27cc56e806f13650c6616982d1133d096612c9124861b0694a02430980e6066a182cb3f03350c0e1c1830a85eb182c5c642ef8c162c2a0b1c07b0c06110465883b102c641dc88b830c85b30b2ca2f408b811645d215ec66505c63f6215ccbd91bb90ade17f8743004d0a7634a8f5903ed022e154808a852f00bc006428b83360362045c19b01b2022a143c60b0f7e200c94593a88037146400d844100b10a0627f86ac831f066c0ff824f28b2063c0ff824f0bda066c16e8ec714ae0baa137c3cb04a209b6a1d8f2284a309448558aed024e2a8c05b8ba684a31cfc36786210c162e9a126c2a30336178475e42458d720aa41aa42439e42153c73842258b1e0bea111c33b0f59024e0498fc6837b182c5bb4093837a35f2004c5910ce20024a02819b27d2177c95c802f0d3e097c2d388850406389c0498097112a04142a18ee4843f4c840cd40cba74e4a7c2d84009801216443388673280a066c12f8121037e3c3c2ef80bd099230246e1824d19421ee425c853900463d2c06587571c3a07a49f0400980120b5c2c886710336177c05e828b2446174a004c6710336002434f8a7280130484a02819b017a4c8478781bf04be16443388009043e481c3dc421f84be19cc11590df043e383a004c25f1daa066c9908f0f037e1644338851b27ce2f7406780c70f72466c0049194843f4e4461f404184ce1fdc8b080210f7100060008040842b0004370420f80021b02104c00109e1081e00090b683fb000436c40098bbe164400440bd95ea16442ef80bd07160e0c2ef868f03fa081c99092751df20e1c77d85cd06d20dac338937f1de60f14019889f20922fcc14d420783fa177c2c886710ba646d4103837f2826094475e42078bbe3bec2c885d3264249d41c185df1df24c842c894130b563bcc26c86a3078a17c41aa8b6283fb07f42c894050bbe02f605e937083fb177c017838b1df9022e597874d01162b340f0c2cb0d91012e80a804a83ab19543d541b18ce24dc40ea85d083374e9ca01418787d205b606f82ad06dd) (ReplayFast.packedGroup 6 0x4340618aad27020b6c53882610c1a4a3c55740c385ba00ec061800b229e049452887f510de2d3c045842f088e2eea092d14f0341030e0868065041a2aaa032c10d018601945388261155e182c8518a26821b48dc01d40c3807648dc03282cb05b6216c557407185a223ac17b40658186019401d82dd04f616740058605053a0bac1278c611eb20974038860b14a501c632a81b920764a6c81581e700e1030e03280c3016e294a061c6550076019400580c305ba0a849db8fad207606f4291873b026248343d4903d0115030e0838240810b148435c80c280cb019401d800b010a146c0864085824a0214045825d0c162ddc2058bb0810b019416e938104ba181c3058bbb010a2d440058a1b0f4e3d5c87f8c16824b00ec005810b0301043635c810d0187030c7258f90821b02dc5a840658076002c086850700ca06f412e406587861674481810b0646022c15484c300c90436092800b009e0432092c25d021a0ca40de410d85ba4e0412e860b1776181c086808b007619b42f093f3010a167c3d487cb29ae2ec2042c03b0cda17849f985850c6e02140e590ff0659043616e866720ce10bca13893f20421f2c3e687d50c22183c3d4875d0e261d0c18f83d507be001417e83af02ae028c85e82068217131414484630e3d041e20982a8818b15144868a43021a042c25188c0818701ec301920d08820ec2038c1f7262100ee01d8071024200ec1a080c3277a00ea061c0c300e200ec06c90930fca1b3c3ef88c516a20a2c12f860916ee535c2e58bb0818700ec32d807101b2424c3f487430fca1b3c3ef902d0f52002c29087d100f6097c9978cbf1776188431290ab0c0e10a457b92f71962306c7468fb107ee49e2038c03b00e202760db940480e300ec84987e90e861f9436787df0e3a002c095809d03ee151432d807105160dd49948625277a183c5db8a5312fa446482782d1030604ca038c071013b00ec84987e90e864ef48558af680e300ec19780d880df47c4108406185c205ea02cc66705c6528415e91810d660314141403b80b2002c038803b00c24bbc87282410072130405d406180e2295401d8af9059a01bc5dc81b900b22d4c32a80271f4e40c439283cf041500ee038806f00b22ee452a81b916a619548f7895125de00ec61e82d7243a0f4c39d403b813a2de4130827700e2295403791ad0076336c030409d80de2ee40388a55037201645a986550a0e47bc4a8407180e23dd40db806f177201645a980c3001601c428f9289002e0a2405d407180de01640058071020e04945bc89030dae2e5c3e0809c824b2be402c8b5300de2ee428381098caa519a083d40300e301645a9806f177206dc03880c396f243941948011172e173c2d24071838206ec57c88c90016147c4818f53172e3f2c24a8071013b2ac457c88c90596027482881f8813b01640378bb90caa2ecc977812480e3002c02c806f17721954464819b005a42fc5d992ef26be2f82037c0591192002c03781c3214a2de4872865700be519c57c405f838635dc832860104c23eac02f910f0cc207c49a18a3b027501be0388a5500de2be45df81e70c160b3402c8b53013a43942fb85f923b21f2c9be409d94aa01bc57c8bbf03ce002c8528309036e3dbc94d4071977e182c52a806f15f20b3432b862916f206741848ab080df2efc305806f23de4cc43328b9680df0b5c5df860b14aa01645a991ef25da099c16181e506122de487286570bf247641e38b3480c301645a9808b085e066c976933680b301645dc8061067e2efc30586210f923d5c9c9819b156101865df800b00b22ee49bc87f514aa17fc290806f0c9a164c2ca859124b6229c2b5806115f252040f3888880df002c02c8bb9177e1fd452a85ff0b6201bc04e8c3900e22be40f38af90122027483b8253207d01c60378059177217fc2d881b7177e182c00587f514aa07dc21e91ef0f3251f4310406f80b22ee42ff85b1036e2efc305800b0fea2954290806f03ee01c48f786210f961f2438e8f57041608149c9806103ca2ac41fd8fe924da324a037cbbf0c16002c02c8bb90fea295457c806f03262ac2037caf9033601645dc85ff0b6206dc5df800b0fea29549908ca90ad5017e0cd855e80b3016402f8af880b30164816800b177e36dc51f8a5480b3016407e8af880b31f2c005805900f606ca02cc06f00b21a8c005852122522efa037c42906a62efa02fc00b0366002c51f8bbe80b3002c30f931f1771002e02f8059032e030c00585e1108604240c8824f1cbd002e005805f0456041c0378aad14a206865148bba80df017c0cb806f271a18341a1829a820f293c5da86691555030e02f8059001627b44cf83191366093c9c6824d13dd017e02c819700be104c08380590186065c421806f0342042409882b6834301640cb80c3108604c4083822b0caa01bc96289b281870164115810700be065c03782730c1a0a6c151920d0342030a151d14f22150a6e9ed91c884e7041c115865500be01640cb806f13de2ab416e916d258a4a0c291920d13ed08ae91b8058820f01640cb800b00de27b408382a304be19bca4981bb045616d4421830501ba27d424a89791cfa4912115cbb527020b5c16d829b1c522bca02fc059032e002c02f89ed246e041e5558107041b453c5da41078b6a0374a5a8b9080bf016491b805f015e))))) (q (q (q (ReplayFast.packedGroup 6 0x3744fc93b113bd06f6289835700464584652917a82c719cc00780d921261f7c1458061010200dc3f4874321f606f467f8162837b43ec85489c0835f1f7c87d93da82c7259ca4f8ae28103097c301852100f632fc04080a702c647f40118fb50451029e660801700450206301833904be32fc0408fb50b71020603d8521029a29a49b3904b224101861458037001e424c3ef87a90c0616743fb90db003606dc85c881910f232444674013882a002a007d0930fca1b3c31090930fd21d0c3f286cf0e2a029c156854501020f0c1458375001e004c33993b90ed21894308860f030610e403081ca82db4f2c00540a780261dc41458375001e004c41d865b2126404c80f90df0fd2183c308874305ee0bfc2aa80a7042a149436d90d70101055628f8a65264e09da040c08101b206bc84987e90e861f9436787150fbe097c1458375001e004c0b681bd0c42189490e90ad080a029c21c823702aa072e3b6800503f906f68548a1682db1ea400780130ca61824356816d150218920d7c00f0b3a02ae1458085a1b206f2040c08100260a2c04284c1280a06dc05590930fbe1ea432985a5063a0fb409bc281001502ae329801321261f843ef87a9010a0a2c01b9405036e003c2d280ab03960b6c4dc4085810a424c3f48743001e004c09b90a9132904de2529092810b424c3f487430fbe04dc84987e90e86003c042850902db42ac50c4085a1261f8406e4081801e004c2ce852502da429a007c01321be003c0fb8131035e424c3ef87a9280a316c799400f852e0204042800e835f00dc145408588be145c06c86950b3a50140db80850ce2424c3ef87a90516049c79690dc801f02042ce800f061a4fc2055c31d064a4f2c04591cf0015020604090930fd21d0c05581af0a12267432f8b23134d06be4cd8737121102ae00990de8103424c3f487430fbe1c7490e82d7173230f2009c01301b2424c3ef825f0f5209dc0db90b9143d004e88d80130ce600341688532802716741458037035e424c3ef87a904b21b5c7bc851f1eca004c01981c88027004c00e80ab03ee02020d7c65b05161674260800f03ce06bc33b400f85161304482800f039250120f3c28b0b3a004c33b87df0f522b0ca0291ad27e2383a0e5d22f0d9906f6260815683431a8434f869524961bc40a4419d8df62eaa0c9c2d7276a514207ec0fd174a002c5e886d50c16405a0c3c037024906061688950827721d4335412583363b8a086c19b014103f607e8a01021a049409d80fd1402061c39d8b25170e117c6618181032651840cd419394ae0a948d683eb03f6218c727418188be51840c0418781fa280416982fe8277061c16b8c3d027646ea0c3c0fd1afe2f1450082d305f21ce47ab907481fb236c07e812502df145408d8fb7081a373c4e381ef02de14d46238a251c3d03f60c3851501fa2c1408d8fb704c2326c13b41878a2a236c092811b1f6e09840c38c9b050a157a092cb0524260494855418780f647f43018dcf1f6e33040cd8e210ded042e65f8fc481fb042c5e28a6101fa2f141668b5d09fa141c0058b871f7e13044c68ba50e56066c55f41058982117c28d8257020903f628d8a61059a061c0bc80fd0e621ab43168a2d2299061e1539213024a47aa0bdd1670015055e0af86c30e3e00e41918f3f1a15054e22c8501053d04ee08d8a0105a60b045e881e50c16241c9478abf0ad619c409d873b0e6e263209dd02d19fe508c5c385851c4d04965e887391eae205c3328ba4821b05f44c6410b85222e92082c5150dd20512049c7f704ce1a540498ed481bb1954a4c40db83763ce2061cac505c62c2a03bd02d0f5216240a9913c80b729fc14540559086094201bc413006e0364a0d80c3006e1ebc53f851d067a12142318455090e125402a8037088a04ac06d80dd001614e4082805b0fe601dc03d8cd70dae069406c810b021a2a9c55f8a7b142a195416686bc821b04345d28aef1496195416688de821b13e407194a725f611cc24989171ae2378c43d8405086e2f52085c525157236fc5cf410581b24d7a06dc0dd01b6041419e8cb90a3a46e492d807b03ed041601b87ae81b7506c01b80d90187037429c803726be0a941f481911cc900de06d803717c6237201bd237021a3f2406d84410322042c082843b067a147401b8487090a12541c2839b0c96030c0d894748217036c19e851d117a4a54085410d94fe041406d8441067a147491b86d7090a1aec9f68647296e1fec1f787f282170cf464f839b2229041619e851d0c064e7469c40db81b6037619e85c881b70cf428e80db067a44441fa91b90759036e04890350b8103166ca8de0818719cc2e491a10a72061c0828e88810b4b2c3dd40658c9e036a01dc0251cc1002e01d8065021a030c2da80c51556021442180dd00162dcc5c8926f1cfa125c8458978801700ec06180851086019408680c51556002c0858e7d276e293a042c00b05560194062810d155602145278fad0e7e1b3c045933f175902160458065021a031455582dd0cce00ec0058125010a2d345db842f23d104ce33686b90d15049603280c5021a2aac16e8667175a10d48f48bb6818b00ec061812500162a0c09982dd0cce04c43ac813b018a293209dc2dd02624edc9328f868267043401d80c3024a2aa43ac8a0f152204c432b933d1241049642182448187) (ReplayFast.packedGroup 6 0x140334011800a00420fac00503e90c3600283e8860b001426b42f9800a1dba171c0050ad50b5600293fa859b001496e42c1800a51d215fc00507cd0af600289d4856f00149e742b1800a3c92156c0050dd90aae0029362854f001478542a3800a4d5a14fc005145d0a7600286c681cb0014072429b800a2c4214bc0051edd0a4e00288ac851700148784283800a485a140c005184d09ee00292e684e70014624426b800a227a134c005097d09660028b6e84af00145534253800a2bba126c005173d09160028b3c846f00145464235800a28d2115c005169108a60028b62842b00145ac4211800a26a2106c005140d082e0028b8c840f00145624205800a2f2a0fec00511c907e60028baa83cf001454d41d3800a29020e5c00514b506f60028a668377001455c41a7800a2c2a0c1c00515ad05c60028a2082db001453d4137800a2b92091c00510fd04860028a14820b00144e140dd800a292a06cc00513d102be00289b6815700144f0409d800a0c7419480fd0386443c8fd8d7700f9020600281b3263e03f203bc0050c16299a030c2bf248d0176349845f1c4e46a470981190209016e4b5800a8063117c005400f8d2a099c3284009881a002a002c009000a00c42ff805d21be04c402d800e80bb001401885ff0242424c3f286cf001201840fb8e1b143e27149174031806213dc86f800500c2016c002800900ba048484987e70eaa01840fb85151c3648bc2568d9f0015018600281212235017627b812121261f7c329852122361ab2018c00502420a2c84987df0ce60024329803100ba00dc09886bb228a383c356405d8062001409080090ce61aec35491450d26383c05790de80630014a02812100ba00c40f4814c80bb0014a02828b067e0372017c4c11f7d00260028121000a00bca0281b700ba036400490930fca1b3c312932f277a1f7c38e865b16be0f4458b405d800a4ef406c932f0012298a017c28b05aa0012007d3bd1e650016007800500c20a2c040807700ba001401b94051d3202740178560813b003c01b89cf21bd00be017805d00ee0014a0293ed013a148ca0c817102463d949668659235a19d461e87dd05ae3ff204ec05d00ee00dca028e990102424c3ef809d259a312c1dd80a78122010a04ec653026d020602e8005001e3ab203bc05d000a003c756802f25a2003c03b8509277a2e1203bc00f00c34ef44ff405d800a424c3ef93bd00ba003c4ff8b850eee003c54e405da77a001402e828b0a2e003c46b84c1280a38940dd904080bb003c4ff8bc321261f9c3aa800f005e2e8c29493c2800b0174145837521261f9438a80050fd21d0c36787e1001e194c9de86250c42297c4c584050c2242ac16890ad243a157410a806103060b5c36d840d02da10e202ec05d0c06425c14580d904be32fc290807b0c06424c3f487430fca1b3c31290ab0852018460d8331014d017684987e90e86017413590ab00c1017606c825f001e002c03b90c121261f747ab808100ba149c8be80608103003c51e40778516146c03b80170512003c59b800b01b2424c12f8faf277a2e8a03bc28b21261f840078653010a2cdc2f782cb00c3003c9de8b0280bb1f840078faf25922d0c1d38ba2809f084c13b400fa1261f7c3d4804f280a06dc85c87e100ba01dc22f800b08c611843278061001e194c65f81a721f64f2a027c04f036e0202027d09300ba003c3ef87a9009e1692040c5bd00ef03647fc805d21261f7c3d4828b00ee50140db85a5063a43740c885a10b1616342c28c4106ea097c3ee877f1eae09ec85085c909063914350800b092a194433882931dd609445c98e49265608d48f140778a3e428436b406180c2003c04e807701b250148769093036e1f7c5b387a90b4242e42c291b703a6226c338825f197e514a03bc0d904be018404e859d00ba424c05587dd1eae1f7c3d4809d00c2020403b41278b92002a04ed0930fbe1ea4093809d2171049e06c90930fbe1ea41338061001e00bc093940513a606dc16991b70b421e5c338858520b232fc0dd92b6824f01845a3865f01b2099c851805d001e013c8274077968e2d5c8438ad480bb036484987df0f5201749dc8077013a168203bc07700c2424c3ef800f0b122b5444d8267164a274c093826b00163ebc5a3412782de292203bd0930fbe1ea43398a2b1661017602e806100ee2b3c84987e90e864f7402e806100ee0b6c56740778cb6424c3f08267050e2cea02ec12700ba003c3fb807702de002a03bc05d09fa099c84987e50d9e1f7c03b92da80bb017484987e50d9e1f7c165807715c5017612f8127001e32fc03090930fd21d0c3ef902d0f521f8432993cb0d5a002c58a81bd227a42e41e481b7184206a402e81e5244a09a461241bda1522b8a093c06121261f7c3d48653280a06dc85c81271cc61ab2093cc4521261f7c3d49405036e16842c28c4121721f840078653038206ec0938671256e002c9e582d313bd06be30183f9283a0fca0b1c67100810186030828b001e0cc4a03800f01b2424c3ef87a904be0a2c01b80610102500c0b18131039606ba0b1c3310c060376a2590348103428c85c4061a77a0364030828b006e097c00790930fba3d5c3f086730102036c0b181cb037a002c06e89df09f63ebc4f340dd89fe03720e5d0930fc20a2c01b8131001e19cc35d8fdb0016)) (q (ReplayFast.packedGroup 6 0x492031c17100c6060a00ec01d0511004e0ab801283fb128c29482dd13b107e6251934c83e300c40ab848083c713e427e8214837b0dd4134408b86ee022a0ddc37b011506be1af808a835b133423441a7899a0ef2005c4d50015064e269800a830f109c005417f8a6a002a0bac4e50015047e08f800a8237046c005416f88ca002a0b1c5150015055e288800a8273143c005412b8d26002a08ecf2b02ad0216039808481cb13f458c40a38146039202fc7b300bd00b686c802c8233130448240a586ee0292039c15100e5039e2a98f2681cb03dc07340a5814a0922057c6490359028618d9322813b0e9c29787f881274e9416d86270c660aca033c19b052d0106a118c8d102d00be814800080370104033850b0456024c15e801b09ee00bc008823702ea038c152817d05ba37e41788dd280cf010415e801b01261a6406c8011005e02bc3958067020900be017819a80cf010400d82bd012600bc0924041803600dc92f401b8002006c07e80e5013a1644033829f0d32028481c81190a12241c90c80af05ae0b6c33880410209046634c89072432079c16b81630515028600d80fd01ca02749908067014214240e9819b0542079a050c01b01fa039404e932100ce08440cd82a1015d006e000877b0372006c108850903a5006e07280930c06000427b860b003618842208d9b0f95006e000860b0b12006c1d291cb0be9006e0728093053e180c000877b036e13dc05091450036119420a8569201e464a00dc11d0c0645142ce801b0d2606bc2b18981260207bc3a48fe903f50286045859d238606bc2148941064e04dc0f0825880cf019c28482f4813b024c2ff82010bd60a6c30a80bb1e01024e000860b04e604c401b819b061a14c40dd8505015d01c60f18cc70e2101a691e823680bb12549d18068804f0464005400183f201c40009169034d0006000809d0a22009c02e860103fa451404986ba80e30b34038800103fa0174013809391220492038c001013a07f402e8027059a224404986930c02069c16d81c300e202841a7822324c5024e000809d00ba07e400880930a46221c0d382ab0e5604aa049c05d004e1fd4114809d03fa000440986bb1122022c21781f90cca3f0417191692042024a04ec05d004e00040fe800b013a22440fc808b0cca14bc0b787f5045210bc7e082e30272017c155416f8002009c02e82a722aa04e60058001004e07e4297805d22da45a4049c2070126069a04ec05d00020814141809d041a43bc095409d840a009c02e87f5045205bc0fc405d800204e41148037011607e402e800b0a5e117400884a72116027202ec001004e05fc0fc8139045201ec01b808b0c0603f40fe845f22ca2fdc92886bb22560c7420382e3289a19c4824805c82ff000409c8229006e027400080fd0caa08340bf81a703f20b3c00582a70e5600420bfc0010272061c114416f8002147c01381fd02de0a240168017030a0a640d3416f8a06022c0cd849f085a081c16e88a48273000401381f901fa07f409c820d12060c740a7820508620a449cc841d034d053e2e5925e8273142c061c1d50021009e013820d029e08a40de81390185009e0a78229037a0b440b782f70e7e1b3c01394270115009e01380fd00e60002013c16f037a0b4417b873f0d9e1cec3a1814f045200049ef8027040a13f40059427005e022a0b7c14f045206f4168800105ae0b6c16e81a7040e099c9e982c3001607940b780fd0caa00347b48495096505be16e8207061200020a7c001006e030e0cd8125049e0a940619494827300040398d7501f904ae1848206813b066c103407183364e0488782e28003082c000820d164a1cec153814f05fd016614d9386800b1cdc00840018002082c32b8005037a01c4103809d034e519c280825b05ba0b4409582f70e761cf439c87310e5a3d5c02c8010813b01c41038667000a06f4168800100161454105811b013a141c1148081036603f451185a922da0b8c30385232642322426991e70c820ffca1a409d80e2081c16e8005037a49941054071800a06f4000800b0416195c0389467034e4d648634071800a06f4000800b0416141c1148285034e0b6c16882f70e723d5c8fc82e303364c8403880fc800b00040058515041600140d382ab05b6027428382290fea01ec17b80fd0e761ea43988a1b0c6e291415a409d841600140ce81a6800b000400581fd02dd0006105865703fa133427d8001040a0a0c008818502fe0ab48bc82d9041a1e740d387770f1607dc02f919d082203f41948228800300040de82d1041613ec32b86ad0c761cec3c490ab034e02740fc400184160c7c0d3800109f6195c130820705ba526c106851b0abe001408182c9268235ca000c31f034e082c27d865700020834153869b0e0e04e416b8787029f05f40084139841a46ec0818011060a04e204ec52f03264972000c19b06ea07f428d91a700be005c07e8011029e0b5c17082df237630f408981ef03e2264401182290602027454c87810f961884312860d086600040fc849d23c5053e0fe805f01fa004428d8017234e066c9c082e3029e008c9ae81f904521994297849d254e200435a431f841613ec0cec65728cd0016002819c85eb001417a40fd800a03f2061c00501850c26002830885df0014177418f800a063a039c00500e50c66002913480cf) (ReplayFast.packedGroup 6 0x1a40c140818016005c14582f52431013e60286cf0f2a0002005c2d1000e000430580930016013c029c1370a0e060a027c007012a099c151866526620b5c162811b009e13f4122400b812a029c005402f8c164d92005c09500020b44003860b012607fc00586050d461a7c01781370306066c12f865700a6004459a874328f64cf421490ad05c614940bc86711daa0e3c89d84e927cd002e1688007001600043058093026e060c32b850726c9001e00380950336000404082e305361854070824f058231cc04f83a523a103863fa8a3f01f90206000819b01024c8407e8a3f00020a7407082f900ee4862003c0950336020400082ef0c421f2c8168007264203f42b38a3f02e1001e00082e32702448c16b83a5000e027c07e8a3f0581027e2ff94b91b0d0206040800a812b039404f816d00020bbc04a40e98c160002072c0e5040e078412b40e58596241c00040d9830a0932031c69b0e4a1ab439d81b9215644644a880628183066c09040bd831651da054c52f04a1010692b8d6106dd000e24c80fd00021624001860b017a099c05480c10cca18843e587c9205a3d5c02040c185a6036205ec0010756126407e858904c2295c14381b723a502a632a8003003636742f9409f801e0492027c01705a2003400584fb0cae00042ff86ad0c762004377809f014e013a04fc4590cae2c9c081809e814f003c0cd409f874e039496b8c8e80d70a6c00082e304c24a3a030c2612506322c77a405f9e2a071c53b4059852609aa017c02f00be016428d81630d4e002c28f85210306149409b865700c2054a017c2db00be01640b1851f0a4213dc034802f0c4e45ac35a4069833a0912017c4f720d218c4017405f80b2146c0b186a70016147c27b85270a4a077c16d86571ef90166353800b0a36016429081630596060c921800080b30b2c292402f9eee0002007c0030016020400681f700be000435382610f664e6c054824f00b201ac007811b2376331416b82e5051e313c034809f02fe064c1d2927521ce176c0174069831644b2007c00d0016000c3d980a9049e016403982612736020435380692376331496f828f189e00840d6800e80d3029c006807305021ecc130939b022e313c081800b000602a412780810d2a069c04e80691daa19c42ef81b1062e06b2034c00105c6185414d82251dce3b5c2678068814f0034130939b014d02a613080030abe026ea04935a80b302f402c4061895e0042005c01705a202a4005809b00c213ec32b801704c2157c0db89508153099c05482c505ae002c04d806109f6195c81d80168153002c04d806109f6195c0068017018202a40cd83350b6206dc0c040c1822e099c3d98a93001902a608b82670f6600347bd82768137147c3d9800d04c24e6c80c90a506120cec0df80c0801b000c00681f680bf0624089912c801b0034001809a801b000c00686050015003607e8003001a125400080170caa1ecc02f82d104c206e44a884fb048a0564120811902be09dc115871f054a068c18e86650a5e190461f904705ae1b4202fc4fd01fa195402f801681031a8c0018080802f005c000409d84c23aac5ef40178006098400b82350c1606cc94780fd05c64c840924017813a005c28d826101524d040a340a98006027409082dd0206046c27e80a8813b000c133800101d2046c04e80dc81d3000c98a40a98df60372030c00b00c20b8c30686210f923d5c914852f04b1018609280170a36000c0e9800b0f6602a412284fd00c21d4ca6a90431ef502a60019321013706cc07e406181fa03a402fc1b90301002e08d87b30006002c325864d0c7e3cba005c01700be1a540b186a90016064c0c3856d0c9e052416282c9015217a2005c0170d2a058c3548061001615b40a34061802e017c0b180030c9e05bc164877325be0eec0f985e51f9a311c07e814906c216c202fc69502c6000c04d817f0016064c32783a50836107c16288d300024b7c16b83f7005f4b0c171401783ee000e00080170006018416b811b0226017c07e802f1fda44841d58177074e182c40b902f035105de05b8236805f017c07e858900060b5c00b81170236040c01787b30402082c140860b05f608ac29786b680d308ac305819e8007017c07e8261058600040f285890006508a027c60b00d1005e8dd8177009e0b5c017851b04c2469c00b88d319d24e041714177805e0624173802f0a36052413082c90426157a027c64f005e0b24027851b029500be6eb802f02c6046c35d9145237600bc0b1811b0d2a0b5c0bb8217057605249a08169040647940c9420380020e9496182e30ce24544706417785ae00040b1811b0592193c321864d04ce061c00583a524ea05dc3c292c3048e176c171402f80f6080c000802f042a0274126402f8002017c07e85890caa490c115845d0cca00bc400902d0fb24a74a114203841a045c081805f0d2a1aeca598261043a2f6c14482770d8a09ec2f682031dc9087602f80fd042a0afc0ef84590f1a0002106c5270206083426f8000841b13e429381031bae08ac017909128a1082e144819a82ef0b2416381770439064e08d81630325081647d9283130501ee3d982610c06148403d91a71d1a330492982050876110c50e820b013e3e3411e91208417044ca3791391b91081629085ba840301ec2908603002e469c660802321d2))) (q (q (ReplayFast.packedGroup 6 0xbaa006c00d0037006c00e91b31d6d006e01681970002007400d85e11de1006e00e801b009e3bbc9b3802f270200e64c1852904a100462978010805b023c016402f803a00ea016c2eb206a3eaa013c2510a522ad200ec00f000200741a38196803b065c9448f992512006ca3586cb09460004944801d0bc229dc13c91c104ea193c324864304ca009c0e080010bc23ecc1c680430c3a1baa013c2792512214c74c8ff0803b4a246d586cb04f209d413280f11bfa03dc0f48e66803700040cb86b9098e0402006c65d2069002e00192f30901001e251849d03bd000e00086a5000e1a2432086910a3e000c28b819102ae19b432c84f7049e02ec0a8800d1cbe3bac306800a801b0644128800d00a2037c72f400d83220032008c52712d9002e27b836f01be195429782d121f1001e00086a5000e3fd43f740078fae001c04690352211001e3eb800b0906000428f801122e2001c28e815117fa1f5c28b81910d4a11f427b83631fea44248e088e7036e100a008c8690fae120c327846308c2042a005c8690016193c23184610216147c003838d073e14745fe87d70a2e0644127826280171f5c24140078176000400386a50d4e1a3431f80ca800f000435280bb08f5000e48986a70006120c28e80070016031c14680c9001e03cc06d8099011a4114656807e801f48dc000400b80021a9494f847d0a2e055c36281910a3a13dc353831d17fa404402183030fae3ed41bc808f0c3a3a2c0db92370cba002c137400d86de397a005c0c5019a01e44c3940f1f4e095409a86e2800f000428e84830d4a002c5fe901106f209c491b80068017000423e82a8800f00040ab85170d8a120c0c886a1061e19fc06689231306184c4c24005923602dc4ac4003806a120a000c00b0002244c005800100e60c241278125054a019ca4a400180060014006829d0002011c003802701fa1954005808503c609ec01c863b092a01743bf91e304990016002800380fa002c86c8003008e001c481839702390006000800f000b0ac407e865500361a6c3a1804b000a0842007c00100220074016800f039629f406e400f8002011c008801d005a0b6c006829d01fa195481d800f00a500b60058047001a001c042401d801a0a74023800700160214129800701fa19542928069005e07e2000c04701fa000c00082cb012a0ada000c003001600c4023800700c6006c02c91f1005a00740378fcf00ca00047fb805b05110006000860b05b600440138f130b02432c0ca8e6903c20362032c381024d014e1718007004e03f432a80531286449c10a83cd258d0076005801d008d00b60058031008e006c00380590256009c07e806921ba01bc18e802d25d60b8c2c38400805b0a5c175802c80c7018c08480fc80c7018c001800b0062011ca30852480c7000c00380fd0caa018c0c1825305de1ff2031c2db002203f432a8bd68097001c07e80630101011e092819b05d617b4033806a800f012c0328003000e002c01b8067008e17b40868ef080970194001800b006e012a032c00b006e02ec2f68c68805b002c28f82a503ea2382013c08300ee002c0168093013e002c03b90d9001a147c07e80db1206019418e80a7006e1b5c04282891e7e06dc16581112676009c00081e30259029e03b800d00ce01dc006819b1b15027e04180770016436400680fd02e202540a7800b21b2036c03284cb0e3d02560058903063a436406d80650a3e00dc36b808505123cfc0c181b70632044499d8103004e3714000402d801601dc86c800d01fa0b8c04a825302e206bc48185cb005a00dc18e85250632128c0348185228e156a04ad4c705c5020e03b800d01fa02541718083140a094a04ac00b00ee07fc049c2410176003e006800b006e1b5c22993ed0ce2003a041c00b00ee03f400682d103fe161c0d780370dae02140db93ed001e19047f7831d0b461e843d8946500d101de03b807d80060adc07e865500361a6c3a1807d2156041203ec0fd0036030a03bc07d00ee020c031c2b1003603f4049865500c5024e00d80fd0caa0b6c0dc89510209020e03e82b101fa195411a821125b21d0c00240778562006c07e865500ee020600d938880fb006c07e807d0562020404180010b124262041c0fd0caa01de06e866500ee41ba040c00b006e0204045807d0562006c07e86551f4a020c07e85a5036e063a040c07d0101020e16e80c081030ac400d80fd0caa40c203ec07d001600dc2f640478336192465f804680fb000c005803703360a5c175806b81763bc2034c5250a06060a029c2e30456093428184311965004e0188012801f002c0398037001e1b5c1448f4d04e20552027c0991fc500be29284310305005e24e8fd1192d002e00b802f0002002c00d82450c16013c00181d3220e0a8407e81e7043e01aa017c001002e182c027800303a6002c05583c305aa006c1278083005d013e00580ab05a6006c09b828b12e6519a00bc00b0036195c00b804f056e0414356873b0009013e000800b0c16006c32b80030562426a00bc6570016006ca33400b800e02540058017009e0a74165825f197e04dc0c1812300a60b8c30686210f961ea4816948f01fa419430081c327b2000403e81d1036a4d82029c19b221e03f400082ef235e510a027c00b002e001c027805305b603a490c404f8016005c0038081009e) (ReplayFast.packedGroup 6 0x206040916e81434444a55407580024d9c03a823103ad01d6000842501da00045ec819126ce4c2430c8081015e174c06888b3282e052a022c00117b24d9c0c88081008a003c3d9849b04c2469c9a080eb022e3b42022c00d005a00045ec81910102003c0788069018202840228cbf1f2d0116006819126ce020432782711626011486687ff00e901160078045060d028632480a108d9030660d942528b50286050924c815700b4000936717b2065c0078591010218641c480ab20360e049ba404586d2065a016c00f010202540479367005a036c0eb87ff0322517406080f117b21a7435186190baa02bc2e98cbf062e09dc0e780ef027e2c32016c081012a023c01681910d4a12040628045006e403a060c08f03221a94637402d810202543b0808f0322517406093671faa003c078813102f203a40168111141500b6168802d152a0b7462f878681d3020404a808f0212003c098817901d24d9c7ea82d101e22f640c88107095e0444480410785a2042c5048ec281d3195c98140c18d4a1a7435180810182164408387531ef603a49f341098102025404793671faa003c0788bd9032204c40bc81df0cae0434084811185ba3b1a086ce1b021702c450e4109a4422842062c0c509024e5c09f8044820f01e410c407580ea0882082c24b1f0a2792080c2c50036040c26e40fd88ae457c8bc405fa22e093c82d814300bd03ee3538a688043076c0ee8021047503ce001816681e319745f440e9819e3f5a073c03927022772049c0930019039601c89dc813f0e341c5809e81c3000c1b987b708c211fa000c1330001037e3ac800081bb23e400040d988fa0002065c295000103265638000808b011400040c785d20002062c5b30001030ea5d80008183503400040bf9cde000205dd3f3000102e64218000815b4cd400040aba45a0002053d2270001028e2778000813f3e740004099898e000204ac6890001024e3418000811f1ae400040898d020002042c67d00010206336800080ff1314000407d8bc2000203cc5e3000101ae343800080d31a1400040678986000202fd45b029a1aa403a80ac80ab0154000405d807226ba027c03911e100d62948f98803b00d4032801d009e019c63e8db100ba01a402f8f0480d31f5c78c405f88de017a02ec05d00d1017e00783a1123a0b2c073404f832e0194007804f00fa017a027c001032e007400785450262003498986cb009e1a1c1c58f99100e181c0358c3b0baa152453b406b801e065c0278f990fde0e2c36585451d9a37bc6d0848f01ee3b6c15c8e58809f000400786cb2222065c2a28dbb01aa0abca56847d009e149c35781631e8a12ac0a6404f8002003c0cb91110a8a1b2c6dd80d5055e52b423e8a770cc615643cf879b0eca3d5c3588f41001e29dc7cc804f08ae12440ee81c480cf003c1d4401d80023dd40418065187a003c13081730e9a15140f49035012200746ec8e6b1c8e09f4a548e8300fe019c1cc891d0a82363200ec0011eea40d4048808f010630f4007826102e61d342a2800d00d601fc343838b0a8200747a3406ba06a024411682610a8a153c2a08eda80cf37640358e7e806b003c0cb803500ce020402f8f7505d5017e03c805f1e3101e6000800f001a01e4041c00f09350206033800f00f901e6175807880fb000400690350cba01e678a86871e31019e0008197001e003416b806704e201e403e8173187a01fc26384510002131c006868703d20e2c81a808f0122056c00e8e171d0203dc6de407f845e3b6203ec001032e019c0068271001e51ac98986cb098e32646dd80d5055e3d6408785ae80f30004007901d2382210ca35406780020b5c0078067035630f4a35884300ef07740ed808f0d7d019e00082d7001e017c7a184c71eea51aa02fc001001e003434385e11db20e34059911f1eea017a01ac035032e003c03382eb00ee01e402e840f262501e617586cb1b6202fc03c870f1e0901e6237905d0dba06f203bc2eb00d6022436583a11cd636c48888d3f0146122c8b44067892a3dac035806680df08bc0fd40679eea40d47ba8261001e023c7ae822f00cd01ae07c80fb1b11019e007865d01223b0402d8450806b065c0338f6b032e019c032800f01da3e5c7008d6f006a4c4c2378e0a80cf1254007806704c23dd40b9822d1bdd019e000911100ca003c033806928d616bc737857b1f023d64a36812f055d01a60128e6a80cf000488886cb074238047358db11a8e33bc0a2913f11ee210c4744065801e0bac031c65d206a3dd202ec05d10e2380202ec0f91b61016e0008e6f0af6027409c40138002055c018847f066611f40ec83130025016600084c5032d014e00081070019012e001830b0629011e699816b17bd010e00086b9098a000c0a880370f6645142e58604807300e4007804303be52d40ef852902620b4c48e80072489010e000800f05a6010c00680bb123a210c0be8a9705fe1cfc3678c7a8087000416e800d0176210c021915712c9010e000800d007202ec263884305ba1ae4169817d01c619e42bb87290a4614bc39e81390e5a02e42be827f02d205940e691bb15c100ee00086010d72003405d81c3098e0bb201cc2d3001e00be547890716d900b69ed87e2804f198c3328250803b18642ea85490072009c12880e31c31006e08d82c4801b3fe400d800d1f56)) (q (ReplayFast.packedGroup 6 0x7a47ba8a7722221c3c69b93751d963a5c7478a7508e20c84028832904121b4c036402f801e0bac32e80f10f4600bc7ba4031805a003c03b4025801e009401882eb006e003c8888c03029a0514a3581630206061426e8f98806300a400b801b01ae003c13080831eea05cc0bd802f222240d401991a1029a051404880b50cba0bcc01b835102c215940e481ff034e397c07b8ddf199e37bc6f6803f04650096014801700360354007803100ea00940b98e5f0052005c07b8df48063003c7ba802585d60abc0128e508053005c00d80d5001e41140948029006208b47ba8277055e099407a92fc8053093c3ff8855001a190c01482768063093c8229117222202cc1168cf10342017c0a2402fa22207a4601402b801e01ba00dc0030056077c0c2813100364a34007802f022a2a5405782d90c4229b43e58f750f5206dc3a8402f800600ac01781df030a003c16e82fd0e723d5c9d58163006202840bd82eb1ca100c60f58a68805f000c0ef8185001e064402e8e5f05ba04a4738402b8006006c0078001001a190c13b802900ba0b7407340298a3602f481a401b801e006c000800d0c864444014810f180500a6001922b00ba288c072401b8006093c007801703be061400d80890c8609dc3f781e91cb603e46e8401b800600a40ef8185049e065c0079111295a02543f7839d072e0e2c01581e91eea006a015c14d028a33ec72c8e531caa0bcc9f5802a8053000c0ef81850262093c01c819118524cf200dc0030262093c007931305d6450c62f8f7c8033099c0804017805e006413080170c2a006c16181ef005246cc77440298036003c00b860b0c1a2b0416e8db480370b5c01a802e802f0064017874d0172037c007801700362acc05b8bc28037006c0c28c1115422e8c16e948d2725006e0018028802f000c017874d017200b400b81df030a363a00bc0030caa0064017874d0172037c00782610262010c01d801700c2015c0188a8500f626c200bc0030262201c29488330eb6182c0578c4305ae005c00d92568077000c017874d0172003c1308173026200ec33290c30ef20a1c55b82dd01c637d40948e068087000c00384af00772e7405b8a9e805f065c007802f000200ec021849d00aa3e649c0404380060bac9898615244a3c8a01dc02f0032003431e80c700760264000800f05d63c74001821a806f0094738402f805e149400181df0cae04c4a33402f806e000c007802f14da07f456c402f8006003c1658a7d005d00de0c28c11000604c400782eb00323e640c2800f006e29bc9c0803104a2037c575403785960c44128802d1ce100d600780631b6900c60c284af0cce0b7446082fd017614ac296873b0e7a1ce421b87a90eee1bd43968f5708f211d407f923d06560c8431a863908b618442d08fbd0332083a014ca9503fa2da200cc24f1b49004e08d81630291002e02780038032000c05181968007065c00180430015000e01b8003005251a40094029805202d4808919f0895004e001803706e200d40098031020a3bac0d78ed28063000c01b83710062004c7418e7b0376022c74390271cf100de09e800380fe000a01ac0290a3e00d403f8480806b147c5aa403180161a5401886a70a3e055c5838048806300a43b0807f008e11fa014c0190026190402c8094802701ac001c003032e12042318019090e0ccc1a2803700e6002c8a287b31f8a1812005c00f001615140098059032e011c0af81908027065c005854500261b1403f81f08027065c03f800300160bac00980351cda00a4a1e8527006100d600980350015004e0cb800b05d6004c365819705d6002c03f80131f32128c0c28e84802701fc736807f00060064009402984863c72005c197001651ac014804500ce006402580950c820e4c86e404b801651ac014839f008900a6005946b00ce145c0cb8047090d002e0cb80190146002c010d38104a1002e00c800b032e01fc0018013890e12041c880ac8017002c00980670a2e00640cb8053019252c2009c00b05d6016401680f30026011c02583cb02b60132009c003005a11fc0188bd90d8a03841e5400b808a016400586c503e1002e00c81970146016400580530a4a0bac1e580130042038404b811d0a5e00a4a078e9e808b006428b80670b0500663528069090e065c1a280c300d2011c007800b018200dc03986a50126023c0f884810d8a193c13b81c9003201140fb811c808b093c02281051cbd030e0cb86a50d4601a484b80c3068a036c7e540c38d4a01a424340c18d4a01a42438383032d02ee0c284e718a102be05780830e9a098430686070c162b04016807d017224a455b85d5154a14a40c2836b0a823a22057c60d0c16065c55e865505d62b0453c802d00fa02e4a3382db05962adc73885552799011e1a28333008e06445898037280205a4077811c808f000c240864103e200dc04780bb072a032402340ab804e1ac2006c0cb0019029e0f6800c811302240064085810a003203ac271001901ae035800c80d301a400640498322011c06140398072266a016c02d00fa065a022c0490c3612242a6402d801e01140168573165a0e145ec93670102075c30c8599014d0116055817900020644022807509ee147c2908141001e03c48dd80af1c3648bc218801c815f4c0c32a86570c5a04544b1947302762da203ac00f00e9) (q (ReplayFast.packedGroup 5 0x440cb800b000201f4007800700120944403852901fa02ba004c197000201f4013800d001e0024003854500621834403914f030a1d143e981d514de2a1401489b08023065c000807d0a8a008c6338529002100360cb8007092a12bc24b800d002300d41284009801e002c0048039007a2aea004c00905ba07f401c80208013065c017803f00162622003c197005e007c0c2800704a2003c2a2860d0cc61d14004801318fe0042009d14f0005004688881630142004a004d14f0029001e0c2800f0a8a00c43328007002229f40fe88cb0c1a005400182d702ba002201cc197005f01f4000401b801e249ca43825c8033002c32b84fb0f5627f44e88697140500460038031004a00cc0c28a7d03fa232c008801b05ae0062016c00f003600b412e4023801600c44c1802f1312008ca33803900760e8201fc00b001e3e549c0403d8016003c9c08a7504c218349478abc803f003c011914f003d00ee02b903b040a255c03d8910806f00dc4c14039801e0b744934037801e453c4914035801e453c48f400b8016065a001c00300b9001e0018006803b000c00e400d801a0362019c00303bd00c60018130805f000c4b1402d80064892015c00d031900a6006861e804b000c07240238006259200fc0031239006e0018a96802f00342bc4015800629b2008c00315c100360498000801701e4000400598f63a54a474001802e003c00280830d960bac7638003001e020c00b86cb0742471400080dd0262258ca1b4005802e003c002800b0d9600ac7ba400b8006005c002800b12c6093c0078129222e44440cb91b301663ed41168239047e33c400a8277044e027c32194db04da003407d820480174a341274005802e003c00d80250e9a3dd40db802905ae46ec61e81e5005a001408f811727da002c0f79035012202d404e801f00020204228801100820e2c1c18d8d1d09007e012802905ae3dd413080052376047c00b802d003640d4048809d016a033c00f86950b363b94044805b0021001601280290036005c011864b0c7e0034002817b0d8a00ba002cf7505ae30f40d287b30d2a029c006802d1fce07940db82610036005c00790351fe2454402088ed007a0012011c0251eea00a416b8c3d005a3f9c8dd801b002e008c0bd8c03029a0bcc017c0111dc9008e0128f7500520b5c61e802d034a46ec3d982610d2a006c00b800f206a00cc0468091016a021c011942102de1944042808909c6016c0ba80cd08a100b67ba8261001e4a3404d402980ca3b1a012c017001e1b2c1758ec68037005c007806503d23dd43658ec6802f005c00d80d701aa034c0078029004a00b4018802f1d8e) (ReplayFast.packedGroup 3 0x32e00bc0058197000e00340018033006200240078001229e2acc0388a11000a50c4544400d8016001c0048003001a00c4007914f156607544da400d800e00da001c1970012003c04c8001073e004400684f70a32453c0018013007e001448d4013a29e00f40ea800f229e000c00289ac8023065c04c8001073e146c00b85230012183480b80aa8013001c0cb800f2222002400880990002004c1cf8399071a146c00e80bf00ca07a47ba8a771e1a35040528f068027065c0128011013200041cf800d0a3204e4054801900350046003800f156a2f1c12e400d805602c405f400984a200b424e801a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31055 : (runProg 6 (evenMask 217) (s31055,get4 s31055 0) p31055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h52 h54 h56 h63 h64 h68 h74 h76 h84 h90 h94 h96 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1081,Z5045,Z1081,Z1081⟩,⟨(R u7 Z1981 7),Z6200,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z7260,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z296,Z4471,Z296,Z296⟩,⟨(R Z1363 u28 28),(R Z5450 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6592,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z3107,Z7480,Z3107,Z3107⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4769 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1659,Z5570,Z1659,Z1659⟩,⟨(R u62 Z2360 62),Z6939,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3454,(R (R Z7768 u28 28) u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u32 Z774 32),(R Z4883 u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1846,Z5772,Z1846,Z1846⟩,⟨Z2505,(R Z7069 u74 74),Z2505,Z2505⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4063,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1123 u94 94),Z5233,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6288 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R Z7292 u52 52),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2900 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z334,(R Z4555 u107 107),Z334,Z334⟩,⟨Z1393,(R Z5475 u107 107),Z1393,Z1393⟩,⟨Z2248,(R Z6696 u52 52),Z2248,Z2248⟩,⟨(R u126 Z3198 126),(R Z7603 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z646,(R Z4805 u76 76),Z646,Z646⟩,⟨Z1720,(R Z5678 u107 107),Z1720,Z1720⟩,⟨(R u126 Z2394 126),Z6976,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R Z7794 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z830 1),Z4930,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u68 Z1864 68),(R Z5802 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R Z7123 u24 24) u74 74),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4219 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2067,Z6416,Z2067,Z2067⟩,⟨(R u121 Z2956 121),Z7383,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,(R Z5499 u117 117),Z1490,Z1490⟩,⟨Z2279,(R Z6897 u74 74),Z2279,Z2279⟩,⟨Z3319,(R Z7700 u24 24),Z3319,Z3319⟩⟩,⟨⟨Z682,(R (R Z4840 u76 76) u107 107),Z682,Z682⟩,⟨Z1751,(R Z5718 u107 107),Z1751,Z1751⟩,⟨(R (R Z2452 u107 107) u127 127),Z7005,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3618,Z7843,Z3618,Z3618⟩⟩,⟨⟨(R u90 Z907 90),(R Z4975 u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1923 u117 117),Z5838,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2646,(R Z7167 u74 74),Z2646,Z2646⟩,Z3806⟩⟩,⟨⟨⟨Z247,(R Z4355 u117 117),Z247,Z247⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5301,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2117 121),(R Z6500 u24 24),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R Z7444 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5546,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R Z2320 u61 61),Z6920,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3390,(R (R Z7728 u24 24) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R Z4861 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,Z5745,Z1787,Z1787⟩,⟨(R Z2480 u64 64),(R Z7029 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3665⟩,⟨⟨(R (R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28) u52 52),Z5019,(R (R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28) u52 52),(R (R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28) u52 52)⟩,⟨Z1951,Z6040,Z1951,Z1951⟩,⟨Z2700,(R Z7225 u52 52),Z2700,Z2700⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u54 54),Z5208,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u7 Z1992 7),Z6232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u56 Z2826 56),Z7266,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4495,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨Z2194,Z6636,Z2194,Z2194⟩,⟨(R Z3118 u122 122),(R Z7486 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z620,(R Z4774 u76 76),Z620,Z620⟩,⟨(R u1 Z1674 1),Z5579,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2367 62),Z6943,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,(R Z7774 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z788,(R Z4889 u76 76),Z788,Z788⟩,⟨Z1852,(R Z5779 u117 117),Z1852,Z1852⟩,⟨(R u57 Z2512 57),(R Z7077 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4083,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),(R Z5254 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,(R Z6305 u24 24),Z2030,Z2030⟩,⟨(R u57 Z2935 57),Z7300,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4575 u117 117),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1449,Z5481,Z1449,Z1449⟩,⟨Z2252,(R Z6884 u74 74),Z2252,Z2252⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7634 u24 24),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z651,(R (R Z4809 u76 76) u117 117),Z651,Z651⟩,⟨Z1729,(R Z5694 u117 117),Z1729,Z1729⟩,⟨(R u63 Z2407 63),Z6981,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3572,Z7808,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5809 u107 107),Z1888,Z1888⟩,⟨Z2602,(R (R Z7132 u28 28) u74 74),Z2602,Z2602⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z4231,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2077 u120 120),Z6440,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2960 121),Z7420,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),Z5525,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6902,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3323,(R Z7704 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4845 u76 76) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1755,(R Z5723 u107 107),Z1755,Z1755⟩,⟨Z2456,Z7016,Z2456,Z2456⟩,⟨Z3633,(R Z7848 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R Z913 u84 84),(R Z5003 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1929,Z5845,Z1929,Z1929⟩,⟨Z2655,Z7173,Z2655,Z2655⟩,Z3826⟩⟩,⟨⟨⟨Z270,Z4380,Z270,Z270⟩,⟨(R u121 Z1276 121),Z5419,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u107 107),(R Z6516 u24 24),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3033 57),Z7454,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z517,(R Z4736 u76 76),Z517,Z517⟩,⟨(R Z1600 u96 96),(R Z5552 u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2334,Z6924,Z2334,Z2334⟩,⟨Z3420,(R (R Z7732 u24 24) u52 52),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z739 71),(R Z4866 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,(R Z5755 u107 107),Z1794,Z1794⟩,⟨Z2488,Z7035,Z2488,Z2488⟩,Z3675⟩,⟨⟨Z1044,(R Z5027 u107 107),Z1044,Z1044⟩,⟨Z1960,(R Z6060 u24 24),Z1960,Z1960⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7240 u24 24),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,Z5215,Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6248,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7278,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4524,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,Z5465,Z1375,Z1375⟩,⟨Z2210,Z6656,Z2210,Z2210⟩,⟨(R Z3123 u122 122),Z7535,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z626,(R Z4779 u76 76),Z626,Z626⟩,⟨(R u65 Z1695 65),Z5665,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2380 126),Z6967,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3509,(R Z7780 u52 52),Z3509,Z3509⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4896 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1856,(R Z5790 u107 107),Z1856,Z1856⟩,⟨(R u121 Z2535 121),(R Z7086 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4099,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1145 7),Z5261,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z6328,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2940 57),Z7336,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4599 u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1461,Z5486,Z1461,Z1461⟩,⟨Z2256,(R Z6889 u74 74),Z2256,Z2256⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7661,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R Z4816 u76 76),Z657,Z657⟩,⟨Z1739,(R Z5708 u107 107),Z1739,Z1739⟩,⟨(R u63 Z2418 63),(R Z6986 u24 24),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3591,(R Z7813 u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z4957 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z5819 u117 117),Z1898,Z1898⟩,⟨(R Z2611 u122 122),(R Z7140 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4315,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5287,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z6464,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7435 u24 24),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z436 u74 74),Z4667,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5534,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2299,Z6909,Z2299,Z2299⟩,⟨Z3341,(R Z7715 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4851 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1759,(R Z5728 u117 117),Z1759,Z1759⟩,⟨Z2463,(R Z7020 u52 52),Z2463,Z2463⟩,Z3642⟩,⟨⟨Z954,Z5007,Z954,Z954⟩,⟨Z1939,(R Z5858 u117 117),Z1939,Z1939⟩,⟨Z2660,(R Z7191 u24 24),Z2660,Z2660⟩,Z3830⟩⟩,⟨⟨⟨Z288,Z4393,Z288,Z288⟩,⟨(R u90 Z1316 90),Z5423,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2154,(R (R Z6525 u24 24) u52 52),Z2154,Z2154⟩,⟨(R u121 Z3059 121),(R Z7459 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4741 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5559,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2344,Z6928,Z2344,Z2344⟩,⟨Z3427,(R (R Z7739 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4871 u76 76) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z5761,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2497,(R Z7050 u74 74),Z2497,Z2497⟩,Z3691⟩,⟨⟨Z1054,(R Z5032 u117 117),Z1054,Z1054⟩,⟨Z1969,Z6100,Z1969,Z1969⟩,⟨Z2735,(R Z7244 u24 24),Z2735,Z2735⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4036 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5225,Z1114,Z1114⟩,⟨(R u71 Z2013 71),Z6269,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7285 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4539 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,(R Z5469 u117 117),Z1388,Z1388⟩,⟨Z2244,Z6676,Z2244,Z2244⟩,⟨(R u62 Z3193 62),(R Z7592 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z632,(R Z4801 u76 76),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5673 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2388 126),(R Z6972 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z7789 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),Z4926,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1860 68),(R Z5796 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2548 121),(R (R Z7119 u24 24) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4195,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z6360 u24 24),Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z7342,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4615 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1472 u61 61),Z5492,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2260,(R Z6893 u74 74),Z2260,Z2260⟩,⟨(R u126 Z3302 126),(R (R Z7691 u24 24) u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z675,(R Z4821 u76 76),Z675,Z675⟩,⟨Z1744,Z5712,Z1744,Z1744⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6996 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3614,(R Z7828 u52 52),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z877 20),Z4968,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨(R Z2634 u52 52),(R (R Z7156 u52 52) u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4339,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5294 u117 117),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6484,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z7439 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R Z461 u26 26),Z4687,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u32 Z1554 32),(R Z5542 u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2313,Z6913,Z2313,Z2313⟩,⟨Z3382,(R Z7723 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4855 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z5736,Z1763,Z1763⟩,⟨(R Z2475 u64 64),Z7024,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3649⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5014,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1947 u54 54),Z5898,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2664,Z7197,Z2664,Z2664⟩,Z3835⟩⟩,⟨⟨⟨Z292,(R Z4408 u117 117),Z292,Z292⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5427 u117 117),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2162,Z6576,Z2162,Z2162⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7466 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z550,(R Z4745 u76 76),Z550,Z550⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5564,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u62 Z2351 62),Z6934,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,(R (R Z7757 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z758,(R Z4877 u76 76),Z758,Z758⟩,⟨Z1820,Z5766,Z1820,Z1820⟩,⟨Z2501,(R Z7060 u74 74),Z2501,Z2501⟩,Z3710⟩,⟨⟨(R Z1073 u117 117),(R Z5038 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1974,(R Z6157 u74 74),Z1974,Z1974⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7248 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1082,(R Z5047 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6208,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z7261,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z298,Z4475,Z298,Z298⟩,⟨(R Z1364 u28 28),Z5454,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6593 u52 52),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨Z3115,(R Z7481 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z599,(R Z4770 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5573 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2362 62),Z6940,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3455,Z7769,Z3455,Z3455⟩⟩,⟨⟨(R u32 Z775 32),(R Z4884 u76 76),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R u68 Z1848 68),Z5774,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2506,(R Z7073 u74 74),Z2506,Z2506⟩,Z3719⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4067,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1124 u94 94),(R Z5249 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6292,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),Z7294,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4567,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1424 90),(R Z5476 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2249,(R Z6701 u52 52),Z2249,Z2249⟩,⟨(R u126 Z3201 126),Z7623,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z647,(R Z4806 u76 76),Z647,Z647⟩,⟨Z1723,Z5681,Z1723,Z1723⟩,⟨Z2401,Z6977,Z2401,Z2401⟩,⟨Z3533,(R Z7796 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z840 65),Z4931,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1865,(R (R Z5803 u107 107) u117 117),Z1865,Z1865⟩,⟨(R Z2585 u54 54),(R (R Z7124 u24 24) u74 74),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4221,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z5277 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2069,Z6424,Z2069,Z2069⟩,⟨(R u121 Z2957 121),(R Z7390 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4635 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1495 u94 94),Z5501,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2280,(R Z6898 u74 74),Z2280,Z2280⟩,⟨Z3320,(R Z7701 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z687,(R Z4842 u76 76),Z687,Z687⟩,⟨Z1752,(R Z5719 u107 107),Z1752,Z1752⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7007 u52 52),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3619,(R Z7844 u52 52),Z3619,Z3619⟩⟩,⟨⟨(R u90 Z908 90),Z4977,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1924,(R Z5839 u117 117),Z1924,Z1924⟩,⟨Z2648,(R (R Z7168 u52 52) u74 74),Z2648,Z2648⟩,Z3808⟩⟩,⟨⟨⟨Z267,(R Z4356 u117 117),Z267,Z267⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5303 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2119 121),(R Z6504 u24 24),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7448 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z503,(R Z4715 u117 117),Z503,Z503⟩,⟨(R u63 Z1566 63),(R Z5547 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2321 u61 61),(R Z6921 u24 24),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3412,(R Z7729 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R Z4862 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z5748 u117 117),Z1788,Z1788⟩,⟨Z2482,Z7031,Z2482,Z2482⟩,Z3671⟩,⟨⟨(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52),(R Z5021 u107 107),(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52),(R (R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28) u52 52)⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨Z2706,Z7235,Z2706,Z2706⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3975 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5212,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u7 Z1993 7),Z6236,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7267,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4499 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,Z5458,Z1372,Z1372⟩,⟨Z2196,Z6644,Z2196,Z2196⟩,⟨(R Z3119 u122 122),(R Z7488 u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z621,(R (R Z4775 u76 76) u107 107),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5582 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2368 62),(R Z6944 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3471,Z7777,Z3471,Z3471⟩⟩,⟨⟨Z799,(R (R Z4890 u76 76) u117 117),Z799,Z799⟩,⟨(R u68 Z1853 68),Z5781,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2515 57),(R Z7078 u74 74),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4087 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5258,Z1129,Z1129⟩,⟨(R u56 Z2038 56),(R Z6308 u24 24),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2936 57),Z7302,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4583,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1450,Z5482,Z1450,Z1450⟩,⟨Z2253,(R Z6886 u74 74),Z2253,Z2253⟩,⟨(R u63 Z3229 63),(R Z7639 u24 24),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z652,(R Z4811 u76 76),Z652,Z652⟩,⟨Z1732,Z5696,Z1732,Z1732⟩,⟨(R u63 Z2409 63),(R (R Z6982 u24 24) u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3574,Z7809,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),Z4952,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,(R (R Z5812 u107 107) u117 117),Z1893,Z1893⟩,⟨(R Z2607 u122 122),(R (R (R Z7135 u28 28) u52 52) u74 74),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z4235,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1175 71),(R Z5283 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2078,Z6448,Z2078,Z2078⟩,⟨(R u121 Z2961 121),(R Z7421 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5526,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6904,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3326,(R (R Z7710 u24 24) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4847 u76 76),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1756,Z5725,Z1756,Z1756⟩,⟨Z2458,Z7017,Z2458,Z2458⟩,⟨Z3635,(R Z7849 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z917,Z5004,Z917,Z917⟩,⟨Z1931,(R Z5848 u117 117),Z1931,Z1931⟩,⟨Z2657,Z7176,Z2657,Z2657⟩,Z3827⟩⟩,⟨⟨⟨Z271,(R Z4387 u107 107),Z271,Z271⟩,⟨(R u121 Z1277 121),Z5420,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2138,(R Z6520 u24 24),Z2138,Z2138⟩,⟨(R u57 Z3034 57),Z7456,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R Z4737 u76 76),Z519,Z519⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5553 u107 107),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,⟨Z3422,(R Z7736 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4868 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z5756 u107 107),Z1797,Z1797⟩,⟨Z2489,(R Z7036 u52 52),Z2489,Z2489⟩,Z3677⟩,⟨⟨Z1047,Z5029,Z1047,Z1047⟩,⟨Z1962,Z6068,Z1962,Z1962⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7241 u24 24),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5218 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z6252 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2836 63),(R Z7281 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4527,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1376,Z5466,Z1376,Z1376⟩,⟨Z2212,Z6661,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7537 u52 52),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z628,(R (R Z4780 u76 76) u117 117),Z628,Z628⟩,⟨(R u65 Z1698 65),(R Z5668 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2382 126),Z6968,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3510,Z7781,Z3510,Z3510⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4899 u76 76) u117 117),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u68 Z1857 68),(R Z5791 u107 107),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2541 121),(R Z7098 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4103,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1146 7),(R Z5264 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2046 56),Z6337,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z2941 57),Z7337,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4603 u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1469 u61 61),Z5488,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2257,(R (R Z6890 u24 24) u74 74),Z2257,Z2257⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7674,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4817 u76 76) u107 107),Z663,Z663⟩,⟨Z1740,Z5709,Z1740,Z1740⟩,⟨Z2423,(R Z6987 u24 24),Z2423,Z2423⟩,⟨Z3594,Z7822,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),Z4958,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z5821,Z1899,Z1899⟩,⟨(R Z2612 u122 122),(R Z7141 u74 74),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4316,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5288 u117 117),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2082 u120 120),Z6468,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7436 u24 24),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z444,Z4675,Z444,Z444⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5535,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2304,Z6910,Z2304,Z2304⟩,⟨Z3372,(R (R Z7716 u24 24) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),(R Z4852 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1760,Z5730,Z1760,Z1760⟩,⟨Z2467,Z7021,Z2467,Z2467⟩,Z3644⟩,⟨⟨Z958,(R Z5008 u117 117),Z958,Z958⟩,⟨Z1942,(R Z5864 u117 117),Z1942,Z1942⟩,⟨Z2661,(R Z7192 u28 28),Z2661,Z2661⟩,Z3831⟩⟩,⟨⟨⟨Z289,Z4403,Z289,Z289⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5424,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2157,(R Z6532 u24 24),Z2157,Z2157⟩,⟨Z3071,Z7463,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z4742 u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1605 u127 127),Z5560,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2345,Z6929,Z2345,Z2345⟩,⟨Z3430,(R (R Z7746 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5762,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2498,(R Z7055 u74 74),Z2498,Z2498⟩,Z3696⟩,⟨⟨Z1060,Z5034,Z1060,Z1060⟩,⟨Z1971,(R Z6108 u74 74),Z1971,Z1971⟩,⟨Z2738,(R Z7245 u24 24),Z2738,Z2738⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4043 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,Z5227,Z1115,Z1115⟩,⟨(R u71 Z2016 71),Z6272,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7287,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4540 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2245,Z6680,Z2245,Z2245⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z7593 u28 28),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z635,(R Z4802 u76 76),Z635,Z635⟩,⟨(R u65 Z1704 65),(R Z5674 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2390 126),Z6973,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,Z7791,Z3527,Z3527⟩⟩,⟨⟨(R u1 Z817 1),Z4927,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R Z5797 u107 107),Z1861,Z1861⟩,⟨(R Z2556 u117 117),(R (R Z7120 u24 24) u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4197,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,Z6400,Z2057,Z2057⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7343 u24 24) u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4623,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1484,Z5494,Z1484,Z1484⟩,⟨Z2261,(R Z6894 u74 74),Z2261,Z2261⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z7692 u24 24) u28 28),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z676,(R (R Z4822 u76 76) u117 117),Z676,Z676⟩,⟨Z1746,(R Z5713 u117 117),Z1746,Z1746⟩,⟨(R Z2449 u107 107),Z7002,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z7833,Z3615,Z3615⟩⟩,⟨⟨(R u90 Z895 90),Z4969,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1920 u117 117),(R Z5828 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2635 u52 52),(R Z7163 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),Z5296,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z6492,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7440 u24 24),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z462,Z4688,Z462,Z462⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5543,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2316 u61 61),Z6914,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3384,(R Z7724 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),(R Z4857 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1764,Z5738,Z1764,Z1764⟩,⟨(R Z2477 u64 64),(R Z7025 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3651⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5015,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1948 u54 54),Z5906,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2665,(R Z7200 u52 52),Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨Z293,Z4413,Z293,Z293⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨Z2163,Z6580,Z2163,Z2163⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7472 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z553,(R Z4746 u76 76),Z553,Z553⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),Z5566,(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨(R u62 Z2354 62),(R Z6935 u24 24),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R (R Z7761 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u32 Z764 32),(R Z4878 u76 76),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1823,Z5768,Z1823,Z1823⟩,⟨Z2502,(R Z7061 u74 74),Z2502,Z2502⟩,Z3712⟩,⟨⟨(R Z1074 u117 117),Z5040,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1975,(R Z6168 u74 74),Z1975,Z1975⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7252 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5049,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u7 Z1987 7),Z6212,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7262,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4480 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1366 u28 28),(R Z5455 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6600,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨Z3116,Z7483,Z3116,Z3116⟩⟩,⟨⟨Z609,(R Z4772 u76 76),Z609,Z609⟩,⟨(R u1 Z1666 1),Z5575,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2364 62),Z6941,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z7771,Z3456,Z3456⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4885 u76 76) u117 117),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1849,(R Z5775 u117 117),Z1849,Z1849⟩,⟨Z2507,(R Z7074 u74 74),Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨Z35,Z4079,Z35,Z35⟩,⟨(R Z1126 u94 94),Z5250,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6300,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),Z7298,(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4571,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5477 u107 107) u117 117),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2250,Z6708,Z2250,Z2250⟩,⟨(R u126 Z3202 126),(R Z7625 u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z649,(R Z4807 u76 76),Z649,Z649⟩,⟨Z1724,(R Z5683 u117 117),Z1724,Z1724⟩,⟨Z2402,Z6978,Z2402,Z2402⟩,⟨Z3534,(R Z7801 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z5805 u107 107),Z1871,Z1871⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R (R Z7126 u24 24) u52 52) u74 74),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3764⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4223,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1171 71),(R Z5278 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,Z6428,Z2071,Z2071⟩,⟨(R u121 Z2958 121),(R Z7393 u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4636 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),(R Z5504 u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2282,(R (R Z6899 u52 52) u74 74),Z2282,Z2282⟩,⟨Z3321,(R Z7702 u24 24),Z3321,Z3321⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4843 u76 76),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1753,(R Z5720 u107 107),Z1753,Z1753⟩,⟨Z2454,Z7010,Z2454,Z2454⟩,⟨Z3620,Z7845,Z3620,Z3620⟩⟩,⟨⟨Z909,(R Z4998 u117 117),Z909,Z909⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨Z2649,(R (R Z7170 u52 52) u74 74),Z2649,Z2649⟩,Z3809⟩⟩,⟨⟨⟨Z268,Z4363,Z268,Z268⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5305,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2126 121),(R Z6508 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7450 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z514,(R Z4716 u117 117),Z514,Z514⟩,⟨Z1590,Z5549,Z1590,Z1590⟩,⟨Z2325,(R Z6922 u28 28),Z2325,Z2325⟩,⟨Z3415,(R (R Z7730 u24 24) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R Z4863 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,(R Z5753 u107 107),Z1790,Z1790⟩,⟨Z2486,(R Z7032 u52 52),Z2486,Z2486⟩,Z3672⟩,⟨⟨Z1023,(R Z5022 u107 107),Z1023,Z1023⟩,⟨Z1956,Z6056,Z1956,Z1956⟩,⟨(R Z2713 u120 120),(R (R Z7238 u24 24) u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3983 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R Z5213 u107 107),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6240,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7274,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4519 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1373,Z5462,Z1373,Z1373⟩,⟨Z2198,(R Z6648 u52 52),Z2198,Z2198⟩,⟨(R Z3120 u122 122),(R Z7518 u24 24),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z623,(R Z4776 u76 76),Z623,Z623⟩,⟨(R u65 Z1692 65),(R Z5663 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2370,Z6963,Z2370,Z2370⟩,⟨Z3500,Z7778,Z3500,Z3500⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4892 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u68 Z1854 68),(R Z5784 u117 117),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2516 57),(R Z7079 u74 74),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4091,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R Z5259 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z6316,Z2041,Z2041⟩,⟨(R u57 Z2937 57),Z7303,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4584,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1458,Z5483,Z1458,Z1458⟩,⟨Z2254,(R Z6887 u74 74),Z2254,Z2254⟩,⟨(R u63 Z3230 63),(R Z7647 u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z653,(R Z4814 u76 76),Z653,Z653⟩,⟨Z1734,(R Z5698 u117 117),Z1734,Z1734⟩,⟨(R u63 Z2411 63),(R Z6983 u24 24),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3575,(R Z7810 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),Z4955,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,Z5817,Z1894,Z1894⟩,⟨(R Z2608 u122 122),(R Z7137 u74 74),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4239 u117 117),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5285,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2079 u120 120),(R Z6452 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2962 121),Z7428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4659 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1509 62),Z5530,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,Z6905,Z2295,Z2295⟩,⟨Z3333,(R Z7713 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4849 u76 76),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1757,Z5726,Z1757,Z1757⟩,⟨Z2459,Z7018,Z2459,Z2459⟩,⟨Z3637,(R Z7851 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R u20 Z926 20),Z5005,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1935,(R Z5853 u117 117),Z1935,Z1935⟩,⟨Z2658,Z7179,Z2658,Z2658⟩,Z3828⟩⟩,⟨⟨⟨Z272,Z4391,Z272,Z272⟩,⟨(R u121 Z1279 121),Z5421,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,(R Z6521 u24 24),Z2147,Z2147⟩,⟨(R u121 Z3046 121),Z7457,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4739 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5554 u107 107),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨Z3424,(R Z7737 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4869 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5757 u107 107) u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2490,(R Z7044 u74 74),Z2490,Z2490⟩,Z3689⟩,⟨⟨Z1049,Z5030,Z1049,Z1049⟩,⟨Z1963,Z6080,Z1963,Z1963⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7242 u24 24),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4023 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5220,Z1109,Z1109⟩,⟨(R u71 Z2010 71),Z6260,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7283,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1377,Z5467,Z1377,Z1377⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7578 u24 24) u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z629,(R Z4782 u76 76),Z629,Z629⟩,⟨(R u65 Z1700 65),Z5670,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2384 126),(R Z6969 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7787,Z3512,Z3512⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4923,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1858,(R (R Z5792 u107 107) u117 117),Z1858,Z1858⟩,⟨(R u121 Z2542 121),(R (R Z7105 u52 52) u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3742⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4107 u117 117),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1148 7),Z5266,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),Z6340,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2945 57),Z7338,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z4607 u107 107) u117 117),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1470 u61 61),Z5489,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2258,(R (R Z6891 u28 28) u74 74),Z2258,Z2258⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7678,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z666,(R Z4819 u76 76),Z666,Z666⟩,⟨Z1741,Z5710,Z1741,Z1741⟩,⟨Z2429,(R Z6988 u24 24),Z2429,Z2429⟩,⟨Z3596,Z7823,Z3596,Z3596⟩⟩,⟨⟨Z859,Z4959,Z859,Z859⟩,⟨Z1902,Z5823,Z1902,Z1902⟩,⟨Z2613,(R (R Z7143 u52 52) u74 74),Z2613,Z2613⟩,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4328,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5290,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7437 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z453,(R Z4679 u117 117),Z453,Z453⟩,⟨(R u62 Z1520 62),(R Z5538 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2306,Z6911,Z2306,Z2306⟩,⟨Z3375,(R Z7719 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),(R Z4853 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1761,Z5732,Z1761,Z1761⟩,⟨Z2469,Z7022,Z2469,Z2469⟩,Z3645⟩,⟨⟨Z961,Z5010,Z961,Z961⟩,⟨(R Z1945 u54 54),Z5878,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2662,Z7193,Z2662,Z2662⟩,Z3832⟩⟩,⟨⟨⟨Z290,(R Z4405 u117 117),Z290,Z290⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5425,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2159,(R Z6533 u28 28),Z2159,Z2159⟩,⟨(R (R Z3092 u52 52) u64 64),Z7464,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z4743 u76 76),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u32 Z1609 32),Z5561,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2346,Z6931,Z2346,Z2346⟩,⟨Z3434,(R Z7750 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4874 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5763,Z1818,Z1818⟩,⟨Z2499,(R (R Z7057 u24 24) u74 74),Z2499,Z2499⟩,Z3707⟩,⟨⟨Z1070,Z5036,Z1070,Z1070⟩,⟨Z1972,(R Z6112 u74 74),Z1972,Z1972⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7246 u24 24) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4044 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,Z5228,Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6276,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7288 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4547,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,(R Z5473 u107 107),Z1390,Z1390⟩,⟨Z2246,Z6688,Z2246,Z2246⟩,⟨(R u126 Z3195 126),Z7601,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z641,(R Z4803 u76 76),Z641,Z641⟩,⟨Z1712,(R Z5675 u107 107),Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z6974,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,(R Z7792 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z823 1),(R Z4928 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1862 68),(R (R Z5798 u107 107) u117 117),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2560,(R (R Z7121 u24 24) u74 74),Z2560,Z2560⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2058,Z6404,Z2058,Z2058⟩,⟨(R u121 Z2954 121),(R Z7357 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4624,Z387,Z387⟩,⟨Z1485,(R Z5495 u117 117),Z1485,Z1485⟩,⟨Z2262,(R Z6895 u74 74),Z2262,Z2262⟩,⟨Z3317,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨Z677,(R Z4824 u76 76),Z677,Z677⟩,⟨Z1749,Z5715,Z1749,Z1749⟩,⟨(R (R Z2450 u107 107) u127 127),Z7003,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3616,Z7837,Z3616,Z3616⟩⟩,⟨⟨Z897,Z4971,Z897,Z897⟩,⟨(R Z1921 u117 117),Z5830,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2643,(R Z7164 u74 74),Z2643,Z2643⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4343,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1256 u26 26),Z5298,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u57 Z2095 57),(R (R Z6493 u24 24) u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z7441 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4695 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5544,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2318 u61 61),Z6916,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3385,(R (R Z7725 u24 24) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4859 u76 76) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R Z2478 u64 64),Z7026,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3661⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5016,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1949 u54 54),Z5930,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2694,(R Z7204 u24 24),Z2694,Z2694⟩,Z3858⟩⟩,⟨⟨⟨Z294,Z4415,Z294,Z294⟩,⟨Z1358,(R Z5445 u107 107),Z1358,Z1358⟩,⟨Z2164,Z6581,Z2164,Z2164⟩,⟨Z3104,(R Z7477 u52 52),Z3104,Z3104⟩⟩,⟨⟨Z559,(R (R Z4747 u76 76) u117 117),Z559,Z559⟩,⟨(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),Z5567,(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u24 24) u28 28) 32) u64 64)⟩,⟨(R u62 Z2356 62),Z6937,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3451,(R (R Z7764 u28 28) u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4879 u76 76) u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1829,Z5769,Z1829,Z1829⟩,⟨Z2503,(R Z7063 u74 74),Z2503,Z2503⟩,Z3713⟩,⟨⟨(R Z1075 u117 117),Z5042,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1976,Z6172,Z1976,Z1976⟩,⟨(R Z2745 u61 61),(R (R Z7255 u28 28) u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5052 u117 117),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u7 Z1990 7),Z6224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,(R Z7263 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),Z4491,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1369,Z5456,Z1369,Z1369⟩,⟨(R (R Z2188 u74 74) u122 122),Z6632,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨Z3117,(R Z7484 u52 52),Z3117,Z3117⟩⟩,⟨⟨Z615,(R Z4773 u76 76),Z615,Z615⟩,⟨(R u1 Z1672 1),(R Z5577 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2365 62),Z6942,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,Z7772,Z3458,Z3458⟩⟩,⟨⟨Z780,(R Z4887 u76 76),Z780,Z780⟩,⟨(R u68 Z1851 68),Z5777,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2509 57),(R Z7075 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4080,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u94 94),Z5251,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2024,Z6304,Z2024,Z2024⟩,⟨(R u57 Z2933 57),Z7299,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4573 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,(R Z5479 u107 107),Z1447,Z1447⟩,⟨Z2251,(R Z6712 u52 52),Z2251,Z2251⟩,⟨(R u126 Z3207 126),(R (R Z7633 u24 24) u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z650,(R Z4808 u76 76),Z650,Z650⟩,⟨Z1726,(R Z5689 u117 117),Z1726,Z1726⟩,⟨(R u63 Z2404 63),Z6979,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3559,Z7804,Z3559,Z3559⟩⟩,⟨⟨(R u65 Z845 65),(R Z4933 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5807 u107 107) u117 117),Z1879,Z1879⟩,⟨Z2596,(R (R Z7128 u28 28) u74 74),Z2596,Z2596⟩,Z3775⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4227,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u71 Z1172 71),(R Z5279 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,Z6432,Z2074,Z2074⟩,⟨(R u121 Z2959 121),Z7418,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1497 u94 94),(R Z5523 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2285,(R Z6900 u74 74),Z2285,Z2285⟩,⟨Z3322,(R (R Z7703 u24 24) u52 52),Z3322,Z3322⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4844 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1754,(R (R Z5721 u107 107) u117 117),Z1754,Z1754⟩,⟨Z2455,Z7012,Z2455,Z2455⟩,⟨Z3632,(R Z7846 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u90 Z910 90),Z5002,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1928,(R Z5843 u117 117),Z1928,Z1928⟩,⟨Z2652,(R (R Z7172 u52 52) u74 74),Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨Z269,Z4379,Z269,Z269⟩,⟨(R u121 Z1274 121),(R Z5308 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z6512 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7451 u28 28) u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z515,(R Z4734 u76 76),Z515,Z515⟩,⟨Z1591,(R Z5551 u107 107),Z1591,Z1591⟩,⟨Z2332,Z6923,Z2332,Z2332⟩,⟨Z3417,(R Z7731 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4864 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R Z5754 u107 107),Z1791,Z1791⟩,⟨Z2487,Z7033,Z2487,Z2487⟩,Z3674⟩,⟨⟨Z1032,(R (R Z5025 u107 107) u117 117),Z1032,Z1032⟩,⟨Z1957,(R Z6057 u24 24),Z1957,Z1957⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7239 u24 24),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3991 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z5214,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6244,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7276 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4523,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1374,(R Z5464 u107 107),Z1374,Z1374⟩,⟨Z2207,Z6652,Z2207,Z2207⟩,⟨(R Z3121 u122 122),(R (R Z7520 u24 24) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z625,(R Z4777 u76 76),Z625,Z625⟩,⟨(R u65 Z1694 65),Z5664,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2377 126),Z6965,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7779,Z3505,Z3505⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4894 u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1855,(R Z5789 u107 107),Z1855,Z1855⟩,⟨(R u57 Z2518 57),(R (R Z7080 u52 52) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4095,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1143 7),Z5260,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),Z6324,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z2939 57),Z7335,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4595 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1459,(R Z5484 u117 117),Z1459,Z1459⟩,⟨Z2255,(R Z6888 u74 74),Z2255,Z2255⟩,⟨(R u63 Z3231 63),(R (R Z7650 u28 28) u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z654,(R Z4815 u76 76),Z654,Z654⟩,⟨Z1736,(R Z5703 u117 117),Z1736,Z1736⟩,⟨(R u63 Z2413 63),(R Z6984 u24 24),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3589,Z7812,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),Z4956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,Z5818,Z1897,Z1897⟩,⟨(R Z2610 u122 122),(R Z7138 u74 74),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3782⟩⟩,⟨⟨⟨Z194,Z4247,Z194,Z194⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5286,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2080 u120 120),Z6460,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),(R (R Z7434 u24 24) u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4660 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1510 62),Z5532,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2297,(R Z6906 u24 24),Z2297,Z2297⟩,⟨Z3335,(R Z7714 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z705,(R (R Z4850 u76 76) u107 107),Z705,Z705⟩,⟨Z1758,Z5727,Z1758,Z1758⟩,⟨Z2461,Z7019,Z2461,Z2461⟩,Z3641⟩,⟨⟨Z943,Z5006,Z943,Z943⟩,⟨Z1937,Z5855,Z1937,Z1937⟩,⟨Z2659,Z7185,Z2659,Z2659⟩,Z3829⟩⟩,⟨⟨⟨Z287,Z4392,Z287,Z287⟩,⟨(R u121 Z1280 121),(R Z5422 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,(R Z6524 u24 24),Z2151,Z2151⟩,⟨(R u121 Z3048 121),Z7458,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4740 u76 76),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5557 u107 107),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2342,Z6927,Z2342,Z2342⟩,⟨Z3425,(R Z7738 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4870 u76 76) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5759 u107 107),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2495,(R Z7048 u74 74),Z2495,Z2495⟩,Z3690⟩,⟨⟨Z1051,Z5031,Z1051,Z1051⟩,⟨Z1966,Z6092,Z1966,Z1966⟩,⟨Z2731,(R Z7243 u24 24),Z2731,Z2731⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4031 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,Z5224,Z1112,Z1112⟩,⟨(R u71 Z2012 71),Z6268,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7284,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4535,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨Z2243,Z6672,Z2243,Z2243⟩,⟨(R u62 Z3190 62),(R (R Z7586 u24 24) u52 52),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z631,(R Z4799 u76 76),Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z5672 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2386 126),(R Z6971 u24 24),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,Z7788,Z3515,Z3515⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4925,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u68 Z1859 68),(R Z5794 u107 107),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2547 121),(R Z7112 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5268 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2050 56),Z6348,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u57 Z2946 57),Z7339,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4608 u107 107) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1471 u61 61),(R Z5490 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2259,(R Z6892 u74 74),Z2259,Z2259⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7688 u24 24) u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z667,(R Z4820 u76 76),Z667,Z667⟩,⟨Z1743,Z5711,Z1743,Z1743⟩,⟨Z2431,(R (R Z6990 u24 24) u52 52),Z2431,Z2431⟩,⟨Z3613,(R Z7825 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z864,Z4964,Z864,Z864⟩,⟨Z1908,(R Z5824 u117 117),Z1908,Z1908⟩,⟨Z2632,(R Z7155 u74 74),Z2632,Z2632⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4331,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5292,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u57 Z2086 57),Z6476,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7438 u24 24),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z455,(R Z4680 u117 117),Z455,Z455⟩,⟨Z1553,Z5540,Z1553,Z1553⟩,⟨Z2310,Z6912,Z2310,Z2310⟩,⟨Z3380,(R Z7722 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z714 7),(R Z4854 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1762,(R Z5734 u117 117),Z1762,Z1762⟩,⟨Z2472,Z7023,Z2472,Z2472⟩,Z3647⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5013,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1946,Z5890,Z1946,Z1946⟩,⟨Z2663,Z7195,Z2663,Z2663⟩,Z3833⟩⟩,⟨⟨⟨Z291,(R Z4407 u117 117),Z291,Z291⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5426,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2161,(R Z6549 u28 28),Z2161,Z2161⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7465,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z547,(R Z4744 u76 76),Z547,Z547⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R Z5562 u117 117),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨Z2348,Z6933,Z2348,Z2348⟩,⟨Z3439,(R (R Z7752 u28 28) u52 52),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z751 71),(R Z4876 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z5764 u117 117),Z1819,Z1819⟩,⟨Z2500,(R Z7059 u74 74),Z2500,Z2500⟩,Z3708⟩,⟨⟨(R Z1072 u117 117),Z5037,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1973,(R (R Z6128 u24 24) u74 74),Z1973,Z1973⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7247 u24 24),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5231 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6284,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7289,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4548,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1392,(R Z5474 u107 107),Z1392,Z1392⟩,⟨Z2247,Z6692,Z2247,Z2247⟩,⟨(R u126 Z3197 126),Z7602,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z644,(R (R Z4804 u76 76) u107 107),Z644,Z644⟩,⟨Z1715,(R (R Z5676 u107 107) u117 117),Z1715,Z1715⟩,⟨(R u126 Z2393 126),Z6975,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,Z7793,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z828 1),Z4929,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u68 Z1863 68),(R Z5800 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7122 u24 24) u74 74),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4215,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5273 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,(R Z6408 u24 24),Z2061,Z2061⟩,⟨(R u121 Z2955 121),Z7365,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4627,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,Z5497,Z1487,Z1487⟩,⟨Z2268,(R Z6896 u74 74),Z2268,Z2268⟩,⟨Z3318,(R (R Z7696 u24 24) u28 28),Z3318,Z3318⟩⟩,⟨⟨Z680,(R Z4839 u76 76),Z680,Z680⟩,⟨Z1750,(R Z5717 u107 107),Z1750,Z1750⟩,⟨(R Z2451 u127 127),Z7004,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3617,(R Z7838 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u90 Z899 90),Z4973,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1922 u117 117),(R Z5833 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2645,(R (R Z7165 u52 52) u74 74),Z2645,Z2645⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4351,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5299 u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2115 121),(R Z6497 u24 24),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R (R Z7442 u24 24) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4703,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z5545,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2319 u61 61),Z6919,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3386,(R Z7727 u24 24),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),(R Z4860 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R Z5743 u117 117),Z1773,Z1773⟩,⟨(R Z2479 u64 64),Z7027,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3663⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R Z5017 u117 117),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R Z1950 u54 54),(R Z6032 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2695,(R Z7216 u24 24),Z2695,Z2695⟩,Z3859⟩⟩,⟨⟨⟨Z295,Z4416,Z295,Z295⟩,⟨(R Z1362 u28 28),Z5446,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2183 u122 122),Z6584,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3106,Z7479,Z3106,Z3106⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4749 u76 76),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R Z5568 u117 117),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u24 24) u28 28) 32) u64 64)⟩,⟨(R u62 Z2358 62),Z6938,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3452,(R Z7765 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z771,(R Z4881 u76 76),Z771,Z771⟩,⟨Z1845,(R Z5770 u117 117),Z1845,Z1845⟩,⟨Z2504,(R Z7064 u74 74),Z2504,Z2504⟩,Z3716⟩,⟨⟨Z1076,(R Z5043 u117 117),Z1076,Z1076⟩,⟨Z1977,Z6188,Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z7258,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31055 ok31055)
