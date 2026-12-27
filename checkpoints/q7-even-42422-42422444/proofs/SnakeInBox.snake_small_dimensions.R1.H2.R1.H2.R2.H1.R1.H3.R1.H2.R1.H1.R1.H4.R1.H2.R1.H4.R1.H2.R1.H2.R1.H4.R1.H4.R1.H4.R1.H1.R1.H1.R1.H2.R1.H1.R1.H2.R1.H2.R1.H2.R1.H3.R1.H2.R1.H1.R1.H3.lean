import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s17321 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 792721503199559712) (lf 155653) (lf 155653)) (lf 90673421238059478307602444) (lf 1126021967331868826) (lf 136353670062164)) (node (node (lf 7526974222789667537028) (lf 138004682850378) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 9076653869361651925142) (lf 893035) (lf 136350985437228)) (node (node (lf 2214780937) (lf 101165404733460) (lf 2214780937) (lf 2214780937)) (lf 125908377182341) (lf 3227907) (lf 1117009269511323724)) (node (lf 6509830161) (lf 6375989319) (lf 3514795) (lf 1130517864806744072))) (node (node (node (lf 1597579) (lf 1130525563267301412) (lf 1597579) (lf 1597579)) (lf 3288719399) (lf 6510338139) (lf 16644137066)) (node (node (lf 1433759) (lf 6493929528659879837704) (lf 1433759) (lf 1433759)) (lf 1126004372998078618) (lf 958563) (lf 1035947773277192246)) (node (node (lf 87421711769747) (lf 7969741119849947774998) (lf 87421711769747) (lf 87421711769747)) (lf 110514274869385) (lf 3195163) (lf 1026943874570649684)) (node (lf 12013887651) (lf 123709085524113) (lf 3416479) (lf 1130514566540247052))) (node (node (node (lf 13221798021) (lf 1130517867088445482) (lf 13221798021) (lf 13221798021)) (lf 3288702993) (lf 12986944728738600517664) (lf 1026937273742688284)) (node (node (lf 14026940557) (lf 130854232850440) (lf 14026940557) (lf 14026940557)) (lf 12819308721) (lf 1126035161941164210) (lf 981886979388653626)) (node (node (lf 18143888187405) (lf 828755800259641370) (lf 18143888187405) (lf 18143888187405)) (lf 58829979607107) (lf 3244351) (lf 1008926170412744794)) (node (lf 1035927981061849222) (lf 102762974726248130400632852) (lf 837764092583575559) (lf 16846274580))) (node (node (node (lf 352267) (lf 16846274744) (lf 352267) (lf 352267)) (lf 12349489316) (lf 125909249589412) (lf 7822338316140471222316)) (node (node (lf 14161207443) (lf 999876089398591500) (lf 14161207443) (lf 14161207443)) (lf 1613893) (lf 893021) (lf 1008922878186094676)) (node (node (lf 6375596055) (lf 1071975470381858864) (lf 6375596055) (lf 6375596055)) (lf 114912724082829) (lf 3473749) (lf 138001997799494)) (node (lf 90068884532267569981440010) (lf 136904298930389) (lf 136351656763446) (lf 1130491477735243802)))) (node (node (node (node (lf 548899) (lf 1130507970812559392) (lf 548899) (lf 548899)) (lf 95119232770189) (lf 6510321755) (lf 9329000534)) (node (node (lf 81605370723245044590002182) (lf 138004682965080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1515703) (lf 892973) (lf 8264979114614571089974)) (node (node (lf 5972959253) (lf 792724797103849492) (lf 5972959253) (lf 5972959253)) (lf 8412670172896167501956) (lf 3178765) (lf 1117012568046256204)) (node (lf 10805813393) (lf 16040730831) (lf 3285391) (lf 137998104690700))) (node (node (node (lf 7158066364012550996100) (lf 1130507971215212582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 4228243495) (lf 105784551419033653416149022) (lf 1116987276057215004)) (node (node (lf 1187857) (lf 7010456377123196321800) (lf 1187857) (lf 1187857)) (lf 4094124061) (lf 679987) (lf 1008906379203444790)) (node (node (lf 120409073885339) (lf 855785094336987158) (lf 120409073885339) (lf 120409073885339)) (lf 119311039013061) (lf 3260715) (lf 136354744402004)) (node (lf 125905692565667) (lf 1008921229322158224) (lf 3359103) (lf 137998775795732))) (node (node (node (lf 581639) (lf 1130507971886301232) (lf 581639) (lf 581639)) (lf 97318457409680) (lf 123709622460577) (lf 1117012564825030684)) (node (node (lf 11879587985) (lf 693631310173995020) (lf 11879587985) (lf 11879587985)) (lf 12416589985) (lf 974903) (lf 8265123232001670463546)) (node (node (lf 10738704538) (lf 6494001599448057430048) (lf 10738704538) (lf 10738704538)) (lf 8043708269824413548682) (lf 3178821) (lf 136354878668890)) (node (lf 3288653833) (lf 14497259716) (lf 136350985674796) (lf 1130494776001740822))) (node (node (node (lf 1400971) (lf 1130517868430622782) (lf 1400971) (lf 1400971)) (lf 1499191) (lf 1108016365720846534) (lf 8265096202707324796972)) (node (node (lf 5704491029) (lf 6272586616372495335436) (lf 5704491029) (lf 5704491029)) (lf 125907571876035) (lf 2056429) (lf 13422641238)) (node (node (lf 12819112095) (lf 130856380727384) (lf 12819112095) (lf 12819112095)) (lf 130306155323533) (lf 3424599) (lf 137997836255240)) (node (lf 783720904639398026) (lf 136354476007636) (lf 981886982408585274) (lf 1130496975293464602)))) (node (node (node (node (lf 1335429) (lf 1130525562998865952) (lf 1335429) (lf 1335429)) (lf 130304007577741) (lf 6510321749) (lf 136354072715354)) (node (node (lf 1433745) (lf 720650709317615624) (lf 1433745) (lf 1433745)) (lf 34638710399019) (lf 15906480301) (lf 109963377459254)) (node (node (lf 1269787) (lf 972881979022753812) (lf 1269787) (lf 1269787)) (lf 1468220762757849094) (lf 3162383) (lf 136354744336460)) (node (lf 1008894837821505680) (lf 14966972615) (lf 3482023) (lf 1130493675819008012))) (node (node (node (lf 4630585349) (lf 1130525563401519142) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 1008928926708908190) (lf 8043618171436002656284)) (node (node (lf 2214731785) (lf 7969714090555602108424) (lf 2214731785) (lf 2214731785)) (lf 4228341807) (lf 2023635) (lf 7822338323837052616762)) (node (node (lf 8043492070650799079562) (lf 7305766419586253045782) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 972891882211819716) (lf 3408183) (lf 119853881704534)) (node (lf 125905692565637) (lf 6107603027) (lf 3506559) (lf 138000118136852))) (node (node (node (lf 1630343) (lf 1130517867491098672) (lf 1630343) (lf 1630343)) (lf 1466531) (lf 1153045214564843680) (lf 136354878160924)) (node (node (lf 1204243) (lf 792710503452540940) (lf 1204243) (lf 1204243)) (lf 140750240481440) (lf 16577781943) (lf 1026943872825819194)) (node (node (lf 1302559) (lf 130854233096230) (lf 1302559) (lf 1302559)) (lf 981897982089117834) (lf 3260743) (lf 136354878718048)) (node (lf 401445) (lf 52232641372183) (lf 954863185889493046) (lf 138001058545686))) (node (node (node (lf 80999653353768227677749252) (lf 1130514570298343492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 105015777091751) (lf 1108016365720617126) (lf 1008900880974135340)) (node (node (lf 819742003734659206) (lf 693636807732150292) (lf 819742003734659206) (lf 819742003734659206)) (lf 117111747322053) (lf 25636552798) (lf 136354475868256)) (node (node (lf 14966579355) (lf 8191327250706466537534) (lf 14966579355) (lf 14966579355)) (lf 1062962225558880396) (lf 3440987) (lf 1130493675550572552)) (node (lf 1417261) (lf 52233044189259) (lf 136351925231674) (lf 1130512368456482842)))) (node (node (node (node (lf 1335431) (lf 1130500274499485732) (lf 1335431) (lf 1335431)) (lf 1062944631225090188) (lf 6241820701) (lf 16644866183)) (node (node (lf 1695883) (lf 855758700151996424) (lf 1695883) (lf 1695883)) (lf 11584834534455804051482) (lf 16040706222) (lf 1117009268034928694)) (node (node (lf 85231410240267290920763402) (lf 6493974572352735019030) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 927851487757353094) (lf 3293455) (lf 8265123246295321624660)) (node (lf 11476967587) (lf 6510223437) (lf 3187075) (lf 1130500272888872972))) (node (node (node (lf 11074084997) (lf 1130507971483648042) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 122610177917086) (lf 8265060165114212745244)) (node (node (lf 5436219409) (lf 7969741112153366380552) (lf 5436219409) (lf 5436219409)) (lf 12819325087) (lf 2056371) (lf 8043735281518988918842)) (node (node (lf 1286173) (lf 8191327228716233981974) (lf 1286173) (lf 1286173)) (lf 972891882211803272) (lf 3440955) (lf 16644866134)) (node (lf 127005875298467) (lf 14295916691) (lf 109961632866332) (lf 138001997414420))) (node (node (node (lf 900799099506311300) (lf 138001461477438) (lf 900799099506311300) (lf 900799099506311300)) (lf 12282388627) (lf 15369789603) (lf 7527109346167288709164)) (node (node (lf 3422773267) (lf 891789696731086860) (lf 3422773267) (lf 3422773267)) (lf 5033746499) (lf 140754200232120) (lf 136354878406714)) (node (node (lf 2080595991) (lf 130854233129002) (lf 2080595991) (lf 2080595991)) (lf 44535388921869) (lf 3244369) (lf 16644882538)) (node (lf 58827831877675) (lf 5973401685) (lf 126456052113462) (lf 1130514567211335702))) (node (node (node (lf 95118293082253) (lf 1130525565549002822) (lf 95118293082253) (lf 95118293082253)) (lf 105015642841255) (lf 1630362445917470794) (lf 1035951071141036076)) (node (node (lf 819742003734659206) (lf 855766396733407252) (lf 819742003734659206) (lf 819742003734659206)) (lf 125907571875973) (lf 17249018081) (lf 8043735291414593568844)) (node (lf 8191210140627843104918) (lf 5436465223) (lf 3318163) (lf 138001058430984)) (node (lf 24741897609229) (lf 12765570287955625000986) (lf 16644636807) (lf 1130525562596212762))))) (node (node (node (node (node (lf 548869) (lf 1130500274231050272) (lf 548869) (lf 548869)) (lf 97318390292645) (lf 1126021967331803290) (lf 119855827861590)) (node (node (lf 7527046280383705464964) (lf 1130525566220091472) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 9076626847213796245654) (lf 7315742797) (lf 7527109351664846848054)) (node (node (lf 5972959255) (lf 792721498568917012) (lf 5972959255) (lf 5972959255)) (lf 8412670172896167502018) (lf 3252619) (lf 136353132757068)) (node (lf 10805829789) (lf 14027448523) (lf 3359083) (lf 1130522262853320712))) (node (node (node (lf 1335443) (lf 138004682539044) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 6510338135) (lf 7527046286976412385308)) (node (node (lf 1695903) (lf 828744803935240200) (lf 1695903) (lf 1695903)) (lf 1126004372998013082) (lf 974947) (lf 981884781439172662)) (node (node (lf 102815008792731) (lf 1071950179869212694) (lf 102815008792731) (lf 102815008792731)) (lf 119311039013063) (lf 3277083) (lf 1035951073825390676)) (node (lf 15235113123) (lf 1008921229322191048) (lf 3441021) (lf 1130517865075179532))) (node (node (node (lf 73735) (lf 1130522265135022122) (lf 73735) (lf 73735)) (lf 401453) (lf 123710025179345) (lf 1117009266290098204)) (node (node (lf 10805715081) (lf 7969849198544423469064) (lf 10805715081) (lf 10805715081)) (lf 12819308705) (lf 958549) (lf 1008908577555529786)) (node (node (lf 33537319477261) (lf 7010528444612839030810) (lf 33537319477261) (lf 33537319477261)) (lf 99739700883462732043010058) (lf 3277119) (lf 1117015867520712794)) (node (lf 3288653861) (lf 118761551708356) (lf 954857688331354156) (lf 1130488178931875862))) (node (node (node (lf 614411) (lf 1130511271360757822) (lf 614411) (lf 614411)) (lf 1507506) (lf 1062975421309026468) (lf 8043699245025388494892)) (node (node (lf 12013756563) (lf 130851279110156) (lf 12013756563) (lf 12013756563)) (lf 1459208065340948484) (lf 761917) (lf 136353670561876)) (node (node (lf 6375858207) (lf 972881985465417790) (lf 6375858207) (lf 6375858207)) (lf 112713566560397) (lf 3490133) (lf 138002668888144)) (node (lf 102816082665643) (lf 136903762026697) (lf 136351656796214) (lf 1130493676758532122)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130512368859136032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 130303739125925) (lf 6241869909) (lf 16644104278)) (node (node (lf 1187979) (lf 138004683014238) (lf 1187979) (lf 1187979)) (lf 16711622839) (lf 7315497005) (lf 1035930181090885686)) (node (node (lf 5972860937) (lf 972868784883023892) (lf 5972860937) (lf 5972860937)) (lf 1630279) (lf 3195149) (lf 1026943874033778764)) (node (lf 123705863938193) (lf 13893198023) (lf 3375473) (lf 1130488178260787212))) (node (node (node (lf 1089541) (lf 1130512369261789222) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 123710025195727) (lf 1035927980322766876)) (node (node (lf 1140957193) (lf 6125039683181291503624) (lf 1140957193) (lf 1140957193)) (lf 4094009373) (lf 13651122103079349665842) (lf 136354744156214)) (node (node (lf 120409073901723) (lf 972878684648833046) (lf 120409073901723) (lf 120409073901723)) (lf 114912455598217) (lf 3309867) (lf 136354878619732)) (node (lf 15369281699) (lf 1008921229187940496) (lf 3383707) (lf 137999044263956))) (node (node (node (lf 1122439) (lf 1130511270421233712) (lf 1122439) (lf 1122439)) (lf 3959873587) (lf 1153045214564909264) (lf 1026943870812553244)) (node (node (lf 14027071633) (lf 720652908340871180) (lf 14027071633) (lf 14027071633)) (lf 17248493729) (lf 7986667575) (lf 1035947773545627706)) (node (node (lf 87971467575436) (lf 1071950180540301344) (lf 87971467575436) (lf 87971467575436)) (lf 927853687049044106) (lf 3195205) (lf 136354072445018)) (node (lf 401447) (lf 52232775721031) (lf 136350985707564) (lf 1130496975025029142))) (node (node (node (lf 1663115) (lf 1130525565012131902) (lf 1663115) (lf 1663115)) (lf 34638307581975) (lf 1108016365720846502) (lf 1035944474071171116)) (node (node (lf 1237015) (lf 828747003226963980) (lf 1237015) (lf 1237015)) (lf 117111747289283) (lf 2105581) (lf 16644636758)) (node (node (lf 14966595743) (lf 7969885257028256448574) (lf 14966595743) (lf 14966595743)) (lf 130305886822541) (lf 3490135) (lf 1130485978969063432)) (node (lf 837765199746654346) (lf 136354006204616) (lf 981886982677020730) (lf 1130500273828397082)))) (node (node (node (node (lf 1597573) (lf 138004682506272) (lf 1597573) (lf 1597573)) (lf 130303739076749) (lf 6510321741) (lf 126458870685792)) (node (node (lf 1695889) (lf 747672307484491784) (lf 1695889) (lf 1695889)) (lf 34638576115755) (lf 130307430383788) (lf 136352865108022)) (node (node (lf 50031738724379) (lf 936859778536783892) (lf 50031738724379) (lf 50031738724379)) (lf 12027664488512300269574) (lf 3211535) (lf 136354878554188)) (node (lf 1335331) (lf 16040714439) (lf 3359091) (lf 1130494775330652172))) (node (node (node (lf 1409392645) (lf 138004682555430) (lf 1409392645) (lf 1409392645)) (lf 11745452199) (lf 123160269373598) (lf 1116994972638724124)) (node (node (lf 3288473609) (lf 6125057697579801018376) (lf 3288473609) (lf 3288473609)) (lf 11732412989545260630046) (lf 2023603) (lf 8043699252721969889338)) (node (node (lf 8043618172539944263818) (lf 7969849206241004863510) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 936859236700815496) (lf 3424567) (lf 136354072313942)) (node (lf 15369281669) (lf 6107619411) (lf 3539327) (lf 138000520839188))) (node (node (node (lf 139273) (lf 1130522265537675312) (lf 139273) (lf 139273)) (lf 1466515) (lf 1153045214162190496) (lf 136349911695388)) (node (node (lf 1543675923) (lf 101164465160204) (lf 1543675923) (lf 1543675923)) (lf 140749837828256) (lf 140754200477912) (lf 1035951072080560186)) (node (node (lf 2214846491) (lf 1071975469710770214) (lf 2214846491) (lf 2214846491)) (lf 1679437) (lf 3342663) (lf 136354475098208)) (node (lf 303113) (lf 103367511432038939215151126) (lf 100064886964278) (lf 855766400424722454))) (node (node (node (lf 81000833945388945089052676) (lf 138004682801220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105015777091735) (lf 9076870067985174806694) (lf 136350985273388)) (node (node (lf 86871553228934) (lf 720658405899026452) (lf 86871553228934) (lf 86871553228934)) (lf 125907840344261) (lf 25636552766) (lf 16644866248)) (node (lf 12819095703) (lf 1062963875027648652) (lf 3473755) (lf 1130494775062216712)) (node (lf 26941055131685) (lf 52232909905995) (lf 116561655423060) (lf 1130514567479771162)))) (node (node (node (node (lf 1597575) (lf 138001058660388) (lf 1597575) (lf 1597575)) (lf 1062946280693858444) (lf 6241755165) (lf 16644866187)) (node (node (lf 1302663) (lf 972852292208459784) (lf 1302663) (lf 1302663)) (lf 11584825526706189451290) (lf 131407076245678) (lf 981884780365398070)) (node (node (lf 85232590831888008332066826) (lf 828750302432985110) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1035941177349128326) (lf 3227927) (lf 1026940576035717204)) (node (lf 11476983971) (lf 12396644407632502292496) (lf 3219847) (lf 101164465954828))) (node (node (node (lf 13221568645) (lf 1130511270018580522) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 1843297) (lf 1117004868243521564)) (node (node (lf 9731940489) (lf 1071950178929688584) (lf 9731940489) (lf 9731940489)) (lf 12819292335) (lf 1859795) (lf 8265096210403906191418)) (node (node (lf 18143888236565) (lf 6272613645666841002010) (lf 18143888236565) (lf 18143888236565)) (lf 1663051) (lf 3473723) (lf 16644882518)) (node (lf 127005875364007) (lf 14698569875) (lf 85771235967004) (lf 138002265882644))) (node (node (node (lf 109960357789828) (lf 138001998348358) (lf 109960357789828) (lf 109960357789828)) (lf 12550824099) (lf 130307497435301) (lf 8043618180232095678508)) (node (node (lf 5570256915) (lf 909804095509004300) (lf 5570256915) (lf 5570256915)) (lf 13356277955) (lf 2056411) (lf 136351924961338)) (node (node (lf 4228112411) (lf 1071961176327831594) (lf 4228112411) (lf 4228112411)) (lf 42336231399437) (lf 3375445) (lf 137997837049864)) (node (lf 32438747488291) (lf 6510288983) (lf 126456052146230) (lf 1130517865746268182))) (node (node (node (lf 112710479126669) (lf 138004682817606) (lf 112710479126669) (lf 112710479126669)) (lf 105015642742935) (lf 1630362445917470762) (lf 1117015864433705004)) (node (node (lf 2214780949) (lf 909809593067159572) (lf 2214780949) (lf 2214780949)) (lf 125908377247941) (lf 2105593) (lf 8265096220299510841420)) (node (lf 1318945) (lf 6376005711) (lf 3375457) (lf 1130507969201946632)) (node (lf 26941055082509) (lf 12765561280206010400794) (lf 981896878281670732) (lf 138004682457114))))) (node (node (node (node (node (lf 286739) (lf 138001058627616) (lf 286739) (lf 286739)) (lf 97318390292621) (lf 1126020317460381850) (lf 15436144726)) (node (node (lf 7527046286980976582794) (lf 138004682899536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 9076653869361651826838) (lf 7315742765) (lf 837769592020877366)) (node (node (lf 5972877321) (lf 101165807435796) (lf 5972877321) (lf 5972877321)) (lf 7822338331541218279556) (lf 3449251) (lf 8265123241897275113548)) (node (lf 123705863954589) (lf 14027448519) (lf 3391851) (lf 1130525561388253192))) (node (node (node (lf 1597587) (lf 1130496976098770982) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 6376087639) (lf 774704903586414620)) (node (node (lf 1695919) (lf 7010438362724686807048) (lf 1695919) (lf 1695919)) (lf 1126002723126591642) (lf 974931) (lf 1117012566569861174)) (node (node (lf 102814874558611) (lf 7969786155846221561878) (lf 102814874558611) (lf 102814874558611)) (lf 114912455614601) (lf 3227943) (lf 1117015867118059604)) (node (lf 1351717) (lf 941365585509941392) (lf 3473789) (lf 1130525561656688652))) (node (node (node (lf 188423) (lf 1130525563669954602) (lf 188423) (lf 188423)) (lf 11879702701) (lf 123710025179297) (lf 136349911531548)) (node (node (lf 11879456905) (lf 8191327221019652587528) (lf 11879456905) (lf 11879456905)) (lf 12819243169) (lf 2023543) (lf 102261695627322)) (node (node (lf 88521223397517) (lf 999900282681540634) (lf 88521223397517) (lf 88521223397517)) (lf 120410416455883) (lf 3350935) (lf 126459139801178)) (node (lf 2617548809) (lf 14497259730) (lf 94567328825388) (lf 1130491477466808342))) (node (node (node (lf 1155211) (lf 1130512370872401982) (lf 1155211) (lf 1155211)) (lf 1458340) (lf 129757741613220) (lf 8265060173910305767468)) (node (node (lf 14161240211) (lf 7010438364923710062604) (lf 14161240211) (lf 14161240211)) (lf 112713432342723) (lf 1711431637323710524) (lf 119860189937750)) (node (node (lf 10805829787) (lf 999903583229689918) (lf 10805829787) (lf 10805829787)) (lf 130305886871693) (lf 3539285) (lf 16846274677)) (node (lf 102816082649251) (lf 136904298930377) (lf 109963646132282) (lf 1130494776270176282)))) (node (node (node (node (lf 1138821) (lf 1130514567882424352) (lf 1138821) (lf 1138821)) (lf 130303739125901) (lf 6241869901) (lf 16644137046)) (node (node (lf 1187975) (lf 630578715964833800) (lf 1187975) (lf 1187975)) (lf 2039993) (lf 15906676941) (lf 837769593363054646)) (node (node (lf 5972959241) (lf 972874282441244692) (lf 5972959241) (lf 5972959241)) (lf 12027664488512300269574) (lf 3244301) (lf 1035951073288519756)) (node (lf 15100813469) (lf 14966972619) (lf 3408241) (lf 720652914045222924))) (node (node (node (lf 872488965) (lf 1130514568285077542) (lf 872488965) (lf 872488965)) (lf 11879702695) (lf 123710025195679) (lf 819740901202378780)) (node (node (lf 3288473613) (lf 6493974564656153624584) (lf 3288473613) (lf 3288473613)) (lf 1564735) (lf 2056439) (lf 136354878373942)) (node (node (lf 120409073868947) (lf 999900282413105174) (lf 120409073868947) (lf 120409073868947)) (lf 119310502109321) (lf 3457325) (lf 136353669791828)) (node (lf 11611185285) (lf 1728595) (lf 3408255) (lf 137999446966292))) (node (node (node (lf 1237127) (lf 1130512369932877872) (lf 1237127) (lf 1237127)) (lf 1499315) (lf 1013431976446263456) (lf 1117015863359963164)) (node (node (lf 14027202705) (lf 738667307118788620) (lf 14027202705) (lf 14027202705)) (lf 140750240546992) (lf 16712130791) (lf 981886980462428218)) (node (node (lf 10537353356) (lf 6494001601647080685604) (lf 10537353356) (lf 10537353356)) (lf 981897982156300426) (lf 3211591) (lf 125359358820448)) (node (lf 319497) (lf 52232775720983) (lf 837769595577647158) (lf 792716005641420822))) (node (node (node (lf 1155085) (lf 138004682752062) (lf 1155085) (lf 1155085)) (lf 11437512784544503578646) (lf 1071983720075411622) (lf 1117009267363840044)) (node (node (lf 5838921751) (lf 7453250294686092181516) (lf 5838921751) (lf 5838921751)) (lf 125907840311491) (lf 17181917420) (lf 1008926176720978010)) (node (node (lf 10671579287) (lf 8191246185913173721150) (lf 10671579287) (lf 10671579287)) (lf 1062963875027697860) (lf 3359067) (lf 1130488177992351752)) (node (lf 837764100167843978) (lf 136354476007624) (lf 126456320581690) (lf 138001058578458)))) (node (node (node (node (lf 1138823) (lf 1130494776941264932) (lf 1138823) (lf 1138823)) (lf 1062946280693907620) (lf 6510321693) (lf 126458870718560)) (node (node (lf 1302667) (lf 792708304429285384) (lf 1302667) (lf 1302667)) (lf 34638576050203) (lf 16040902862) (lf 1117004869988352054)) (node (node (lf 50031738740763) (lf 999917870841004052) (lf 50031738740763) (lf 50031738740763)) (lf 127007083520195) (lf 3244303) (lf 136353132920908)) (node (lf 2886000675) (lf 16040845519) (lf 3252619) (lf 1130496974353940492))) (node (node (node (lf 2483134469) (lf 1130500274902138922) (lf 2483134469) (lf 2483134469)) (lf 12819226795) (lf 1008928926708908190) (lf 136352864895004)) (node (node (lf 5435957257) (lf 6493992579054663139336) (lf 5435957257) (lf 5435957257)) (lf 12819325111) (lf 2056419) (lf 8265060181606887161914)) (node (node (lf 8043618171440365453450) (lf 8191210135125922136086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 972888033719779464) (lf 3359035) (lf 123152416637014)) (node (lf 1026915284114751620) (lf 14698586323) (lf 774704907143184412) (lf 16845832212))) (node (node (node (lf 79174032212100) (lf 1130525564072607792) (lf 79174032212100) (lf 79174032212100)) (lf 12550856883) (lf 15504023779) (lf 1116992774689177644)) (node (node (lf 1812111379) (lf 855760899175251980) (lf 1812111379) (lf 1812111379)) (lf 1597507) (lf 140754200477880) (lf 1117015865373229114)) (node (node (lf 2214846487) (lf 7969786166841337839658) (lf 2214846487) (lf 2214846487)) (lf 44535388921925) (lf 3195211) (lf 16644882660)) (node (lf 401417) (lf 1777753) (lf 981884783653765174) (lf 1130507970141470742))) (node (node (node (lf 81000834017446539126980612) (lf 1130514570432561222) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 135802505339063) (lf 59930564976683) (lf 981879283881033772)) (node (node (lf 100065692762246) (lf 792716001010696212) (lf 100065692762246) (lf 100065692762246)) (lf 125908377215173) (lf 210014640521278) (lf 16644882632)) (node (lf 14966579351) (lf 1695823) (lf 3490139) (lf 1130496974085505032)) (node (lf 33538393350187) (lf 52232909840411) (lf 13422878806) (lf 1130517866014703642)))) (node (node (node (node (lf 1204363) (lf 1130507971080994852) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 1826911) (lf 16644882567)) (node (node (lf 1433735) (lf 5903633718300100444168) (lf 1433735) (lf 1433735)) (lf 105015911211163) (lf 663601) (lf 136351656362038)) (node (node (lf 85232590957989897477251082) (lf 7969714098252183502870) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 114912455614661) (lf 3326231) (lf 981901274113589332)) (node (lf 12013854883) (lf 123709085573321) (lf 3375485) (lf 1130507969470382092))) (node (node (node (lf 11074117765) (lf 1130512369530224682) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 53332689952801) (lf 8043735265026314502172)) (node (node (lf 10805715085) (lf 7969786148149640167432) (lf 10805715085) (lf 10805715085)) (lf 12819292319) (lf 1859763) (lf 1026937275755954234)) (node (node (lf 18143888236557) (lf 828750302701420570) (lf 18143888236557) (lf 18143888236557)) (lf 58829979623499) (lf 3522875) (lf 16643866710)) (node (lf 819750800901554310) (lf 48933972254741) (lf 136349911965724) (lf 138002668584980))) (node (node (node (lf 109960827576454) (lf 138002266783818) (lf 109960827576454) (lf 109960827576454)) (lf 12550824083) (lf 129757741859012) (lf 837764095804915756)) (node (node (lf 10403111059) (lf 936825693675880460) (lf 10403111059) (lf 10403111059)) (lf 13624713411) (lf 2056379) (lf 136353133690956)) (node (node (lf 6375596059) (lf 7969930282029413957674) (lf 6375596059) (lf 6375596059)) (lf 44535388872717) (lf 3391829) (lf 137999045009434)) (node (lf 58827831894059) (lf 6510288981) (lf 100064618692662) (lf 1130525562327777302))) (node (node (node (lf 112711552966797) (lf 1130517869235929162) (lf 112711552966797) (lf 112711552966797)) (lf 7010591510958326464662) (lf 1630362445917274154) (lf 136354744074284)) (node (node (lf 1543675913) (lf 972859988789870612) (lf 1543675913) (lf 1543675913)) (lf 117111747289221) (lf 2105569) (lf 1026937276963913804)) (node (lf 6509830173) (lf 5302214727) (lf 3408225) (lf 1130512367248523272)) (node (lf 90673421238059478307651620) (lf 122610245066907) (lf 136353133191244) (lf 1130493677161185312))))) (node (node (node (node (node (lf 548883) (lf 855771897982861344) (lf 548883) (lf 548883)) (lf 130304007577771) (lf 9224371956382669815962) (lf 15436177494)) (node (node (lf 7527046286980775231620) (lf 1130525566756962392) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 9076653868811560468630) (lf 893005) (lf 8043618185729653817398)) (node (node (lf 2214764553) (lf 972865486348091412) (lf 2214764553) (lf 2214764553)) (lf 8412634141899923931268) (lf 3482023) (lf 981896876067078220)) (node (lf 15100813471) (lf 14966989007) (lf 3457387) (lf 138004682309640))) (node (node (node (lf 1597603) (lf 1130500274633703462) (lf 1597603) (lf 1597603)) (lf 4228243499) (lf 6376087631) (lf 8043555121041219354652)) (node (node (lf 7600842271574581133446) (lf 7969669054559328321544) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 4094124077) (lf 811091) (lf 1026943872557383734)) (node (node (lf 120407060603027) (lf 1071953478404145174) (lf 120407060603027) (lf 120407060603027)) (lf 119310502125705) (lf 3195179) (lf 125358553514068)) (node (lf 11611185315) (lf 1008921229322190992) (lf 3506557) (lf 138004682342412))) (node (node (node (lf 319495) (lf 138004682588202) (lf 319495) (lf 319495)) (lf 11879686289) (lf 123710025113761) (lf 8265123215508996046876)) (node (node (lf 14026940553) (lf 675616911396077580) (lf 14026940553) (lf 14026940553)) (lf 17248542881) (lf 974935) (lf 136351924797498)) (node (node (lf 87971467575436) (lf 7969849208440028119066) (lf 87971467575436) (lf 87971467575436)) (lf 120410282221763) (lf 3547567) (lf 136354744451162)) (node (lf 319525) (lf 14295908548) (lf 981879286095626284) (lf 1130493676490096662))) (node (node (node (lf 1269899) (lf 1130514569895690302) (lf 1269899) (lf 1269899)) (lf 1507492) (lf 131407143297191) (lf 1117004869317263404)) (node (node (lf 945853788618670227) (lf 7674521151578461880332) (lf 945853788618670227) (lf 945853788618670227)) (lf 117111478853827) (lf 2105595) (lf 123158724870230)) (node (node (lf 10805829783) (lf 130854635896894) (lf 10805829783) (lf 10805829783)) (lf 114912724033677) (lf 3359063) (lf 1130480481410842632)) (node (lf 6862972516324592599178) (lf 123159866671304) (lf 918836587893719098) (lf 765696606900404250)))) (node (node (node (node (lf 1204357) (lf 1130517866417356832) (lf 1204357) (lf 1204357)) (lf 97318390243469) (lf 6241869853) (lf 119856096428122)) (node (node (lf 1302673) (lf 675614712372822024) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 15906676909) (lf 1116994974383554614)) (node (node (lf 1261056276323024916) (lf 118759604551700) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 1468216364241534982) (lf 3326221) (lf 1117015866581188684)) (node (lf 15100813457) (lf 16040714443) (lf 3457393) (lf 1130491476795719692))) (node (node (node (lf 2483101701) (lf 1130517866820010022) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 123160269373646) (lf 1116992773615435804)) (node (node (lf 5435957261) (lf 828750301493461000) (lf 5435957261) (lf 5435957261)) (lf 4228341815) (lf 2023651) (lf 136351656525878)) (node (node (lf 6862900449933387776138) (lf 130854232965142) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 119311039013001) (lf 3359031) (lf 1008926169741606998)) (node (lf 15369347237) (lf 5839167571) (lf 3441023) (lf 137999849668628))) (node (node (node (lf 1368199) (lf 1130514568956166192) (lf 1368199) (lf 1368199)) (lf 1532083) (lf 1153045214564909216) (lf 136354743943196)) (node (node (lf 7674638256168252833928) (lf 747674506507747340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140750240546976) (lf 16712130743) (lf 1117012566838296634)) (node (node (lf 10738704524) (lf 1071975469576552484) (lf 10738704524) (lf 10738704524)) (lf 981896882577490058) (lf 3227975) (lf 136354744500320)) (node (lf 3288637449) (lf 48934106488855) (lf 918834388870463542) (lf 1130500273559961622))) (node (node (node (lf 42334217805837) (lf 1130512371275055172) (lf 42334217805837) (lf 42334217805837)) (lf 105015777091763) (lf 1108012517094375590) (lf 981879282807259180)) (node (node (lf 84023517546408279781031942) (lf 7969849200743446724620) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 125908377182403) (lf 7986733119) (lf 136354073215066)) (node (node (lf 12819095707) (lf 7969930293024530235454) (lf 12819095707) (lf 12819095707)) (lf 1062963875027697804) (lf 3391835) (lf 1130491476527284232)) (node (lf 837765199679471754) (lf 1794139) (lf 102263910383674) (lf 1130507970409906202)))) (node (node (node (node (lf 1204359) (lf 1130496975964553252) (lf 1204359) (lf 1204359)) (lf 1062946280693907596) (lf 6241820749) (lf 136354475368544)) (node (node (lf 1433739) (lf 101164196724744) (lf 1433739) (lf 1433739)) (lf 11584834534455804051498) (lf 16040902830) (lf 1026937275487518774)) (node (node (lf 50031738707987) (lf 7010456384819777716246) (lf 50031738707987) (lf 50031738707987)) (lf 127007486189767) (lf 3260687) (lf 136353669627988)) (node (lf 11208532131) (lf 1712209) (lf 3449251) (lf 792710508083281932))) (node (node (node (lf 9463472261) (lf 138001058709546) (lf 9463472261) (lf 9463472261)) (lf 16040452267) (lf 123160269275294) (lf 7822338307344378200092)) (node (node (lf 5436088337) (lf 6494001586253917896712) (lf 5436088337) (lf 5436088337)) (lf 12819325103) (lf 2056403) (lf 1117004870256787514)) (node (node (lf 8043618172539877081226) (lf 7969930271034297679894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 972891882211819656) (lf 3391803) (lf 136354475016278)) (node (lf 10846928735012479320070) (lf 14295916739) (lf 819740903416971292) (lf 138001460477972))) (node (node (node (lf 900799099506311300) (lf 138004682637360) (lf 900799099506311300) (lf 900799099506311300)) (lf 12282388643) (lf 15369789635) (lf 900822191598682156)) (node (node (lf 1812127763) (lf 882782497342128140) (lf 1812127763) (lf 1812127763)) (lf 4765294659) (lf 1153058410315055288) (lf 136354744188986)) (node (node (lf 4228128799) (lf 855785095679164458) (lf 4228128799) (lf 4228128799)) (lf 51132727140427) (lf 3178833) (lf 16644866154)) (node (lf 1400875) (lf 53332287348821) (lf 1008906381418037302) (lf 1130512368188047382))) (node (node (node (lf 86321394720901) (lf 1130517868967493702) (lf 86321394720901) (lf 86321394720901)) (lf 101717107859607) (lf 58830516477995) (lf 1117012565898772524)) (node (node (lf 100066162565254) (lf 101165136265236) (lf 100066162565254) (lf 100066162565254)) (lf 117111478853765) (lf 25636356158) (lf 16644636778)) (node (lf 14966841503) (lf 5436465227) (lf 3277151) (lf 1130500272620437512)) (node (lf 26941055131661) (lf 12765570287955625001034) (lf 15436677259) (lf 999883787524096026)))) (node (node (node (node (lf 1335435) (lf 1130514568150859812) (lf 1335435) (lf 1335435)) (lf 3288719403) (lf 53332690034775) (lf 16644882571)) (node (node (lf 1695879) (lf 6124994647185017716744) (lf 1695879) (lf 1695879)) (lf 1126004372998078634) (lf 202317387923504) (lf 8265123229802647207990)) (node (node (lf 85232590957989897410068490) (lf 6494001593950499291158) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 119310502125765) (lf 3522841) (lf 1117012568583127124)) (node (lf 15235080355) (lf 123709085556937) (lf 3391869) (lf 1130512367516958732))) (node (node (node (lf 13221601413) (lf 1130514568553513002) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 12986944728738600517712) (lf 8265096193911231774748)) (node (node (lf 11879456909) (lf 972878683709308936) (lf 11879456909) (lf 11879456909)) (lf 860289795624386718) (lf 1728691) (lf 1117009268303364154)) (node (node (lf 15944730714125) (lf 7010483408616565243930) (lf 15944730714125) (lf 15944730714125)) (lf 58829979639883) (lf 3211583) (lf 1026943874973302874)) (node (lf 1035923583015338118) (lf 102762974726248130400632900) (lf 819749699509993516) (lf 138003608223764))) (node (node (node (lf 221195) (lf 138003608961118) (lf 221195) (lf 221195)) (lf 12416606373) (lf 129757741858980) (lf 1116994973712465964)) (node (node (lf 12013723795) (lf 972854491231715340) (lf 12013723795) (lf 12013723795)) (lf 13624729795) (lf 958557) (lf 116561655021652)) (node (node (lf 4228112407) (lf 1071975469979205674) (lf 4228112407) (lf 4228112407)) (lf 114912724082885) (lf 3424597) (lf 137999447662624)) (node (lf 90067113590792198824411146) (lf 123709622493385) (lf 100064887128118) (lf 138004682424342))) (node (node (node (lf 6346382602072256233604) (lf 1130525565817438282) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 9076653869361651925158) (lf 1941613) (lf 136354878292012)) (node (node (lf 5972877333) (lf 765696601867108372) (lf 5972877333) (lf 5972877333)) (lf 125907840311429) (lf 3187075) (lf 1035944476218654796)) (node (lf 53328528777233) (lf 6375989323) (lf 3490145) (lf 1130514566271811592)) (node (lf 90673421238059478307651596) (lf 1126021967331868874) (lf 116557561544788) (lf 1130496975696117792))))))
set_option maxRecDepth 524288 in
private def p17321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a2eec9c50bb91ebe4e28a308bbb1ea403384e7055a05ec16885dd09b6137409989b1029e003c05f805514651eb611681bc886b10d436282af130110d63d68a450bbe136c35189810d8a177426e8a470f5605944d88133004606343da86a9059210843d987bf039210d43d780a50379291e4c086c5148a177407e8a2d0592291c3e1816701ed291e2ef84db0d4613744e2816513621f3c0998023039206343e486a9037a108405284350fb9291652285df09b61a8c26e876d02ca04cc0c686a9084210bc3c24a458d8a26040618a438bba12e402a803904c91eb62ef89810d8a177415684db09ce137416887e10f5a27143e280fd0ede0314520c055147f003c01b814f026928f651d86a88bbb0abc2ee4a3b89ce0b442288a3784622872518c0a309321f7a362c6c5145a137414686da8d8b137434680ed0d89163e116858e93bb070c40e498193ba28e44c08a2f14621eda4c0ca39146e260251cc4b904c915be2d0856e946328c407e80390ef528de26e816f057e28d611e820e9467041c3b549818fde1eac16187e101f6041c3e1876d00722602518c0fb01fa20244c5877a945f1fbc4e287d4945b1f44515c9c50fd928a62b585810b6115762d0855c944f06341684a25898e108c27a4a2180ce13745104a2382de0afa510c1ed03d6008c05089b0938b05b44e2429984960abc14c4789820203f43d681450f11287e11e8a1d87121262509c0391425111e223876c94370e5424c4a198712029a4d6c21f04422092313c045108a20f43138161135928161c0837f1409285e26e817304e60afa40ac1cf1029285611e84988f1f1e3c50a878902761e2a50ac141027a1eaa3c7c7ad0fc204fc3c74a13809601540498498939701340b989ca93730dd424c4981809609cc4dc80548f2326043e181530f8907ee0fd87910f2928460bb8438941f136c41f82df1079283605980ad0ecd205e0e181c90ee107ee0fd81f7102d282e0b982731413013407b4a0781760152502c82d05be20aa4edc0450112276c0774a038172022229ac5ab0a69280605182be930305540ac87e08f2307cc3c8459389ba12e4256816905860a0c15f44ab895613944c0859293ff13d42d4c4e5130216a24fec87713f2220a4fdc18d05a527e61c889e693ef054c09e808900e627d628885990a1127ce026805713e300dc0a64671870619c2281c5030a2a02224f7c089061e14544f6c5950a9d27ae0238049105519c603284db0ce127a616c83d10625279e26d843893cb008c0f749e3909e0b7c42649c580ce27124f0c2df10f1189e06880d70c4e1fa24eec4b904c5276e28d85950a29274e0ac815d0fb9018602f80610fd126b61e880ee8c4b08e4027827103790d8e27380bd05a5083e27484dd0c4a276c032820f06c608e44e98215033607ba1b1c20f1046276c1b18833038a1e1c01b8988841f276c312820f10ae00f41b189ad106607244ee49ad809e08e40cb89ad037905160a289d693bf072442b49dd93121e1a4edc62513a613a426e8217043601a411a89bc86c7189427484dd011602441238363042e086c4dec19903dd0d8e312824710ae26e427380bd01760b4c4de878686c30d4c26d82df06c60d8443d8873110a0b5c27f888b13b30e3421c44ff86f201240ae80890a22145427f85030aae153c1cd841f06191896312886093af137426d89d580ce04ca4dec2710cdf0724419462782de26c2312c2890c4a274442389b9137a0b0c160881310ae07cc0fb88230f4e00f43e08055020e1e1a312c4dd0c4a218414489bd057e024433746258c4a189a337c239045e20cc42b81c903861e1c411803900a9189e26d817702e605bc0b4888b0fbe189c44082df10f60f4433749d3858221824e8c4dd138f01a44e3467186c20d32312c4e709b60254051817702de05a444587fb1026109421083f5138622041a686250ce2052c1b08450939f00dc02a49cd8b4216124e5c27301e1272605f8248938b137426d89c4938f08d40f549c581ba04da313c7fb1026270c26d83f50292189a4e1c13b0f81270626d838106fe26fe43d82df110126f626e809b013a0afa4ddc58f104526e626e808f01220afa4dbc04f0472163e0cb81bc80b7012c02d45078a0e163a4dac0c300a926ce17a83c29363137426d89af80ce04da4d6c27110c126ae17883c2833f06740cf84c0935310540be8440934f093413149a5899213d2297c5ab0a5d268e2ae85a10af909b6076826c8abf165c2af49a1831a114a282c5050a6609b22b3c55b0b56159a4cfc4cb07b6267607683d283cf08d40f3499b846607a24ccc48d05f60db21d5c5a90b56162a1d1c3a301260eaa4cbc00f004a0c124cac2a1054a01a40cc823503d113e6025838b818a015216fc06b07160b7c1a844d989f21362152c4dd05490c6602883189327093c13049918096032c1978056931f0e54053498d89f613624c5c0c31313012c02a432d8186012c1968056930f0f9426c44478efe0fd43c2443389fa13b21a4c06b05ba0d22217c433014610ba1afc16b088e0e1c21a432b8096031c195805686930d7c1c18348930b0e141928318930706cc0d580288adb0fdc272856d130316ac2ce497f846e07aa4bec19b03cd07f60fe852d89ca14b42c885a492f71244276497981ca05224bbc39d0742029a4bac5ab0b5125ce1db83b90051) (ReplayFast.packedGroup 6 0x136c1c7835082a3054441649f7852a0fd4089811500be000402184db070227dc51d839701960e24530883f039e01ac1a680ab005a029c1a98073043a1f1251dc3f50002136c274888900d60e3c1a6835106a6009c16a82dd06e628ec05e8a57014e08dc42049f787020fd402f804309b6296c1cb838914c220fc3ff81cf00d60d34058802d06a627dc10e849894c30e2452fc2370931296e1fa800109b613a426e888900d60e3c1a6835106a6009c16a82dd06e601b451d8a57039e08dc0f74a5780be13fe05a84fe9477137410e8223014e07bc05f88349113137441f80690c5a08dc40fc1ef105a06640a8c1c5103d000605080a3000212645304001814602840a8816b0932222c51d84dd09b6295c05080a3000202d424c815102ce1f7c44286c1079a108c44484490d91295e53b80a1014612640a8816914f928ee5238001016a02ac5258a3b1101292e3d38671110928ee0a8816b148e0fd4445457990d621a43ce83f51495073e422879510820fd4338883e82f30f443604151800202c45344001800215e405180a102f205443f88a3314c105460bc857900021eac0308151014602840218a57039e059c0b4816b14be28ec04485130b36148453d8a33108e1f7c52d886c94f71f5c41e886514b7035c14a811e839f073c0ba8a4714b529de5238a76839f00040e78a470142028c0bc820f14bd073e5238001039e05e451d8a570af21eac03081510086022453d82c102e629ba53dc5130b361484030815114f604744238a7d852a21b252bc17914ae05ac5238a7094e71f741fa87d894e329c44454a578002028c0508a5702ea29cc5198a5a94e705d45394a5f94be089c4328a3310d9297e3d58839107a28cc52f4a7b9386204a53cca5f10d929de0008a758f56211a539c179101604043eb4a57948e222c0bc8a709477028c05084db0932270443c8a3b14ad29c61fa89bf89b626fa527c4db10ca21ac16f83f510cd0ace50783f5108905e653982b302f205dc52781010fa905e65388a73148e05e2538c2b3148e29c20bcc579041e05e2539c2b3148e05cc4364a7182d221b2537c80502021f42536c0611462047c06b87de94d70d4c1a64a5d94ba1ffa534ca4710250ace00087ab148e0acc4234a5d82761ec2159ca4714c215e400087ab00c229740a8804314be0224289859b0a4e0a5415981df03e229a2159ca4714c20a542bc80010f56018452e81510086297c04485170b12150c050809b03261eac52f82b3037929a60e78a67811e02841244a658086022428a85950a9e0b5c18742b384d20aca531c3d10fb129862bc87fa94bf089c4234a5d948e0e04445816b02ea296e40981010fbd294e1a8883e839f073c05180a10932215a3d7c2ab09550d061138295000e002408f834103c1073e05180a10932083c43680010f56083c5028a530af200043d5806102a2010c4098a3102d6222c4e080890a2e16242a182b3039e1eba52cc2ed08c5295e16f887e94ab0f444ed4a538146028424c820f09ce05ec1684a5190f60df44404a4b8ce2219a502ca3d044620e2000c0a30142126400047fd852a1b222a0c4db06fe0e0443382df10c900062a0817300021fb6419822910d900063f6854102ce05cc3fe80a1012a1374419881310da222c000884703de06640e28822800315e43fd805f02a2010c4e080890a26166c29080a3012a136c14a89c302320474003800107ea220416f834d10f60d4c4fb87a70ce213fc44249e193c221fa410c199038a20824dec1c51379206e3f281c90fd51fb62a081670162204a2a0c5410fd91ff62a081750fdb291c3ef4541897212b40758101140a294415682870af207242a087e10fda0b243f54541838a0724135822902a2010c40d88030ffa065414a82b30a82165429281b6903707140e4826b02d6206c42f82c910a9206e0508a4b052a26f416488370f52206a525c4db09ba292c3434a51940a0404528880903922164164884894a302840758101140a164c0e488050582200a527c16b02ee2022526c195052a07c40ef4a4b89ba10943424a058142028c5024a49852a0aca523c0a301421262522c43b085d290e42387a9104528f6113821f109128ee05180a106fa21e44458a3388ce126a502c499106526ee26d8a048f5f09a4050809b137515e63d785788ffb1ffc3d487fc8f5f059405180a102021264409457981421eba295c4dd045e288a28cc51903be15e429547b5820e1ed24dec4dd103220d403489bc946328c43fd47a983321ea2518c295108d15162a2855293eb019426e820503d5260611884988f8b27d404447bf906a0a5442447ab80d218b23d4c4dd00d2080c0f64625832e18923c4c0fd0f691b1620483b3083e0fe22c7c04f0b1d18b626e862c8d4716b429bc5a10a6d04ce03384db09ba04cc0a7806d138a1e243d481070f89177613882d08a1f151428744358bba10d2316c19b046607ba2eec4b90512098a21ac9810d8a0abc2738981055a10d40bd82d10bba0524316878f017e1eac3628a43020e1db22eec4e713020ab421a817b05a21b1426d84dd00ce177435181710266053c03680bf0f7e290c3c487688f7f2604362843501f61772351c9810d8a10d42ee82af0d4603ec3df46a389b61a8c0bd82ad08421aa451d80fb0f81177615784db0d4627140bd82ad0bba05c43ee8421147a)) (q (ReplayFast.packedGroup 6 0x276626d8981110a0d7c409480389b6200c1af885090db1e8c017884090bb002c05a85490011208628189be822b136c1c682ad09ce260408a881f86be0b42005c4db001200044ec800a8d8701ac26d835105ba006c1a684e9045a054405380bf06e5002e004800109b6002c1ba84388c5b08ec519400b801618b2338c22d093118b626d80090002155e21c8391072a21ea280c093014a0922005c009001614044408541872a140a005c5570a82002a2c2c5850b4216b427845578012155c116850114362202280c501044e017c0ad8043011214542ca854f0012076c2bc45578012150410e88808a831404113805f02b6010c04485130b36149c28885990aae0a5400485790002136c2a0833d03c210e40ca8395106515e600084db087215261c383951109150626d8a45073514060048501108e01a4316883313be143642380690c5a20cc0e28a428a030e54280850384761262280c395043a297c1b1436186c221d441e837714c221da1b0c37d06f220fc530887c85ab088c1148826843b0e544c0402f845627d2004c009111600bc0048503043a00c40ae805f05aa08b428082d5045a0d8216ac541044e0b541b0c9c1044e010c04485150b2a153c28885990aae142426d82df10f6215c1b0806b09b6292c44281f7070629ac01642d5800205444e08043011214542ca854f0a2216642ab84db05be21ec1b08884843b0024281850d00d6136c052835105aa087416f89c102ba017c02185490a8202222a4c5150b2a153c4e0804310f61094186450d80121434018415180d6136c0a8450d8012140c017815d00be14342a0c0ab016a292a286c2271382010c04485110a2a16642ca85570a9e073c26d82df10f601ac4e0800106c222140a8c383019a05441a84361808601ac26d842508420c341cd82d506a60d3a054c82903922122017c009005e00c6107886c805f140c03580091382057402f804309b600bc052821d069a0d441a982d505ba02a43d5822d107620d401880b3011214442cc854905c502a601780a904560d82280c0b3016a1404338885086c300240e7c9df106502a60048846805f140c00480a914ea00ba054c06b0002137405480b3015602d40e781ef0032029c1c1885113ea1e8a017c009055a1fb428189c102ba017c02180890a221664284802e805b00b403a402f80d6017c00084db09ba211c0f581ef03e2009c0cc834f10460d4c1b0802f00ea1e9a281c00907ea2202036c1c910ba0b044274009801201b428189f680db00242818a1d001201b4281c231047613fe42a81f5839220c2036c06d0931076e1bb804305b20c3a039c043061d01b6004887f110602641c9887900da21ac00a884500e6076c4e9407389ba000415f800910fe0b641bb8043061e21fc1bb80b500be010c2a785950a2a022410f822510aa20c4162827b10220404539406d80120e4c43c82d901320ddc05a805f0086056c00a8845044e27ba00ac4dd0c5a01ca004c06d001208ec118821d014a025c1fa815d00be136c0fa82df0ce20d4416a8501002a010c1c0850309fd140605980ab0f3113fe021854f061d0d8e41a82b3839220920fac23b0462002a08bc1f5095501b6004823b04620874052809707ea136c00582df069a0d441a982d500da045641781c910a101b652b801590560724426400b909e07244164009943a12640058009002a0fd40ae805f0002139c26e837507260e3c43a8867056621f415f8a73016a09a406b83d10842276c361821f08a20b14427401587ea126426e8099071e005441f4009943a27dc036822706c60fd40ae800b00be010c539887d01ae02d41bd80890a22144c28a85990b3616542ab85210a4e153c08c849910fa0dec05a809901260e4c43a8009022e077a036c3f509b601b408a806b071e006c1a84363943a01340058115044e27dc24c805f07ea21f405a815d00860dec04485150b2a153c289859b0a4e148428885990aae0134000809901260e4c43a800903be045c08c80d101e500260218009061d045e09c84e903e2045c03f8085007e0db208bc87d06f61e840378421073504561fa806d1476296c507406d89ba20fc03480158c5a207a005c00b002a1f7408b886b02022044161885e802b044c08a805f00860054036839706c60874118823d046e15e441c8541109202ac01681f70f8a01c20a8c01b014d01b600a805f09b613a40a8806b071e0d341a8835305aa0b741b9806d06c6087411e857909fe293a1b1c9f702a300541fa800b14e6219c080880d0586217200ac3f509b6137414a81510032005400d809d013e07bc529400b8016045c435823d03b7285c42f411789ba0a5442280690c5a08dc039c1ef104220c2005c04d02a2002c527823d14d1002e026815107ea045c089811500be010c26d838106c629dc1cb8389143e15e443380ab005a01ac1a6835106a60b54039850d0a1616542cd85010a26002c0ed808894ef0fd4026815109b613a4159806b071e0d341a8835305aa0b741b9806d14d2087411e8a570af129a61fa82b313ef0e3c24c42b390ce08f4159436386c60e245308a1510710d8e026800109b613a44fb806b071e0d3451d835110720b7411e8a1706e6029c05f836293ef20fc43382350567285c42e415187ea137414a89f7056601a4316823703de06640a88a3b89ba01a411b81ef004e) (ReplayFast.packedGroup 6 0x12644e08001111627e443d407380e60dd4116830b06fa054c0a8898114a1054e361887c80e70dd41bc8377137e18b43618874800f000c116800100e6001c0ad8153058a27d43c94007800e01cc001822d0f56013c00480010a1a1264018884709b613742a4450d8b320e241c98876800f001c2868981041d14360038003000208b426e82bf04f609a416280730f560024107805f09b6139c1ca83890692114442087db0102035c1e8873103ba276a003c003045a001c24c8031000608b403980070932013c004800109b613742868549852a17ac05380cd1109001e0038073069215244454349872a0e24441400780e6000c3d58009008619c453c803100be010c04485130b361554293852100e6002426d84dd0a1a0a543668a65023e04742778873000e001406d80d90eca22141a481df11020aac24284770af20d0a338c05f09b613741c7838910fa21a43b1884105b2089c14a80890d9a144c23a847709de166c29085270aaa047c3cf811c838b10e43c9407380e60714338800109b610e444541c58f5e00c40398003045a1eac02780090222000426d84dd038a03240538a310bd5071620e81c48f5f01cc338c671000517ee1ac85fa80e7000c116800109ba01cc16282bf058209ec53745118726216a0acc30d000e0b6407787d88103136c26e86c908461b02039c0730102056c3c9839110c90206288803100061eac2888a7900be010c044808100e7000c000807302b605643d787d480e7144401880030f56144453c805f0086022428a85950a9e144c2cd85210012143414a811f000e01ca3d7c859009e09dc3d6802301f1144600187ab0012017c02184db09ba0e541c783930f2614444328761107a21e443a8295044e1b34044847508ee13bc289859b0a42149c2aa811d023e0d043cfc3430836001406d80d90f5e077a3c9c15b02ba21aa288c05f00861e4c04485110f3e089c42c479f80061eac288883685630e5c273817b087a11441584793871e02ca288c38f072a000c3d5805f0086144405980890592202411387fe8a230e5c00187ab0012017c02184e702f611440598089056210f4435822710890ac626d84dd0d921d040ee82b1107102ce28a85950a9e144c2cd852103b601cc50788668007000c16082c50f6a2012001c0b3000614422bcc41b0955000e00180b310d20e2401840b38002136c0598375087215e44e0888a8af30dd44c040b38166000c2bc40b382b6017c02180b313021fb404485130b3614840ad800900be143414a811f0a1303543e040b3800602cc3f685088b3321ec1c288848a1320cc0ad805f00860224289859b0aaa149c290800909b613744458765110a14341c18881052a06541a086cd023a047c0ef80f7868611d423b84ef0836036c06c87ae8167027c0ad80030012017c0008043097212b41c78389072621f4441882f10ee08a404485130a2a166c2ca85210a9e27a43ed80f7143d000e28480030002136c05984388a1314241ba837906ee26044df45098006000426d85090871154e034822b014d0d36035834c8a13000c1ca87ed072a027c02f815b00860224289859b0a420024000850d052a047c06880d701e61f7a001c0030a1214464c0803086f7136c1bd837713c114260018981038a0b244304351817e029a00ac0c90321000e00a800310ca0e4c0184003802a010c004800306ea017c0ad87ed011202061a885130b361554290815b06ea024c04c800900be26fc2868343052a0d4c1aa8359023a21cc3d38139007e02021a8c5130b3614840ad800900be1e4a001c15b06ea029404c805f09ba0e3c1c98875105608a404485110a2616642cd85090a42149c2aa83510686000c1a0883d005e07ac3cf81f100e90d4611480930132017c1a9835506b221bc3cf802f007e20f45268082802b00544c08031002a26043f683790012017c08880010086136c0ad80890a26166c290855301921f1c035835100360094053822b01e629b23e3c5150b2a153c1bc807305b222022a9c981038b0e5c27384510012136c26e888b1026143421e87fc802b0054435882902ba00c41bc800900be010c1c7886705b2076c016c54d0a9e166c2ca85550a2a0d0c0448359044a1e740178838802b0de402f80010086056c01687ed0112144c2cd8521111200542a9809f0012000450b401580be056c02180890a26166c29080a5013200240888a6d002a1ea41e887c7038a1f22444c5150b2a153c289859b0a42056c1bc800900be010c1868793800e047c14a850c805b056c052809f01320de402f8001008613740168a330112089c1148831104a0f440f787c9004603ca2a9c09f0a1f12e425680f781ee0b2413f402d871e056c052809906f2017c02184dd1486022411382291112209416c802f03d60c343c981f10aa60d64287802c9487010c28985150b361654290854f141e0c32519c38f06f2144c28a859b0b2a14842a78a0f00e5287e04f8a1781e6046e0ad80a50132017c26e802301a207bc08f811b052a2972507c15b0012017c00382d9023e0a54444400b942a00c2004c00909b6000400584388f23126411e80a882a7044426e81530f2220244fbc27b057d27d626d835f058a21a24ecc4db10bb01ac1a84803839220aa005c00b001202ce1ca80308017002400580b1016a02cc401885d13b1277e027822d014d))) (q (q (ReplayFast.packedGroup 6 0x136c26e83f5000a1b242cd84230a9a060440582d90619036643480b7101100162aa85270a420fd426d84dd052a0d0400281df0d92078408f811d068613bc242847701b6036420d82ab02fe1d7c25540b380021dbc05b878080a7014c42340b1806e0314026805880a701344c0883f146e21041bb8825008e00043ba800700c20e541c98053011202bc3ca8037140d014e41f883d05b21fa442283f506ee00043ba80610a26166c2aa834306aa0d6441d87950076281a003c007044e08944144007816620e2001c39313d60e541ba80610112144c28a85170b3616542c485210a4a150c00380028017077c002c005032a047c41683f51061001e1ca8093009a000400382690016014c3b6400b81260134000800b0ef6014e02a800f01e1002e049804d000203c4007811b00aa111a003c39313d6002c52480070fc9002e1c989eb1052001e0ca81b68007144c2cd8521107220fc3f4884507ea287a000c00b000e000426e8239057e09c43c480070002137411c82bf04e2000c516400b800e002c51a8001138a001c2c981328017014c0038003000212e425684dd045e0afc1608a2b0505001e00180b1000e002c0a8838f0a05002e0058007039e000c000838f13b200944d8881a800f05440038503001607340ea882681570fcc1f884aa80a7000c40d400780160e4c00389c5022a002c26e80a50132136c0008007026e008c0f780ab138a000c1ca80090712014a055ca3d140a20d2029c05303aa2142003c003072a00241c480ab07260dd43f587f30fea1fc411180068017002c0a8c151138a1f7c07e87c080a702d41ba800700a5054600187fa822f136c274806700ca01ac3c5836f0bf61fca059c2291049002e0058003016328bc07e87b6801708c451b80ab00161262055c003000202c405580b5101e1e8c0a287f48017000c1ca800907260e3c1ba800b044e28dc08b80b30fea27143ed80fd0f79045e00187f1138a04563eb80fd0f7102ce00180070fe62714029c7d901fa1eea021c26b14a9002e51b800b0f56000c3f489c50f9603f43d8400b93020454118800301320e3c1ca83930166002c02980090452010a08ac0ab016a21b2021c06306ea000c02180890a2a16542a780070fea0d244e289e90fb5002e001800109b613743f8800b107902ce001800109b613743f2800b1049014e001800109b613743f9883f0017279409b400982be058c3ee89c50ff1001e021806303b5000e0298003041e000c00583751429000e005800309b6139c00389c10166207c44540078016001c11d89b8800f001c00184db09ce207c08a81f5001104560058009039226ea036c1f70cb5001e00580070002136c434806d10ee0b7c43e837f13f901b600583750a06001c1be838110fa0454441400980160dd428180031092002c0008117109a00241bf806c822f002c003800306fa0e04427811510a902ce003888480170754001885701660ab4003800310a20e2400540b38006215c001884902b6001c4288a61016620d2003c0030002001c1ba837906ee0dec410800913f20de44014073852a09ac343400989b6278a003c007041e0022036c9f910a90026004800700da1eac53c803102b6017c02180890a26166c29385210f56001c0a9406d8012001c33740098006215c003c00700021374004823d057e01b428182710a2101b6001806d02a22852036c84d07262852004c0070006002402f804309b6137403680730f56140c5028395071e0e4c3c9876110ea21e4432883d01120a5428986cd0b3611d423b84ef0a42149c2aa8341023e0d0c00280db01b20d5c08b81de80e7001c036800109b605440e28073039a20a2039c05f0086001c03682230112144c2cd85270a4201cc003806d02a2126411b82b282a30e4c401406d800621341c9862d039a209a003c06d041e001c00084db038a01b4018806d02a21eac53c805f00860224289859b0a4e1484001885702a7211c039c29500e5054600181cf00db001c50a8003000e140c036815b0f2101b6001805f008601b451e80890a26166c2908527016601cc14a81c9105102ce02f8043000628f404485130b3614840eb80090002136c26e87bf0bd2047c06880d701e61f3a036c00300da02cc16a8221105102ce036805f008602241598a3b016501b60018849106a28ec0a84007800e02a4001806d0f56001c107885714f2017c02180890a26166c2908527108e01cc14a803080e7002402f811f000a090c0ef400780da029400084dd072a001c3c989f713a5001e1c7839500da1eac05280030012000402184db09ba001c15f826904e209ec0398159043e054c39881dd0d81056602f8043011214542ca854f0a36056442f836314c5054e42a83d10f9d01ce1858845107e1f2c16c862707a214742a2830c800f0e3c001805f008601cc1c7806d0f56000c02f8043107220d411180068153056c018406d8006073c001839500da057427f406d8006054c0eb806d135a0894413406d81520e3c1b1806d10590d8e02f804303b7022428a85950a9e076a0a9c4dd014a0264001805f06c607bc0cc854902a6088440a4153814a000c0a94549871e010c04485150b2a153c2a481c903b620b22a4c0a502a726f441340a9871e000c05481518006017c02182d5000d01ce51e800781660222001c001000608b4003837500e6) (ReplayFast.packedGroup 6 0x43b6807503861f8a003c06912fd0016001800500a620a442480010ef601d44ee40058006001402980010f0e215c03a88330386208a002c4e900060014034823709ba07ac0f7819904360064008802f140e137411b806903de0664003402f8002281c3bb40078002205c3b94005948e000c16a815b00be0004002877f105a20fc0238195052a00bc057883f109e00043bf84db09d2137410b87a103ee02b432d81df0a4e166c2898089084e21fc1af887d06de0de432c887506ba195c1908870800b000c26d800700a60d7c0548057010202bc26d835f00060b540ad805f00021dcc03984470f0a011c0ca837f000a166c289853f0112013414a815b00be292413480f101a2047c29185890a5209040ef4081852a000c16a815b00be136c27484dd042e01b404081f7015a196c2e0865d07ea0cfc4188089032a1462036c00109b61374223806d0ecd015e14a80cb09b60d7c00084e909ba12dc3bb885500960fd42f58075042a206432d81f90f3200dc0418057065626444d587b31096214c1de86b88153136c1af82d502b600043ba8835104a2114023837f07ea02bc00087750096136c1af88450196017c3ca80ad0112145c2c485770152064421d84490852210c1e683cb0f9620f40798025130902a64f8898a800f000c0038053017202a206ac377140502e61ca89e681630cf432c40a9815202be01b898a815700dc0258a068153136c27484dd042e0dbc0548295010202ac428888303ee0fd432d408189d2085c26d84dd0f321e941fa80810cb502ae26d84dd06b2196435981f707ea2152054c4e9042e136c41a8795108a21041fa83590cc602060fd80758072262a029c003005f139c168400785aa056c02f80010ee61e043ba8777008e02e41bb8295032a0224289859b0a42149c0ef81f103ee07cc3b3877100ca00f400380bd0ed201fc06a81390231001e14a84db00120e5421c40038006001c52387fa805b00e427c4007800600b4003800b0146023c04d84b5095a0154009846b063500b652380028013139c228800109b6137422387850f021dbc21e86c8800f000c05189810062000c05189811102000c0518981095a12e40038287001205ac25684b508e6136c26e88330fbe09ac34586a11462044c017814b0c55002600180a31302023c050809b012a137408a800b108e00b40f740078006028c4c080a1012a13740ba800b022a211c00481ee800713740018069045607bc00c8007001603140164043819a0e1c0534009818a00d2003c4dd000601a411581ef000200240498007006a1db2003c00300120e4c04984dd00d208ac0f78001000e00d43bd400984561262003c05f000e28dc0018069045613740f581f1005e1ea40eb89eb06c200244c0809309ba01a4115803503dd002600080090efd00d600c802d80220152004c0010ee61e043b88767045200d41ac80af0f8a01d2001c003000e02a43fd4007800e1fbc10e8008800f08743c940038006001c3fd802d008600c4440830b097212b41438053052a136c26e868707ea155c4454043800e00c401680070ff612e42568003050e0a540218053906609ac3ef4043895a12d423984dd0d1500b64238007897212b40018287000213a41188a37000e10d43f787f30eda1f943f487c30fea012c062826b005a0e4c05380650162045a016c7e50f8609ac21a847708ea1d7426d84dd043a1fc43fc83d10d0a1a6c2778291052602aa003c00300a6001c028830b072627e451b8231097212b414384db09d201cc06280a700ca0dbc0168867149e21a42fd879c805b136c26e82950b9a17ac2f785e714e60cf4135882c800f28dc25c84ad050e001c03089eb130208741ba80730086219c414886510d61f5443482d907a20fd442c8313005a0b2406c4043843a260451b84dd052a010c06d8a73010220b443a887f04d60f4434240db89b6137434386c1059203b43e8408189d2137453983f5106221e4135868d0d0a0cf41e78683110e0dbc1b680370659010e1ba89eb09ce11440408a7301ee035c416887510fe036c021408189b613743438081106209ac3ee40f786ea13741fa8a73106220441a480d704d602dc34480890a26166c290817d023101ce25c84ad050e000426d84dd0ee61dac3bd844700e5014e51b8231097212b4143800109b613a43ba8839107e20943e5804b018a09ac0298393014e01942ef85d501630dbc19e85ce80a71f2c26d821d107a21141e883f50d35000e001800b01ee014c00187fb023604cc00580310ff60a544fc830b018a136c26e881314e2047419289f3016218c409e87a6823b222c273811c826700c444084db0872045625684b508e6222c1fa8114823b114408e88848237000c00580f700060184029811b13f20e1c0038031110a0a544f58375102602dc04485130b3614844e185090231046e08d830b070a2204273845111160fd42868031023b136c26e82950d9210f4409411b9102222c25684b508e60fd4018811589b6137414a86ca801700043c340038016000a07bc04d01e6003c4da400b809a143a002c5550a4e14841fa80010ee61dec3ad8195052a0d040f0800b023e03dc08e4003946e001c00287f50fc202dc0018980800b260451b8053000e01841ba83950726000c06c80db000a204405b834881b721f405b880c800b0a544f584e708a2)) (q (ReplayFast.packedGroup 6 0x85c247861a86ff0b041648917131224fc08088a8853701a4033829b0fce07720a8c1510a750df615785e282830194034806711d224ec0a088fe843306bc10c437b8b5213ca0d1c2a703450dde25e826486eb244409f88ee86d714142d7436780ca019c49e88eb028224021b1c4850bbd0d861d4836e86bf10841fc401d803a025405c421d843a047a148c2910301068e24281d9026214d414b41a18342068c26043578ade15f4220434f832e03da1a5c445086d0d260648169014d0d0e1ac835511ad035e0ae813481a7034c06b88c88683024c0488498867f05b406e80b8865f11ec15681d7015d0cb60ad85b10ae6054423c84a309e10cae10880bf01050c860ec895a863f0ad412a80ae863701f40a7404380860b4a189c4e3061a108c188c55b061f25d427840438086114a186c3af07ae0642185c441061305742d84303851a0b7e127826285ab12b427642b387860ac625d845c85470c0c0098308854313ec276429f8182020a149c4bd08c50a460a98134850f10842048440850b0ed41e242818252073a13ec3b5078d09c60d7826484d7093c1324145890a04c40a2847c84830bd41e4423789fa112a114c48d0449089e17d8462844b136c219422389fa063416742218afa10fa10fc459005108762af81908437116422b802883170e5c21f4185831606140534215849e02ba109c235053a288a0fdc2db063e0c620fcc49106e107de117824883eb06d4128826283e70cbc02e41ef819a09220f6c3ef0871070610881c083d7093413041e9846209220f3c2b9014d010e1178177008507860bb823d131d077e10984ec83bb14d409841db804e0c1a022c3d10089073e12782a4838b00e44c44009870a00220e0c369010505ce0b98a08837f03041b38082837b00f4109836b010506de09a815d087d065613e84b30509064e26e899480030004223404980920c3a077c0490621011602280ee8323130c1e0418189860efa0bfc5970ad105e62cb85328267168409941638a8e14f20afc5470a3d05762c0857e82b716042ba41598b0215aa0a9c5810ac505462c88586828b16ac2c1413d8b1215da09bc59b0a9504d62d384e48267167c27241318b3a1392097c5a509c9047e2d184e4823b01a44cd411b80d2079a043c065010d020e03280828233013c0de411780d60d2a08ac06b069d03e602781c081ef013c0df40f580d207a2079c06903d503c6034897c81b701a40f640d989ba0a8206ac4db0801034626d84028197136c20240c389b60ffa05cc04d01f10176025805c80ff019403f408580ca0212059c04d01e5016602580588163137415140af89ba0a7a056c067026102a6033812e8113019c09a408189b6101a039c0010f0901c6000878280db00043be406380021dd2030c0010ed5017e000876880af00043b3405580021db2029c0010ef5011e24684ec8067013407a402f859613b424681b4803313f44bd400980a20c6a002c0090582000e002800300ce000426d84dd0032059409b8017001e26d43bf877b00c605944eb8139028a271400084db0eee1dac50687670ed2088c022815f006600bc038850b0b36144c06a80890f020dfc1af8784805f00040f881f714421dd200cc4e705a20016002804f0006271403384db097212b426e801902ca04dc01187ad05920a0200cc005000600bc000877b0032013c1c5402f89ce0b3c002804f00060a243d68011004626c40478055000a00043bf878700021dbc0ab80630f5600bc51b8056800b001425c82c904c500260008778800b000c002800100121dea00cc06709b6137451f400580060014004c0c50096019c26d84dd148100164e2806700021dcc3bf876f0ed608a40ab826b0f0e018c023800109ba08c451b878101660ddc04485150b2a14940db8193032a07bc3ba4003800600143fd8009047600043b68a130fd607443f14009800a1fcc00187ab0ff600bc3f882d906fa1fbc3f4822700021db4030804f018a28dc3fa800900a61f82004c04902ae02dc4f740058032000c0028009109200043bd80c30f5620e4433804f09d201d402a881d042a00dc4f8803b03e61edc3ce805f10c50026000877b01861eac02784e9001100660028019097201d4132401980e60a5400c80050016000c27382cd010200443d5806d017a01940008777009e136c27484dd047602040cb8771042a07cc03f865b0306263c2234081800200bc3be823b009e136c26e81bd04ee286c3b5844702f21e12036c0010eee1dfc26d84e909ba085c3b3806d03ee0d7c32e865b06de02c2039c00500061eac00c804f00021dd4061883f106a13a403a8055042a00dc4f8803b0f621e540fd883b00bf0dc409f835b0c45006600280030f56013c27480c90032002602f8009019208b41244053939e032411687ab09d2014c02fc04f007226d200cc00105921de2002c4e705a2000c00c8005000608b450d405780021dd405987810efa089c1bb804905b227ba002c0030f5601843c9800510ce21ac1fa803110d60dfc000877b018a20243d5804f146e00bc43480d910ca0ac402482d90112144c2cd855506860d54431803b00a90016001800500330064005405384320922002c0030f5628dc00c8004805f0e4c3164019805a031411687ab009e13a41248009939e0862002c0010eea0a54004400380a6001400187e50fd6) (ReplayFast.packedGroup 6 0x8d611a80110292053405e8082860b004401383048a4f149c20984090df1149e37d840d0e31145e293819308bd120e28b8483090a198a1afc3b106bd148e22c84570a4514a626484f28a4f12f422c8234894f10442058742886f1d0c1d8872486c30e3421b409980ca01ac045809906c1096e12d80ae86cf102438f401f80ce007c11a42b1894e0ad409180b3032903d618180f506020bd4177824f042e09940d585f90a4503d615883c7042e12fc1db83b904ca098c4c181ab0366023404e808301ea0d9c0a7416982d20522292c22b13910ac624682b1078d148e12d802904bb049411a425b84b60974014439187220dc2290c22b01e9035e20980d68a3f0cf41a5450d8902143228dc51b09061214333451b8d02122c38a451983120b4228bc67509161c1a28ac46f08d60e4c18c4513891a0c82288c48d0669143e0e083f687f704441fd450d89121a02285c41108121c72284c423135105fe2b8817f133d14160bf85708a0710942108736846b0a9406c823501e913fe27f863b0826193227fc41b082a1c3a27cc3b500820f1a277c4ef0812103c31f44ef8e32105431e44e5875e1cca267c41908161044323415f8762057a257c40b082e104438244ab817a01fa145c255063e0ad4267828b08cb047413f42ff884613c2148c417025d087e232845f05fe087a0afc4c30521043e076856502be043a253c255056a0362252c4a5094e18dc209863e894f105420d86fa894b105c20884190c71126e321841b0e01112e1c1844a892f0cc401d8336892b0c2421f439190ba0e0c1b942fd85fa0f1a1bfc12302950c861798320869303b4497415b8762056a196c16505a106c617f81b108c50c4e35184f2861b131c18941c189020cb20b6c22f069103761d7837e813703740b6408988220c32039c0c1038101b626d84dd011200944ea80a310ba05bc00140018136012c028806d09b6027c000843900e503960b880e481e308cc078436586ca08341c880830022004c07a80a5022d0e46048809301ea009c08b41fb872207ea23ec18d08a111e60cb811883ff14b40ff40f9832e03e223bc24f01b10dd61ba89468787134422a846881cb03941e14475876a035208ec19b023911ce06e89ca88e31254052849683030f641ed872480c3041c48e401b88160ec40c0401789760f1a000c41d013e026c026804b0036005c26d806113b226c41e880010c050e2e205838a88db115422f444988e212bc2364447892201f41b94405809a012c2024435899e0a2c0404431891e13b2213c8a101fe2252202c403080a225c026804b080f03ec4514405809a100c02588ae8807100c080810711ed100e48280fd123504ee04d809f086e01341468403080a176409d8604861f0c3c2bd4405813e0274028804f099a12642384403899e0202200c12902910ffe45581cb11590ff60e681d512910fd644a81cd12110a4e24781af052609821f8c45508dd05b60b680b2867300dc19c43c387fa26ba0cfc19f02310d9e16180ae867302ec02c4185830a114219ac4dd09d9002619a800906710d2e24084210696129c252858508f10d8e107823d092d0d2e2108481065a056a190c45508b906de129826482b7102421083f682a700fc0434095836e056c0a08099012e025430f85db0bee13ec4c38607057e10dc30a842302a506de0ad81410132025c04a81b7099a0afc2f182af0932259a0dbc141010200740c8c2190c35056e0a085ed0be20346266808189f6135200ec01d02b617c200ec141003a02040c884fd077e06dc19085c501a20d2c26b40d18b6a01ac03383e10b860ebc07480ed06fe23c447d841d07ea03442e3434b8132025c04a84cd09360afc1578966864305041df8097012a01a419085bb03b20afc15789568643050404c809500ce0c841f78113087225141a581d9084a18221a5c06900ce2502190c141055e0c840ec806b00ce183c304837d01a2032c2ff841d075a0dfa190c097012a01a415f8956853710640748384836f020404c8097012a01a42e582bf09320c84310419182b6020412581910c2e18841be86110812172c24281d906fa1844153806500ce0a6c089814d0b7906460ad85cb0c2e020430086210822130c1f8415b89f6050404b809501160afc12482cc82a70abc4b2413b81da24b209ac09901160ea206bc399036d02060a0806b00ce16fc1a585d702b617541be85d10ba6035c20e83f30101035e1b182a70822130c09a815300ca019c1eb83af01ae05ec0c881470b6e04ec1b340d781ae11020adc3c30226175c20483ef0b7e0d8c1538099012a019c21885d30d8a107c0ad87f702690d2e2f1814106960efc2db811307fe16fa1a5c4fb0282026404b809500d6019c2ea80d101960afc25884d706960b3a1ffc06900ce25040ec85de87e3092c1f843f3897e098a190c2af06410fc615781a28787085c2db4141851a050210cc06500d2123c10c43c187be0f0a1dfc06500ce06340a543bd867a0fda1c5c3b103210df6035806706f90e26265826c870b0ebc1ec8190828317c400e8141042e16f408986110bc601ac03380d10196183420e83ad076a18041bfc419099603b41ec80e907a6159c0c8437d876a032a0a0c1410b7a085e0328067029905060348067042e0df431081d912860b0c0a042178bc6172c157808b00ca0034034806706fe)))) (q (q (q (ReplayFast.packedGroup 6 0x166c08c40358026231c05088d301c209dc23c4013806a09a4009888d0202238c46580e102ca05ac0cb80d311c2133c46c804507a20e0428e854501dd00d604780a1023200440cb898901c22232009c035011e06e4075801311a203de0e881c5119900d604780a1006a03da070c1d3119900ae446808f131200e40e388cc8027031411680f71312231c0aa88cb01c2004c015803b0206235c46e81551196031402e827b064e23641bc82d7009215342a88137027a0b8c1a98355022e045447083ef087a0f44214427b8662119c471410382aa232c0f9810282af074c46688d304ee163a0aac8d300ea23340e882c911a1040e08188de81c305540ab88c704f6235206fc0df01c1167e0ea888c8b3b012c06280a68b2b1654468459b84ee234a2cac46706bb072c467435b80f2053a086c10502160434479435586aa244c1ad88dc86ab0d741aa88da87ff1d4c1ee872c87fb0a940b780ae87eb0ff41ff40e38b2a0fd2054c0e3015116562cd81cb112515d62ce85950aea16742ca88b48b3b07440e981c7116d15d60e588b280d712342ba406980d60194034806700de23b4474833d022617ba2bac2fb0ae909061ef824083230f7c1e24095839e02542c0801c812b02540c8459b839a07544844599851a03422cbc4b3097a11a204ac435012916560e681d503a6253204cc48d01320bcc2ba4095812a073e0348067039d087e246821e844f123422e401785f6005c11345938c8610443264591882a10443204459891e10ca0d4c4590352089a2c5c2ab082a04ca016c02d05a516260c6844e8a5f14bc098419d847226dc08c819d04c1076e00881da8b0f123c0d7846c88bf123c22f456982e215a2220c4c7088213d205dc0370175161601e829e8b070ecc1de4573872a2852183c73b07b21caa010c021060d0686081888e8237068408d45538aa60852225c1751411041e0838573112907ce06381f28467123c22e419b833608cc08c442b88f200e4048898880b32824019808f001e0162061c42b0896030a2c0c289134d15fe14481ea86d7136c276416189920dac4d2404582c20112083c107020223d22a5c4c706d62892277c129097e036204fc4230be90146028809f013a1262028c61300a2013c22444cf88ce152a0fcc07d03f111f627e847c887f133c27741b1892206c2113c48d044d0c2621f830909e9091e1238245014d15ee12982628af3063c1684577921e22fc07e892a8aeb01940358370817702ec041415f8816057a2b9c10701f622822aac18d029d150e1d7841e8a2f05944d745038a06145c3a14407836615520adc54302b5100e20188af080e225a2b8c2ef076e0f1a2b5c56b0e4a104c380456b8822105c387456982ee03622b2c22b01e5066601d805a81b7066406d42dd822a115c16e846280c30184483889b020223f22b1c23d057d01862af8061114d157e07d80fd1161155e4ec800289cb131c39d436186c2032a090c1210292059c0734299854e0a620bfc17f09ca1c7a291c5231221155612b826285070a0c070c0e10981153e1bb845e84af09441298028837f095c2a7403f807e06fa2a7c2590051152e11d80f68a9306dc132825100510dbe03e836e8a4724cc07e88c284430f74110450580f2052a0f3c2b703cd125e37183d90dd50fde26583b3067a1034212850f0a0a0fda19bc337092e262228fc1290195143e21283b31339142e27e850a886f13f421b450b892613b227bc0ed083f131c22084f0846b102c1d7841f0469135626384c90d39133614682ce898b1314205840d0e01131638f84170e1105fe1d883b30e2d00260bf800906061d3a0bfc3030012093c132819302521d1c088825d0d5605fc39c448382520362232c2eb078d110651483d285630694135425d849e097418f8289023a0ac211ac4cb01da08d41fc443789260cd212ec02304b9107e088814886170c2c27a432f81fa2492187c4c7061e1102190c4c913fd0a2e20884090e3508d628283d282ff0ecc20f817f0d89067e11d819e84430f6c36f40f587b21b9a004c009049e04a40c9899308ee04a41618148803f03ec22040098012007c3a98741049e0a2c14686a904c210bc39a8193084a03b419f892c803f002400f80f50a22123419084fb0eb103d60048303049e1d2c21080f50e5a1c54285839907ba08d4110400980120cbc3a1824f09f60a2c146869f09aa098439784cd032603b4238833f125d0cbe004801f065e1444246832109f61d22197c00909060c0c3848677049e0e64121832f093d002600f8009086e1234190875109f6144221bc00901ea12bc181870f086e0cf4281850e8013007c232851109f6123419082f301ea0d2c19d83710156117422b83e90011119607a83030a3e0c0c210824f08120d2c19e82350b5a14ec27884f70d2a1314156831f051211921a6c38d0699007e00f83030ded007e00f83030ddd0cbe197851788461cca1c1c3830699007e18185170bf2007a28bc3030a2e1bc228fc51f0e01145e28f86dc803f093c2468517024a151c00f852308ba117c176898286db0444156847686bf0cec170836c846b15bc1af81110469151e0d982648a8715c42af801a8a7f0be4230432f8b1a162c4e6897509e213dc251832e8a7b13ac169453b899213c208bc38d022d14ce0cc85208a4f1154230435986b2127a257c4af0a4d) (ReplayFast.packedGroup 6 0xbf61a183d3034e0dda0cdc2fd04c505ae17d846282cf06bc17a80b4828f26dc0cd8214818f282419f808f02ce051a05ac1b702d6031c25e80b485fb12fc17e421f87c2087a231c21706b5115e27e89a08773085c1dc43e188ae0f821ddc1e70775046e4e8811a82d708640b543ab8756099a230c57b00650f061e983c0887b1a5c20886a685fb0bf412b442d87aa114c07b440785161c8210ec2af04390f4e17b8379032100b603a802c83f30b840fc435b86de0f1c0d98406837b0f7c1bb83c5068613f40c68555096e0fe4276835b03790ca617c832902a90a161ef8284827b06cc09e43bd87620ef21e7c3cf07a61c2a215c25704c509461288264879b16441e68720885312342a743198632029408c440783560de2202c30105de00a21dcc57106ee0f141dc839a87f712341b543f9934200fc2aa43ef831a00221f0c2ed044d091e1238578865300f40a7431d88aa0fc416d851484430f8438684170e4507ee2938221065211b4275852708a607ec228422188da13ac2938453089e0c7411043a7812202941d34333866611820fdc1fb04410f8620884130dfd0f4e20b8720869f0f1419483c686670d3c1994273813611da126c24d04e6098a19ac395066a029a0e9c48b03a5045e1d7811687a3114c227842d0729039e09380e6879f104c20886fc857b0af405343cd8b221064325425b83ce096a13bc2770842109437343cb80fa052a1dbc4fd144d05a62d984f2808706341df8043040905360208378826f0f1c1b783b9076e06b40d38028824b059c504404f850a0f141dc804f0299011603e814d024a085c09b826b034e0112056c16f02d1008e056802304d50cd60c78452810b02fc042400180020cd2021c001008505ae000816a830b00040c240458002011210dc00104350eee000855284b7000412d42478002091a1d5c001080d079e00081e684af000412b43a9800215220dfc001037d087e000821e83c300040f0439b8002260a053c001014d0e560008976805300040144379800225ca1b9c491054107e603e81f9029a0cec1fd42ff872e107423e415382a60f1a09dc4ef0a3d037e043809f807a09aa028c2ff0dd5013e28b814e809b12341b9404b81be02ca000c04f051a000402780d10c090006026804b01de000402783e107c6027a000c00106f20144027842302750de602783e506f100061ca839b0be60ebc20285f3009e13ec000818d0b7213b416f847f0bca0aa408b439b809e027e09d809f00a10e56027828d07aa0de21c9c4d7071f12cc131438d891a10ca1c0c4fd13f50dbe1b7826486cf0ab41b3437786ee0992027c581009e17820acc0830aa9027626580ed075e0f4c0ac85b10a75023644f81cb1141013e04e808d009e0134025860b01da187430c858704921724121891f039a22821bcc04d009603ba1bbc4bf07890cbe197890c820b042c08288f486df12fc1e341478106051a198c33112690d9e127848286bb0fcc1e34357866224ca1aac1890a090d4e15382a90c51067e25e84b3097212fc237819f0b2d07d602081f485670bd41f184d309d60aca1a8c4b107c626ca1a7c58108550d2e261872886870f7c1e4433592e60f1a198c33107a20f344b5433192da0f3c4b843278e9e1d5c1a5874681a7034c001427f81e2271c13f40e78776039a184c49b0832105c31d42ff87b61bc2171c3cb079a24c216cc171071a26c401289d8804319f42428756801b003401042d79132041447c40eb883a03ac0b04283898e0bfa117c40d0b05081627e858882db08142924067936201b40008067004a155c0b6814f045e0d4211ac3d90469096612c8282857f131c287427b81fe157a13bc6e508461bb2134c423061108ee0048491066908b60768936819f03b4116407980f2033a116c2af0496152a110c45507e21504234421d84960e22107c4c30439010e27e80430445080627983ab093d045e261811683a70aac037841b0a5a080207ac22101ea1b820e8c3e109b1071e157865e837310e409482be836b13ec266419785560aa432f40bd817a02120c0c4fd0669054623d8151052d05ae10d823282cb1c24245867682af1024210835707f1016e14e80e48047008c00781b4807300e402d415586ee118209ec4550a7d04de0d6826a822f1064074821c822b19ec1cc8666820713ac16640f783021cdc0c083dd0e2d03be2bb80e111ee042c45140e1820a03fc44b40d38ae6083a066c2f10791031e2478462818b076412582af054e0a5a05bc4f904d502d60d682648093164c20c84150e490116014897308c900ee25383670e4900ae248836e802700ac009859e805700ac4684035874a00641d4402b8026223401588cf02ae231c46982c9016d00ae0158013806a00ec00988d0807703dc01ac0c5018e234424e88dc802702d446c88e3012a0554465804b0026011411880d311ba029c46d803506f20e5416c88e1009210f44f6855907360d0c01d8988816b238c05a88d1019a03bc47180b511a20384048834f06b903be47180b50b29038647180b511a20e4c04a804b0026029c11d835c81a70e3c118859c819b07444664045819a011205bc101119502d61c98013046202542ce40458462286201ac0b5016e00d2015c1cd1119004e00988cf0056004c0e688ce806b232c0aa888c8027004c463808f014200d444689890022)) (q (ReplayFast.packedGroup 6 0x1944155861f08e2090c493811705820b24533819f0e5608540f281b680871604356867f0086057c389818d0aaa052405d833f00c20f5439d875907ee1d2409486d904960314157853902f20e22021c67f0b021ab43ac80090db20abc06281630b66010c0ba41cb8992072a0afc75509fa144424682250db21d643a482a7090a0004084839f0e561cec18384c302bd055e1ed815684ab061c2b182cc8217042c1ab424d8846125414141d594ce0cb20ccc3dd0331072e06282af0625071e0e3865483430f9400040f3801203ca0aec569087102f640080bd0f2d007e1eb842308220ebc141841f0b5a16c42ae815d003e0e12086c4c30521042617a846280c3018408681a104f6042444e41a1821a0684448410b85c60cc2071c523011b0b5c08580ff11490036071800d01fe042c046400d83520032050c0a101c60fd40ea81cb01f6227a023c0470c41091e50e8332845b05ac193422788e2002a111c4db06e5066614389a30715057e1d784250816057c1af856c807b00f4255415b8ace0e2a015c44700560b8419d815a811302244d1819882eb139427a4035813605d401a414d829a0f4c33441578766055a01ac3b50069077e0c684fd09b6077c0a7421980fa155210bc4730291080e0f180a6819b0f7c06641f586a20aca001c4e709b610bc229839f0706000c1ce8a1081af121c06b408b8116091a011c02313a9045e1ec811683bb09340b941db8486074a0e8c23d05a103e607c8452836f0f7c090411d831a052204cc255056a0c7c08e809883670b74001417582ea11d20d6c1e504b5069e17483a8833f148416080ae83330f6c2844197855e0dea0cac7390e8e1d5c117871082d71c443a3833d0ead04de12782a507fa008a014c217026e0bdc17381a70051053620984110cc104ce4e6813309861284396805908f504d60de80008247048c324840d0c75048e20d840f0e1104861ca8452802f095c00b41078ce601bc38140fd89021d5a06ac64f082a1d3a02ec05d0ead031e336870100de190a05ac72907ba1d3a050c107120622b407e89188133065406c408788221b42038c4170d75017e20d806f03fd017636b81d90cf9016639683910d7d01461c7871f081e190a023c5cb03b217c2021c75108461cea020c75308461cf201cc6730cf619542658268806b0d8406a403382460ae423b402f84ce06b42154025854e077414c401d86a6065c319401184e206bc25e845e801b22f40e588b880030034000805d067206240a7400d83920034000801107da06341df838104460fac1ae89a7029e05240cc852b086602841954011801a00041f5801102d61bca008c001001a0fac1f6855509fa063407a86f308c602d418081b3007e020c22d8451011e024c1b58438801b07e4000801d001a004402186f305da02641d54011801a00740008011031a13f418d83f88023004412f80f505120004006805100e21bcc023821f059625e409082028023003421486f2801b1604000801d001a0ee4012849700e2116c219899700660e8c00840258dea000400e800d077215fc18282650966067c18e82db06310036151800d03b60ddc0a683c4803b160437980010792125c01780430526118400e83ab004a0f8409a8010805f1bcc00083c9092e01c407a8155035e06cc0d5825f006a0e34113821f005e12ec09081491412049c01c403580021bcc0aa81b3035e0f2424b803508ae031c0084035874600d410240118dd61a4c008822c807310bc13b88c5127203f448a4035870e0e94060855480231b741cc86f0800300d401c81d1051a000400881ab0de500460e88001004e004402c400183a20a34379803503a203d400081b700820de414682fb035e116c04381f500da015402b805f027e18d20dbc03503a203d414681b7080a1bca0fac3c503a20a3421983ec800300041b780348003074401a80f5000206cc0e8828d0de5065604d819483a3099c0e8803504e601042c0801d043207440fa8272803b073c00e421985de10aa0e8c267006a08640d781d10de508660d7821903f21bca10cc21907d909ce1ae803484c3282c13941c9851a08620d4c1a903920cba0d4c90b01fa248201ac035035207e437b41a9806a06a41f542039412018209ac3a3026a087a0cdc2030a650666020826681f30e1c22740f58512073c0a04039807206641b740a38e7210943a340a185d6066a02cc289075209ac0a0403581ea13f401a83d5092e0a341c9403581ea03e41f586eb0c6a1b8c0748059051200d434980ed11f90166371863501d20fac487403589fa28240b9844b00b2028404780a3030e0b442268071006a092207cc28d0b02034404084710966098401c80f9118207344a840f5861a0a2414680f50dd618d437186f10d2605f414d80e9021d0c3607a848107ce1bac31a86e30de2045c074830c87cf0f9c4c6439183b219b21c7c419081619221a4c0a5140108661c7808083f30a344c641a9851a1ba4068843508e211841a4869080ff136c2184017802e01ac17d848d0ae20e4401e8001035201fc04980c110ba266200dc1f9003506c60d7849104ca06c425e8a58836306bc10c8265075212f40d8428b880e0a2c205873e860315c41b7830107510f4e20b86648687104c35841a7834e0ea212bc2fb04f902d610c81af016a09c42b8830104ad087e1f0839b043d) (ReplayFast.packedGroup 6 0x6425684b50eaa000c002847d06462874234400589b60d340024003831a000c1024019886608442aa4017802e160435540178232005c05180af00321ce4010800907de04d402e8729046a1aaa00bc019002e008200cc0190036005c068401b8032008c327822d0e9e011400d40238046006626e80270032028c3ab819502d60702011c0af0e9e05f439c83db00d5008633e864f05be008c013874f00020a2401086ab076a03340a9834f0e221ce401a806f073203b4473402384d6069433e82430912193c15580af026e103c0eb802303fa0d2c014c0cd0001008e33e82430912193c155871101be01bc02f87970f360b04533802308ed009e30d8029076a13f400083c1016e0f7c061802707a2061c04b4027804e024404740298002005c327872901fa00a433e82ab022e1ce2014c225002e193c014817b005e1aac39c804f81d20a6c1ec810e805f0c7c105857e8053089427e80290d560ad418f820705a100a627e861b002e193c264873905360374127855b083a25d422884f3073a0e8415680c90115005e014818d002e00bc20086d6805f04d41a5805d0d5619f412580850ead00a600b874f0102013a00bc02f019e1d3c3888413002e02d4014402f80fa053c26d897b0c360b2c000812b005d017606784fd0212060421982d500ba0a2425c827f106d04260c682890702012405f814e819f0634067822503be15fc355810902331b5c12581510b5e05e408c8738821304a4140820d0295033e051813504321ca405787570e2205ac0e0814c8103160435580cf0e710086010864f0e52022439c40218102008436b408188760022010c0210e5210441a5867d054e04c44ba82830e71013e00486d680531c441cc824d0e71006e21d823b0c36006c03e80af02ce04a404083550796029c16383450275006e21d803b0e5200a400d864e808b01f402280cd07da013a06ac6af055e1b6a066c0cd07c607e2066c0cd01aa00ac06840d5837a042417883c7075a0f241ea8581028a140c35584f70e7103463a787390c9e0354068414585e209f2080c8bb1296040449140af839202ba09ec3e503f104ce1258084815f1d1c0578587002902be09e8677015e1b3c3a581d9054e06240b287090486055c2628133028a07fc2c68358827b04f426181750e3d02be09e825d015e04f400486a502ba0fbc27e80330e6605fc216845101da1074220415d827a04d400440af849e04f41568009027a0edc057822b09fa184428081ef02ba06120c4c0010e8e060e289801482cf060c1bf413d82ce04f42cc874482cf1d1c09ec0110002072430886770c9200ac121871f09860054289813d0e12074c0d281a70a4d055e015800080370f7400d412b892201f41a382e506e1022607480888233131c157826c8037108400d408b815e022c101410384a2046206cc23103a103260f3812b01b10256144845502ae08cc22e809502ce062418b80c904f2098a064c4eb02060b3c53380c913bd06260dd8455048e0f0a0b3c45502ae117427481eb012a134412c83f1062a0e6a0abc2e9012a0be40df826280d7108c263840902ae0db41854069891e06c40d9404789521102019c3bf031a13f4000803307420e740f383bb05a100ae0b3810900560df40e7806b0b9616f430885fd008e01a2015c2f506b5006e00d802b0afa062a0bac109000104360ff810d028a141c1ac4173834207e20b4c2bb0579058e2ee82d2820b041421388bc820b04140d4415f882a03460be80d082a30abc2944099851202620a6c40d077900a60748028811713f4045409789fa0cd2047c0970359022e047808a825f0704117401b8aba15bc00d4085855e0212096c6d50b321b4a083c1070c890136179804c82271b1c076868e81cf04940b982d081a30f6c211830e810b076404281a2817b0f7c17e40b187e60642043c177037102060f182b70161006e1d8801a80e31c8c2cc8724809313ac29e81f7059d010e1cf8000807700ec2b58001002a144c073403b80760a34068822080770a3421a80430076136c150848d087a092c01d84db0542123404040438076136c021804903e202f41508071001212340434071860601c205ec04903e2010c00480bc8103010c02481f10012021c04081d909f6021415682cf059a06242b281e912b1021627084e3052e05440b184a302d102063a684110e4d00ee257803b091a0a2a01dc03b09f60a3416a80808093044c04281b10092039a043c0870d7902160428049825a1664024412d8226088c0d8828a8227053425784db0ad613ec21883ce81cf1ca4208874e817b1afc20886d4810b19b4208867a80e3021403886b4810b10441a140498cf210443354043879a12942468049087e136c150402982fa066200ac01500221d5200bc001005200d412980e6802b044c3a880170e2619fc021865100de04b4000824302fa1d5417a812f017a299c04280150f1904be0ed81a502a9005e3aa812d0086005a096c0430ca2044c3a884150cfe0aac2c086ad0c3e1cac26184c9091204bc2c585070b5a05d4389875502be14ec27986d908420ab43a48477025a087a0bac24309120e6424f415f8992065a089c73b000219fc02186510b021ab40af86d904960abc1c485310a6e157414c829b02261cac142874882bf0b7c33f8759090a160435680ed04c2093c00084fd0086))) (q (q (ReplayFast.packedGroup 6 0x93c000800f0302005c018818d00fa052c152819306ca01fc25881fb0029003e2c0800f00f20e3400b400f827200a40c0847f0006004c0078025018e041c02783af07b2050c10740138272000c06f8012804b00040158492801f19540378694801b1a7433980c50d8d000e0018081001e000409e8029004a190c2c086990e2e03b4006802d024a10cc23f80350d7e00bc154821d0fa614ba01ac02d0102000409e80250006160434c871701da003409280350592003c219847f0c8600a41358215034a075c105866d0556090c3e681fc806b0b7c0178928805b0034000813d010200942c084fd05a200b401b802e805b003427e8001027a02041688025006a160434c800f047e132427e843308a211fc1cb8200801b00042c0800d006a13f40ee803d005a0b0401f80a1047226dc081403f83e61142016c267005a100a01ec581027a0b0c1628263002a0b7c035819d096612f4235400d806a13f4006803f007a0b0c133802d01dd00fe0ee800d807e13f40408001027a00940c380430592063c01a85810e2e039c022802f04d6051c0e2800c808b042c0718325046d010e2c0826305be099c129802f005a02cc4b180e1125100fe01a803d89fa113a01ac41d004a0204000813d0b021a6401a82ad007a1c5c35f824b01da058201ec03502ee0ab420e8001027a020401285810d32180427e82df056e0b0c09083d50e2e03b40238160806b003c000813d0102000c21980250c8600f401b803505521afa01ec001027a02042c0802509fa0b440c78445007a09ac23b8215028e071419f820b020a090c336403d89fa000409e808100060b4422281870b020094321802f007a038c055807504ca02a41ba80ff11ca04fc48b403d800204f404080250b021a6435f824b005e03aa01ac00f000204f404080250b0213f401b802f006a061c22282c904c6099c4b184b3097a00b4025808c806b0094000813d0102000c2c0800f086600dc23f841d005200d201bc26b0336085201ac6990d7e00bc01a824b02c203ec4034035805e0c82012c0250986000409e80030b0203a43178629006a007431980290912047c0bc821d0c8900d6000813d01d216040128003006309ac16f86290486051c127862f03260cfc00b81ab033e1914076891f124e07341a081c511410096000813d002a000409e8034801f000409e8025000601b425c84dd0b02098c51c8141006e1e3c00786330c5e07141578341006100de51c84b904c6160403684dd00ea0b0c02a805700a604fc0228632804b0004055813d00ca000c03684b909ba020402a800f0b02098c51c82c3007a014c104802f00c603a414a8632801f13f40058a4701b20e5450d8450800713f42aa818d000605240128451018201a401b89b1001e010c041403789fa06342aa8049051a13f40c6802508a21554001843306d2161401f8155002d00960c684fd0aaa00dc05f8519012602440a48087000606340a484fd0aaa00dc05f851905a6019c219807b00ee024c0b883bf04ba09d413780e5098201640f6802480b3086c2494037831a0524001855500c2026c0558403006e016c109829d04ea046a01bc55500c205cc01b8581000613f41a4809f0042020a01bc18d029200dc040855500c205cc04d80ab00060efc0f0841d02d2079c02c406785b2034a030c18d0aaa02ac0da80810006063427e82d1049205240b885010462155401b809b077e0eec168816d083a160402cc3d50032040402c806103b219cc04e865480c31b1c0898542806f063427e808505a2155422b818d029205c427e80f900ce10cc039803701360182042c55508ae030427e818d01f205240b88003077e05a4000839f01760a7c00780b900c1012616984ed017e08440244081800202c400080f5019a09040c880bd096e142a03fc0cb015d01f609480ae80f3136c057402b83ea00aa035c4fd04a901a60b781d480bf0f5c126405d867a10940974051882e0432020c7030cce0aac08b40358b0e005a014c0290082048c1da803503220002014c02900810116157862e8083005c1848035005208a4028403589fe00a401d402f8d320abc35f4025824e02ba011c26b035e005a00cc0190023004400b40198d02006436d82a700020094329801700561cb4013851b0045009600b8025004f060c00040258002005c015872d098600943a9868100321b6c15383ff0e2a010406b4025802e04d439684fd0a1a009423e841d0e7a131c013841708161c541fd80ae804b143409a872d0986000434080190db60e7c38a811d082e04440128015012a1aba013c4c30d02006436d82a713fe160406a40198032005a011c1170e79006600080190ea61374340802b071a1cb438a84c30046194c15881da804700643a9800100561cb404c86af09fa0fbc019847d085a1cf4076841d075e08d42208367015d0086288801680330064396801b800200ac00b40198e7a10ec00480890ca5001614f8554800713f4001807f08b2123c002846d06c601a2002c1af0007000c05585548007000c1db8005031a0e0410b80190886018200cc001027a000c0c68005076e15cc3aa801902ee0efc03c8439014e08e40ef857480330edc0c6838109fa029418b84490c4a058c0814005800606341db8381042e001411c80a0800b000400183bf076e11f405683948007000409e8219048a) (ReplayFast.packedGroup 4 0x107400c8003801a00ac001400d8012004433681cb0059000e00880030012008c01084c3001a19cc38182a703b2090c028400d898e0c441c240098046004401080290012197c121800f025a000c00686c7098e0e142b0855b0a0e25d424f82ff09e1003600480110cbe008c00c8017001e04b400986b70052130c0108633003a076c09881a50a6a15fc08b800c801f0024014801f0d8d00260088009001e0054314815f0ce500560078001001200a426180230042005400b8513048600942c5863b0c8a0e6402f4025804216342d6849f05060e64381400f802e002400880290986008401380330006003c2c0803104d6009401780408067002401487370c9a0044010811701120aac33d40258ce6009432a40298d7e00a400c402f834a076a014c0110e2e00040048015002e144c380805d0c86003c0af8070804700ec01580290012137c0088023003200bc20b86670266160434a402f803200a4004802309be00443368133005b160434c402b8026005a012c3d902b60afa009c001071a004c28980ab044d008e35f84170d6d0086240801880270e7c02640098026093c2a38023004a00840048033001e11f4015809302b1004e00981810042008c21b402189d60082015c24f0ad207b2012c4dd0866004e0118008800b0ca4002400f8b02)) (q (ReplayFast.packedGroup 3 0x8c010815106f616bc2618179043a1c5a001c01100120a3c000801d004218bc34c81170d39000600c80030002060c00b400380060024147801100160fa407b800d000e001406d80f10aca253c4a981c312c1001e07b83e900120a3c0088007047a08c42c0800f022a07641218954801f0a3c4ae896f03b2071a006c00300220fa4004800b000203cc00284710682126418b8336800b03dc1f48011000a257c0ec8114801700441cb83a701e62874002c28f004600441f480f712d2257c14481d9038e00e2001c001002213f41df818d001a0e7c08e8069072a036400c8003083a113c0f9800b09da0014249400d88fa) (ReplayFast.packedGroup 0 0xe4801b0b02002400182af00220a3c26a8001003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17321 : (runProg 6 (evenMask 217) (s17321,get4 s17321 0) p17321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h28 h52 h55 h56 h63 h64 h74 h76 h84 h90 h94 h96 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17321 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6305,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1102,(R Z2344 u110 110),(R Z4584 u60 60)⟩,⟨⟨Z295,(R Z6672 u55 55),Z295,Z295⟩,Z1390,(R u62 (R u56 Z2774 56) 62),(R (R Z5308 u60 60) u117 117)⟩,⟨⟨(R u12 Z551 12),(R (R Z7058 u28 28) u74 74),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1758,Z3321,(R Z5715 u60 60)⟩,⟨(R u12 Z776 12),(R u7 Z1995 7),Z3763,Z6012⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6392,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1135 7),(R u63 Z2404 63),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u71 Z330 71),Z6753,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1496 u94 94),(R u57 Z2935 57),(R Z5483 u51 51)⟩,⟨⟨Z626,Z7223,Z626,Z626⟩,Z1848,Z3443,(R Z5768 u50 50)⟩,⟨(R u65 Z854 65),Z2074,Z3875,Z6080⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6476,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1194 20),(R Z2477 u64 64),(R Z5015 u50 50)⟩,⟨⟨(R u71 Z364 71),(R (R Z6847 u28 28) u55 55),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u96 Z1637 96),(R (R u121 Z2964 121) u122 122),(R Z5551 u107 107)⟩,⟨⟨Z663,(R Z7333 u28 28),Z663,Z663⟩,Z1888,Z3609,(R Z5819 u117 117)⟩,⟨(R Z967 u84 84),Z2159,Z4197,(R (R Z6168 u55 55) u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6568 u28 28) u55 55),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z2610 u116 116) u122 122),Z5258⟩,⟨⟨(R u65 Z428 65),(R Z6898 u74 74),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1712,(R u62 Z3191 62),(R Z5665 u36 36)⟩,⟨⟨(R u7 Z723 7),(R Z7729 u55 55),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1954,Z3712,Z5926⟩,⟨Z1049,Z2280,(R Z4362 u60 60),Z6236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6316,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1108,(R u62 Z2351 62),(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R u7 Z317 7),(R Z6700 u55 55),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u96 (R u90 Z1421 90) 96),(R u62 (R u56 Z2787 56) 62),Z5424⟩,⟨⟨(R u12 Z559 12),(R Z7096 u74 74),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1764,Z3372,(R Z5730 u60 60)⟩,⟨(R u96 Z798 96),(R u71 Z2013 71),Z3823,(R Z6032 u74 74)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6416,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1146 7),Z2423,(R Z4935 u60 60)⟩,⟨⟨Z334,Z6770,Z334,Z334⟩,(R u62 Z1510 62),(R u57 Z2947 57),(R Z5490 u117 117)⟩,⟨⟨Z635,(R Z7248 u28 28),Z635,Z635⟩,Z1855,Z3522,(R (R Z5777 u50 50) u60 60)⟩,⟨Z897,(R Z2081 u120 120),Z3880,(R Z6104 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6500,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1231 u84 84) u120 120),Z2498,(R Z5034 u60 60)⟩,⟨⟨(R u71 Z368 71),(R Z6885 u74 74),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1649 96),(R u63 (R u57 Z3031 57) 63),Z5559⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z7412,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1919,Z3632,(R (R Z5830 u51 51) u60 60)⟩,⟨(R u20 Z976 20),(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z4246 u60 60),Z6184⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6584,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1341,(R Z2660 u116 116),Z5270⟩,⟨⟨(R u12 Z453 12),Z6920,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1741,(R u126 Z3197 126),(R (R (R Z5676 u36 36) u107 107) u117 117)⟩,⟨⟨(R u71 Z739 71),(R (R Z7765 u28 28) u55 55),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1966,Z3719,(R Z5960 u74 74)⟩,⟨(R Z1072 u117 117),(R (R Z2291 u76 76) u107 107),Z4390,Z6248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6340,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1118,(R u62 Z2360 62),(R Z4644 u60 60)⟩,⟨⟨(R u71 Z321 71),(R Z6733 u74 74),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1449,(R u126 Z2818 126),(R (R Z5450 u36 36) u117 117)⟩,⟨⟨Z599,(R Z7141 u74 74),Z599,Z599⟩,(R (R Z1790 u36 36) u51 51),Z3382,(R (R Z5741 u50 50) u60 60)⟩,⟨(R Z806 u76 76),(R u71 Z2021 71),Z3830,Z6048⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6440,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R Z2449 u107 107),Z4971⟩,⟨⟨(R u7 Z339 7),Z6789,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u63 Z1568 63),(R u121 Z2956 121),Z5532⟩,⟨⟨Z647,Z7258,Z647,Z647⟩,(R Z1865 u116 116),Z3574,(R (R Z5792 u107 107) u117 117)⟩,⟨Z909,(R u57 Z2089 57),Z3885,(R Z6124 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6516,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 (R u90 Z1270 90) 121),(R Z2504 u110 110),(R (R Z5049 u51 51) u60 60)⟩,⟨⟨Z387,(R Z6890 u74 74),Z387,Z387⟩,(R u96 (R Z1656 u94 94) 96),(R u121 Z3059 121),(R Z5566 u50 50)⟩,⟨⟨Z705,(R (R Z7596 u28 28) u55 55),Z705,Z705⟩,(R Z1923 u117 117),Z3647,(R (R Z5845 u51 51) u60 60)⟩,⟨(R u52 (R u20 Z983 20) 52),Z2207,Z4332,(R Z6196 u28 28)⟩⟩,⟨⟨⟨Z268,Z6608,Z268,Z268⟩,Z1372,(R Z2664 u116 116),(R Z5278 u107 107)⟩,⟨⟨(R Z540 u76 76),(R Z7037 u74 74),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1749,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z5691 u36 36) u60 60)⟩,⟨⟨(R u71 Z746 71),Z7791,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1975 u110 110),Z3737,Z5976⟩,⟨Z1076,Z2297,(R Z4416 u60 60),Z6268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6360,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1127 u94 94),(R u62 Z2367 62),(R (R Z4686 u50 50) u60 60)⟩,⟨⟨(R u71 Z326 71),(R Z6739 u74 74),(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1470 u61 61),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z5471 u60 60)⟩,⟨⟨Z620,Z7191,Z620,Z620⟩,(R Z1813 u107 107),Z3388,Z5761⟩,⟨(R u65 Z843 65),(R u56 Z2044 56),Z3866,Z6060⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6460,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),(R (R Z2453 u107 107) u127 127),Z5005⟩,⟨⟨(R u7 Z344 7),Z6814,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u96 Z1582 96),(R u121 Z2960 121),Z5543⟩,⟨⟨Z652,Z7287,Z652,Z652⟩,(R Z1870 u116 116),Z3593,(R (R (R Z5805 u50 50) u60 60) u107 107)⟩,⟨Z958,(R u121 Z2119 121),(R Z4074 u36 36),(R Z6144 u74 74)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6536 u28 28),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u121 Z1277 121),(R u121 Z2542 121),Z5224⟩,⟨⟨(R u1 Z404 1),(R Z6894 u74 74),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u1 Z1672 1),(R (R Z3123 u116 116) u122 122),(R (R Z5579 u51 51) u60 60)⟩,⟨⟨(R u7 Z716 7),(R (R Z7651 u28 28) u55 55),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1928,Z3691,(R (R (R Z5864 u51 51) u60 60) u117 117)⟩,⟨Z1032,(R u12 Z2246 12),(R Z4350 u51 51),Z6212⟩⟩,⟨⟨⟨Z287,Z6644,Z287,Z287⟩,Z1378,(R (R Z2740 u55 55) u61 61),(R Z5293 u51 51)⟩,⟨⟨(R Z545 u107 107),(R Z7044 u74 74),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1754,(R u126 Z3302 126),Z5709⟩,⟨Z754,(R u7 Z1984 7),Z3756,(R Z5992 u28 28)⟩,⟨Z1082,(R Z2318 u61 61),(R (R Z4506 u36 36) u60 60),Z6284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6308,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1103,(R Z2345 u110 110),(R Z4590 u107 107)⟩,⟨⟨Z296,Z6680,Z296,Z296⟩,Z1391,(R u62 Z2780 62),Z5420⟩,⟨⟨(R u12 Z553 12),(R Z7071 u74 74),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1759,Z3322,(R (R Z5723 u60 60) u107 107)⟩,⟨(R u96 Z787 96),(R u71 Z2007 71),Z3801,Z6016⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6400 u55 55),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R u63 Z2407 63),Z4926⟩,⟨⟨(R u71 Z331 71),(R Z6754 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1497 u94 94),(R u57 Z2939 57),(R Z5484 u117 117)⟩,⟨⟨Z628,(R Z7237 u55 55),Z628,Z628⟩,Z1849,Z3446,(R Z5769 u51 51)⟩,⟨(R u65 Z856 65),(R Z2077 u120 120),Z3876,Z6084⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6480,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 (R u20 Z1195 20) 56),Z2485,(R Z5019 u60 60)⟩,⟨⟨(R u71 Z365 71),Z6852,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u96 Z1638 96),(R u62 (R u57 Z2971 57) 62),(R Z5552 u107 107)⟩,⟨⟨Z666,Z7334,Z666,Z666⟩,Z1893,Z3610,(R Z5821 u60 60)⟩,⟨(R u20 Z971 20),(R (R Z2183 u110 110) u122 122),Z4216,Z6172⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6572,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z2611 u122 122),Z5260⟩,⟨⟨(R u65 Z430 65),(R (R Z6900 u55 55) u74 74),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1735 u36 36) u50 50),(R u62 Z3193 62),(R (R Z5670 u36 36) u60 60)⟩,⟨⟨(R u7 Z725 7),(R Z7737 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1957,Z3713,Z5934⟩,⟨Z1051,Z2282,(R Z4364 u60 60),Z6240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6324,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1109,(R u62 Z2354 62),(R (R Z4614 u60 60) u107 107)⟩,⟨⟨(R u71 Z318 71),(R Z6708 u55 55),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u96 Z1427 96),(R u62 Z2792 62),(R Z5426 u51 51)⟩,⟨⟨(R u12 Z561 12),(R Z7103 u74 74),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1765,Z3373,(R Z5732 u50 50)⟩,⟨Z799,(R u71 Z2016 71),Z3826,Z6040⟩⟩,⟨⟨⟨Z35,Z6424,Z35,Z35⟩,(R u71 Z1158 71),Z2429,(R Z4961 u51 51)⟩,⟨⟨(R u7 Z335 7),Z6780,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u62 Z1520 62),(R (R u57 Z2948 57) u61 61),(R (R Z5497 u50 50) u60 60)⟩,⟨⟨Z641,(R Z7253 u28 28),Z641,Z641⟩,Z1857,Z3524,(R (R Z5781 u51 51) u60 60)⟩,⟨(R u90 Z899 90),(R Z2082 u120 120),Z3881,(R Z6108 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6504,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1248 57),(R Z2501 u110 110),(R Z5036 u50 50)⟩,⟨⟨(R u71 Z369 71),(R Z6886 u74 74),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u96 Z1651 96),(R u57 Z3034 57),(R Z5561 u51 51)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z7433 u55 55),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R Z1920 u117 117),Z3633,(R (R Z5833 u60 60) u117 117)⟩,⟨(R u52 (R u20 Z977 20) 52),Z2194,(R Z4248 u60 60),Z6188⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6592,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1358,(R Z2661 u116 116),(R Z5272 u51 51)⟩,⟨⟨Z493,(R Z6922 u28 28),Z493,Z493⟩,Z1743,(R u126 Z3201 126),(R (R (R Z5678 u36 36) u60 60) u107 107)⟩,⟨⟨(R u71 Z740 71),Z7778,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1969,Z3722,Z5964⟩,⟨(R Z1073 u117 117),(R (R Z2292 u76 76) u107 107),Z4392,Z6252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6348 u55 55),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1121,(R u62 Z2362 62),(R Z4654 u51 51)⟩,⟨⟨(R u71 Z322 71),(R Z6735 u74 74),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1458,(R (R Z2821 u117 117) u120 120),(R (R Z5452 u36 36) u60 60)⟩,⟨⟨Z609,(R Z7158 u74 74),Z609,Z609⟩,(R Z1791 u51 51),Z3384,(R (R Z5745 u51 51) u60 60)⟩,⟨Z811,(R u71 Z2022 71),Z3833,Z6052⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6448 u55 55),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1167 71),(R (R Z2450 u107 107) u127 127),(R Z4977 u60 60)⟩,⟨⟨(R u7 Z340 7),Z6793,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1574 u32 32),(R u121 Z2957 121),Z5534⟩,⟨⟨Z649,Z7261,Z649,Z649⟩,(R Z1867 u116 116),Z3575,(R (R Z5794 u60 60) u107 107)⟩,⟨(R u90 Z910 90),(R u57 Z2095 57),Z3886,(R Z6128 u74 74)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z6520,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2506 u110 110),(R (R Z5052 u60 60) u117 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z6891 u28 28) u74 74),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 (R Z1658 u94 94) 96),(R (R Z3118 u116 116) u122 122),(R Z5567 u51 51)⟩,⟨⟨(R u7 Z707 7),(R Z7629 u55 55),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1924,Z3651,(R (R Z5848 u60 60) u117 117)⟩,⟨(R u52 (R u20 Z986 20) 52),Z2212,(R Z4336 u107 107),Z6197⟩⟩,⟨⟨⟨Z269,(R Z6628 u55 55),Z269,Z269⟩,Z1373,Z2665,(R (R Z5283 u60 60) u107 107)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z7038 u74 74),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1750,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z5696 u36 36) u50 50) u60 60)⟩,⟨(R u71 Z748 71),(R Z1976 u110 110),Z3738,Z5980⟩,⟨Z1077,Z2306,(R Z4474 u36 36),Z6272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6364 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1128 u94 94),(R u62 Z2368 62),(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u71 Z327 71),(R Z6744 u74 74),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1472 u61 61),(R (R Z2877 u117 117) u127 127),(R Z5473 u107 107)⟩,⟨⟨Z621,(R Z7192 u28 28),Z621,Z621⟩,(R Z1817 u107 107),Z3425,(R Z5762 u50 50)⟩,⟨(R u65 Z849 65),(R Z2052 u36 36),Z3868,(R Z6061 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6464,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),Z2454,(R Z5010 u60 60)⟩,⟨⟨(R u71 Z361 71),(R Z6828 u55 55),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u96 Z1584 96),(R u121 Z2961 121),Z5544⟩,⟨⟨Z653,Z7295,Z653,Z653⟩,Z1871,Z3594,(R (R (R Z5809 u51 51) u60 60) u107 107)⟩,⟨Z961,(R u121 Z2128 121),(R Z4108 u117 117),(R Z6148 u74 74)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z6544 u28 28),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u121 Z1279 121),Z2605,Z5227⟩,⟨⟨(R u1 Z405 1),(R Z6895 u74 74),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u65 Z1689 65),(R u126 (R u121 Z3156 121) 126),(R (R Z5582 u60 60) u117 117)⟩,⟨⟨(R u7 Z719 7),(R Z7659 u55 55),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1931,Z3707,Z5874⟩,⟨Z1034,(R u12 Z2249 12),(R Z4352 u51 51),Z6216⟩⟩,⟨⟨⟨Z288,(R Z6652 u55 55),Z288,Z288⟩,Z1384,(R (R Z2741 u55 55) u61 61),(R Z5296 u60 60)⟩,⟨⟨(R u12 Z547 12),(R Z7047 u74 74),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1755,(R u126 (R u96 Z3303 96) 126),Z5710⟩,⟨Z758,(R u7 Z1986 7),Z3758,Z5996⟩,⟨Z1088,(R Z2320 u61 61),Z4524,(R Z6292 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6312 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R Z2346 u110 110),(R (R Z4602 u51 51) u107 107)⟩,⟨⟨Z297,(R Z6688 u55 55),Z297,Z297⟩,Z1392,(R u62 Z2781 62),(R Z5422 u107 107)⟩,⟨⟨(R u12 Z555 12),(R (R Z7072 u28 28) u74 74),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1760,Z3333,Z5725⟩,⟨Z788,(R u71 Z2010 71),Z3803,Z6020⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6404,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1141 7),(R u63 Z2413 63),(R Z4928 u107 107)⟩,⟨⟨(R u71 Z332 71),Z6755,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1498 u94 94),(R u57 Z2940 57),(R Z5486 u60 60)⟩,⟨⟨Z631,Z7244,Z631,Z631⟩,Z1851,Z3501,(R Z5772 u60 60)⟩,⟨Z864,(R Z2079 u120 120),Z3877,Z6092⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6484,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u96 Z1210 96),Z2487,(R (R Z5027 u60 60) u107 107)⟩,⟨⟨(R u71 Z366 71),Z6878,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 Z1640 96),Z3018,(R (R Z5555 u107 107) u117 117)⟩,⟨⟨Z680,(R Z7359 u28 28),Z680,Z680⟩,Z1899,Z3613,(R (R Z5823 u50 50) u51 51)⟩,⟨(R u20 Z973 20),(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z4220 u107 107),Z6176⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6576,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z2612 u116 116) u122 122),Z5261⟩,⟨⟨(R u65 Z431 65),Z6908,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1739,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5672 u36 36) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z7738 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1960,Z3715,(R Z5950 u55 55)⟩,⟨Z1060,Z2285,(R Z4374 u36 36),Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6328,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1112,(R u62 Z2356 62),(R (R Z4616 u60 60) u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z6713 u74 74),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 (R u90 Z1433 90) 96),(R u126 Z2815 126),(R Z5427 u117 117)⟩,⟨⟨(R u12 Z564 12),(R Z7124 u74 74),(R u12 Z564 12),(R u12 Z564 12)⟩,(R Z1787 u36 36),Z3375,(R Z5733 u51 51)⟩,⟨(R u96 Z800 96),(R u71 Z2018 71),Z3827,Z6041⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6428,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1161 71),Z2431,(R Z4962 u117 117)⟩,⟨⟨(R u7 Z337 7),Z6782,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1553,(R u121 Z2954 121),(R (R Z5501 u51 51) u60 60)⟩,⟨⟨Z644,(R Z7254 u28 28),Z644,Z644⟩,Z1859,Z3531,(R (R Z5784 u60 60) u117 117)⟩,⟨(R u90 Z907 90),Z2083,Z3882,(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6508,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2502 u110 110),(R Z5040 u60 60)⟩,⟨⟨(R u71 Z370 71),(R Z6887 u74 74),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 (R Z1654 u94 94) 96),(R u121 Z3046 121),(R Z5562 u117 117)⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z7490,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R Z1921 u117 117),Z3644,(R (R Z5839 u50 50) u117 117)⟩,⟨(R u52 (R u20 Z980 20) 52),Z2196,Z4316,Z6189⟩⟩,⟨⟨⟨Z247,(R Z6600 u55 55),Z247,Z247⟩,(R Z1364 u28 28),(R Z2662 u116 116),(R Z5275 u60 60)⟩,⟨⟨(R u12 Z503 12),Z6976,(R u12 Z503 12),(R u12 Z503 12)⟩,Z1744,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z5680 u36 36)⟩,⟨⟨(R u71 Z742 71),Z7779,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1971 u110 110),Z3733,Z5968⟩,⟨(R Z1074 u117 117),(R (R Z2293 u76 76) u107 107),(R Z4404 u51 51),(R Z6256 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6352,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1124 u94 94),(R u62 Z2364 62),(R Z4656 u51 51)⟩,⟨⟨(R u71 Z324 71),(R Z6737 u74 74),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1461,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z5462 u60 60)⟩,⟨⟨Z615,(R Z7167 u74 74),Z615,Z615⟩,Z1794,Z3385,(R (R Z5748 u60 60) u117 117)⟩,⟨(R u1 Z823 1),(R u71 Z2023 71),Z3854,Z6056⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6452,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1169 71),(R Z2451 u127 127),(R (R Z5000 u36 36) u60 60)⟩,⟨⟨(R u7 Z341 7),Z6795,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u96 Z1580 96),(R u121 Z2958 121),Z5535⟩,⟨⟨Z650,Z7262,Z650,Z650⟩,(R Z1868 u116 116),Z3589,(R (R Z5798 u107 107) u117 117)⟩,⟨(R Z913 u84 84),(R u121 Z2115 121),Z4056,(R (R Z6132 u28 28) u74 74)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6524,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u121 Z1274 121),(R u121 Z2535 121),(R Z5220 u60 60)⟩,⟨⟨(R u1 Z392 1),(R Z6892 u74 74),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1659,(R (R Z3119 u116 116) u122 122),(R Z5570 u60 60)⟩,⟨⟨(R u7 Z710 7),Z7639,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1925,Z3663,(R (R (R Z5855 u50 50) u51 51) u60 60)⟩,⟨(R u52 (R u20 Z989 20) 52),Z2242,Z4340,Z6200⟩⟩,⟨⟨⟨Z270,Z6632,Z270,Z270⟩,Z1374,Z2729,(R Z5288 u117 117)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z7042 u74 74),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1752,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5700 u36 36) u51 51) u60 60)⟩,⟨(R u71 Z749 71),Z1977,Z3739,Z5984⟩,⟨Z1078,Z2310,(R (R Z4478 u36 36) u107 107),Z6276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6368,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2401,(R (R Z4702 u51 51) u60 60)⟩,⟨⟨(R u71 Z328 71),Z6749,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1487,(R u56 (R u52 Z2897 52) 56),(R (R Z5479 u60 60) u107 107)⟩,⟨⟨Z623,Z7198,Z623,Z623⟩,Z1845,Z3430,(R Z5764 u117 117)⟩,⟨(R u65 Z851 65),Z2061,Z3873,Z6068⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6468,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1175 71),Z2463,Z5013⟩,⟨⟨(R u71 Z362 71),Z6835,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u96 Z1585 96),(R u121 Z2962 121),(R Z5545 u50 50)⟩,⟨⟨Z654,(R Z7297 u28 28),Z654,Z654⟩,Z1879,Z3596,(R (R (R Z5812 u60 60) u107 107) u117 117)⟩,⟨(R Z964 u84 84),Z2151,(R Z4116 u60 60),(R Z6152 u74 74)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z6548 u28 28),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u121 Z1280 121),(R (R Z2607 u116 116) u122 122),(R Z5231 u117 117)⟩,⟨⟨(R u65 Z424 65),(R Z6896 u74 74),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1692 65),(R u126 (R u121 Z3157 121) 126),(R (R Z5661 u36 36) u60 60)⟩,⟨⟨(R u7 Z720 7),Z7678,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1937,Z3708,Z5890⟩,⟨Z1038,(R u12 Z2255 12),(R Z4354 u117 117),Z6224⟩⟩,⟨⟨⟨Z293,Z6656,Z293,Z293⟩,Z1388,(R (R Z2743 u55 55) u61 61),(R (R Z5301 u50 50) u60 60)⟩,⟨⟨(R u12 Z548 12),(R Z7049 u74 74),(R u12 Z548 12),(R u12 Z548 12)⟩,Z1756,(R u126 (R u96 Z3306 96) 126),(R Z5711 u50 50)⟩,⟨(R u12 Z771 12),(R u7 Z1990 7),Z3759,Z6004⟩,⟨Z1098,Z2334,(R Z4548 u60 60),Z6296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6313,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1106,Z2347,(R (R Z4604 u51 51) u107 107)⟩,⟨⟨Z298,Z6692,Z298,Z298⟩,Z1393,(R u62 (R u56 Z2786 56) 62),Z5423⟩,⟨⟨(R u12 Z557 12),(R Z7078 u74 74),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1761,Z3335,(R Z5728 u117 117)⟩,⟨(R u96 Z794 96),(R u71 Z2012 71),Z3806,(R Z6028 u55 55)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6408,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1143 7),(R u63 Z2415 63),Z4929⟩,⟨⟨(R u71 Z333 71),Z6760,(R u71 Z333 71),(R u71 Z333 71)⟩,(R u62 Z1509 62),(R u57 Z2945 57),(R Z5488 u50 50)⟩,⟨⟨Z632,(R Z7247 u55 55),Z632,Z632⟩,Z1853,Z3519,(R (R Z5775 u50 50) u117 117)⟩,⟨(R u90 Z895 90),(R Z2080 u120 120),Z3878,(R Z6100 u55 55)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6492 u55 55),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1222 96),Z2489,Z5029⟩,⟨⟨(R u71 Z367 71),(R Z6884 u74 74),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1642 96),(R u63 (R u57 Z3030 57) 63),(R (R Z5557 u60 60) u107 107)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z7366,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1902,Z3620,(R (R Z5826 u50 50) u60 60)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R (R Z2187 u74 74) u110 110) u122 122),Z4224,Z6180⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6580,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z2658,(R Z5266 u60 60)⟩,⟨⟨(R Z436 u74 74),Z6912,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1740,(R u126 Z3195 126),(R (R Z5673 u36 36) u107 107)⟩,⟨⟨(R u71 Z736 71),(R (R Z7740 u28 28) u55 55),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1963,Z3716,Z5956⟩,⟨Z1070,(R (R Z2290 u76 76) u107 107),Z4380,Z6245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6332,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1114,(R u62 Z2358 62),(R Z4636 u117 117)⟩,⟨⟨(R u71 Z320 71),(R Z6731 u74 74),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,(R u126 Z2816 126),(R Z5429 u60 60)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z7133 u28 28) u74 74),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R (R Z1788 u36 36) u51 51),Z3380,(R Z5736 u60 60)⟩,⟨(R u96 Z804 96),(R u71 Z2019 71),Z3829,Z6044⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6432,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R (R Z2448 u107 107) u127 127),(R Z4964 u60 60)⟩,⟨⟨(R u7 Z338 7),(R Z6783 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u63 Z1566 63),(R u121 Z2955 121),(R (R Z5504 u60 60) u117 117)⟩,⟨⟨Z646,(R (R Z7256 u28 28) u55 55),Z646,Z646⟩,Z1862,Z3572,(R Z5789 u107 107)⟩,⟨(R u90 Z908 90),(R u57 Z2086 57),Z3883,(R Z6120 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2503 u110 110),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z386,(R Z6888 u74 74),Z386,Z386⟩,(R u96 (R Z1655 u94 94) 96),(R u121 Z3048 121),(R Z5564 u60 60)⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z7563 u55 55),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,(R Z1922 u117 117),Z3645,(R (R Z5841 u50 50) u60 60)⟩,⟨(R u20 Z982 20),Z2198,Z4328,Z6192⟩⟩,⟨⟨⟨Z267,Z6604,Z267,Z267⟩,Z1368,(R Z2663 u116 116),(R Z5277 u107 107)⟩,⟨⟨Z519,Z7005,Z519,Z519⟩,Z1746,(R u63 Z3230 63),(R (R Z5685 u36 36) u60 60)⟩,⟨⟨(R u71 Z745 71),Z7787,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1974 u110 110),Z3735,Z5972⟩,⟨(R Z1075 u117 117),Z2295,(R Z4408 u117 117),Z6260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6356,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1126 u94 94),(R u62 Z2365 62),(R Z4668 u60 60)⟩,⟨⟨(R u71 Z325 71),(R (R Z6738 u28 28) u74 74),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1469 u61 61),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z5467 u50 50)⟩,⟨⟨Z618,Z7179,Z618,Z618⟩,Z1797,Z3386,(R (R Z5759 u60 60) u107 107)⟩,⟨(R u65 Z840 65),Z2030,Z3861,Z6057⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6456 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1171 71),(R (R Z2452 u107 107) u127 127),Z5002⟩,⟨⟨(R u7 Z343 7),Z6807,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u96 Z1581 96),(R u121 Z2959 121),(R Z5540 u60 60)⟩,⟨⟨Z651,Z7283,Z651,Z651⟩,(R Z1869 u116 116),Z3591,(R (R Z5800 u60 60) u107 107)⟩,⟨(R Z943 u51 51),(R u121 Z2117 121),Z4064,(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6532 u55 55),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1276 121),(R u121 Z2541 121),(R Z5223 u36 36)⟩,⟨⟨(R u1 Z398 1),(R Z6893 u74 74),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1663 1),(R Z3120 u122 122),(R (R Z5575 u50 50) u60 60)⟩,⟨⟨(R u7 Z713 7),(R Z7643 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1926,Z3689,(R (R (R Z5858 u50 50) u60 60) u117 117)⟩,⟨Z1023,Z2243,Z4344,Z6208⟩⟩,⟨⟨⟨Z284,Z6636,Z284,Z284⟩,Z1375,Z2738,(R Z5290 u60 60)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z7043 u28 28) u74 74),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1753,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R (R Z5703 u36 36) u60 60) u117 117)⟩,⟨(R u71 Z751 71),(R u7 Z1981 7),Z3754,Z5988⟩,⟨Z1079,(R Z2316 u61 61),(R (R Z4496 u36 36) u51 51),Z6281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6380,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1132 7),Z2402,(R (R Z4704 u51 51) u60 60)⟩,⟨⟨(R u71 Z329 71),Z6751,(R u71 Z329 71),(R u71 Z329 71)⟩,(R Z1495 u94 94),(R (R u56 (R Z2902 u55 55) 56) u64 64),Z5481⟩,⟨⟨Z625,Z7216,Z625,Z625⟩,Z1846,Z3439,(R Z5766 u60 60)⟩,⟨(R u65 Z853 65),Z2067,Z3874,Z6076⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6472,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R Z2475 u64 64),Z5014⟩,⟨⟨(R u71 Z363 71),(R Z6844 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1605 u127 127),(R u121 Z2963 121),(R Z5549 u60 60)⟩,⟨⟨Z657,Z7298,Z657,Z657⟩,Z1885,Z3608,(R Z5817 u50 50)⟩,⟨(R Z966 u84 84),Z2157,Z4196,(R Z6160 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6560 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u90 Z1316 90),(R (R Z2608 u116 116) u122 122),(R Z5233 u60 60)⟩,⟨⟨(R u65 Z427 65),(R Z6897 u74 74),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1698 65),(R u62 Z3189 62),(R (R Z5663 u36 36) u107 107)⟩,⟨⟨(R u7 Z722 7),(R Z7684 u55 55),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1951,Z3710,Z5894⟩,⟨Z1044,Z2279,(R Z4356 u117 117),(R Z6232 u55 55)⟩⟩,⟨⟨⟨Z294,Z6664,Z294,Z294⟩,Z1389,Z2772,(R (R Z5305 u51 51) u60 60)⟩,⟨⟨(R u12 Z550 12),(R Z7056 u74 74),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1757,Z3318,(R Z5712 u51 51)⟩,⟨Z773,(R u7 Z1992 7),Z3762,Z6008⟩,⟨Z1100,(R Z2342 u110 110),(R Z4576 u117 117),Z6304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17321 ok17321)
